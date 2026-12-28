#!/usr/bin/env python3
"""One-command status: our open pull requests, rivals, watchers and platform health.

  python3 scripts/status.py            # human-readable
  python3 scripts/status.py --local-only  # immediate local actions, cooldowns and watcher ownership
  python3 scripts/status.py --todo     # only the DO NOW list; exit status 3 when it is not empty
  python3 scripts/status.py --json     # the same data for scripts
  python3 scripts/status.py --site-receipts  # pending site receipts for checked files

DO NOW also covers the local rules that need no network: the time box of the problem in progress and work
committed to a parked problem, both read from PLAN.md.

Read-only. Run it at the start of each session and whenever a problem is finished (GOAL.md).
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import datetime as dt
import fcntl
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Event
import time
from urllib.parse import quote

sys.path.insert(0, str(Path(__file__).resolve().parent))
from watch_submission import BOTS, ROOT, UNCERTAIN, UPSTREAM, is_stale, last_push, parse_time, pr_outcome  # noqa: E402

from watch_submission import (GITHUB_THROTTLE, GITHUB_THROTTLE_SECONDS, github_throttling, github_timeout_output,
                              record_throttle, throttle_deadline)  # noqa: E402
import inventory as ledger  # noqa: E402
import filing  # noqa: E402
import pace  # noqa: E402
from lean_tools import find_tool  # noqa: E402
from retry_timing import retry_deadline  # noqa: E402
from site_submit import clean, pending_attempts, read_cooldown, response_headers, site_post_cooldown, site_reconciliation_cooldown  # noqa: E402

from wiki_claim import claim_cooldown_path  # noqa: E402
from wiki_leads import CACHE_DIRECTORY as WIKI_CACHE  # noqa: E402

PR_FIELD_GROUPS = (
    'headRefOid,number,title,url,state,createdAt,mergedAt,headRefName,headRepository,headRepositoryOwner',
    'headRefOid,files,commits',
    'headRefOid,comments',
    'headRefOid,statusCheckRollup',
)
PR_FIELDS = ','.join(dict.fromkeys(','.join(PR_FIELD_GROUPS).split(',')))


SCAN_THROTTLED = Event()
SCAN_GATEWAY_FAILURE = Event()
SCAN_COOLDOWN = ROOT/'.oma/watch'/GITHUB_THROTTLE
SCAN_FAILURE = ROOT/'.oma/status-scan-failed'
FRONTIER_FAILURE = ROOT/'.oma/status-frontier-failed'
SCAN_FAILURE_SECONDS = 120
SCAN_MAX_FAILURE_SECONDS = 900
SCAN_REQUEST_TIMEOUT_SECONDS = 10
SITE_RECEIPT_COOLDOWN = ROOT/'.oma/site-receipts-retry'
SITE_RECEIPT_LOCK = ROOT/'.oma/site-receipts.lock'
SCAN_LOCK = ROOT/'.oma/status-scan.lock'
LIVE_COLLECTOR = False
REQUEST_UNAVAILABLE = object()


def report_scan_failure(args, response, reason):
    """Keep incident evidence visible even if the collector is later killed."""
    status = re.search(r'\bHTTP(?:/\S+)? (\d{3})\b', response, re.I)
    headers = re.findall(
        r'^(retry-after|x-github-request-id|x-ratelimit-(?:remaining|reset|resource))'
        r':[ \t]*([^\r\n]+)', response, re.I | re.M,
    )
    fields = [reason]
    if status:
        fields.append(f'HTTP {status[1]}')
    fields.extend(f'{name.lower()}={value.strip()}' for name, value in headers)
    print(f"PR QUEUE: gh {' '.join(args[:2])}: {', '.join(fields)}",
          file=sys.stderr, flush=True)


def gh(*args, attempts=3, unavailable=None):
    """Parse gh JSON. Allow callers to distinguish outages from other errors."""
    for attempt in range(attempts):
        if SCAN_GATEWAY_FAILURE.is_set():
            return unavailable
        if SCAN_THROTTLED.is_set() or (LIVE_COLLECTOR and throttle_deadline(SCAN_COOLDOWN) > time.time()):
            SCAN_THROTTLED.set()
            return unavailable
        try:
            p = subprocess.run(['gh', *args], capture_output=True, text=True,
                               timeout=SCAN_REQUEST_TIMEOUT_SECONDS)
        except subprocess.TimeoutExpired as error:
            p = subprocess.CompletedProcess(
                error.cmd, 124, github_timeout_output(error.stdout), github_timeout_output(error.stderr))
        if p.returncode == 0:
            try:
                return json.loads(p.stdout)
            except json.JSONDecodeError:
                pass
        else:
            message = p.stdout + '\n' + p.stderr
            wait, limited = github_throttling(message)
            if limited or wait:
                SCAN_THROTTLED.set()
                if LIVE_COLLECTOR:
                    record_throttle(SCAN_COOLDOWN, max(wait, GITHUB_THROTTLE_SECONDS if limited else 0))
                    report_scan_failure(args, message, 'server-directed cooldown')
                return unavailable
            if p.returncode == 124 or re.search(
                r'HTTP(?:/\S+)? 5\d\d\b|Bad Gateway|Something went wrong while executing your query',
                message, re.I,
            ):
                if LIVE_COLLECTOR:
                    SCAN_GATEWAY_FAILURE.set()
                    reason = 'request timed out' if p.returncode == 124 else 'gateway or server failure'
                    report_scan_failure(args, message, reason)
                return unavailable
        if attempt + 1 < attempts:
            time.sleep(3*(attempt+1))
    return None


def read_pr(number):
    args = ('pr', 'view', str(number), '--repo', UPSTREAM, '--json')
    details = gh(*args, PR_FIELDS, attempts=1, unavailable=REQUEST_UNAVAILABLE)
    if details is REQUEST_UNAVAILABLE:
        return None
    if isinstance(details, dict) and all(field in details for field in PR_FIELDS.split(',')):
        return details

    # A GitHub error on a large GraphQL query need not hide the entire PR.
    # A failed check query or a head change must never look like an empty check list.
    details = {}
    for fields in PR_FIELD_GROUPS:
        part = gh(*args, fields, attempts=1)
        if not isinstance(part, dict) or not all(field in part for field in fields.split(',')):
            return None
        if not part['headRefOid'] or details and part['headRefOid'] != details['headRefOid']:
            return None
        details.update(part)
    return details


HISTORY = ROOT/'.oma/status-frontier.jsonl'
# Measured on 2026-11-30: the frontier moved from #91840 to #95883 in 8.3 hours.
DEFAULT_RATE = 490.0


FRONTIER_RUN_GAP = 3000
FRONTIER_COMPARISON_WINDOW = dt.timedelta(hours=12)


def inconsistent_frontier(at, number, previous):
    """Treat a different older merge run as ambiguous while the prior sample is fresh."""
    if previous is None:
        return False
    previous_at, previous_number = previous
    return (dt.timedelta() <= at - previous_at <= FRONTIER_COMPARISON_WINDOW
            and previous_number - number >= FRONTIER_RUN_GAP)


def frontier_history():
    """Read observations, tolerating a partial line from an interrupted scan."""
    try:
        lines = HISTORY.read_text(errors='replace').splitlines()
    except OSError:
        return []
    points = []
    for line in lines:
        try:
            point = json.loads(line)
            at = parse_time(point['at'])
            number = point['frontier']
        except (ValueError, KeyError, TypeError, AttributeError):
            continue
        if at.tzinfo is not None and type(number) is int and number > 0:
            at = at.astimezone(dt.timezone.utc)
            if not inconsistent_frontier(at, number, points[-1] if points else None):
                points.append((at, number))
    return points


def merge_rate(frontier, at):
    """Numbers the frontier advances per hour, from our own earlier observations when there are any."""
    points = frontier_history()
    HISTORY.parent.mkdir(exist_ok=True)
    with HISTORY.open('ab+') as log:
        if log.tell():
            log.seek(-1, os.SEEK_END)
            if log.read(1) != b'\n':
                log.write(b'\n')
        log.write((json.dumps(dict(at=at.isoformat(), frontier=frontier))+'\n').encode())
    return frontier_rate(frontier, at, points)


def frontier_rate(frontier, at, points):
    for observed_at, number in points:  # oldest first; take the oldest one from the last 12 hours
        hours = (at-observed_at).total_seconds()/3600
        if 0.5 <= hours <= 12 and 0 < frontier-number < 5000*hours:
            return (frontier-number)/hours, f'measured over the last {hours:.1f} hours'
    return DEFAULT_RATE, 'measured on 2026-11-30'


def frontier_of(merged):
    """The ordinary queue's position among recently merged pull requests.

    The merger serves the ordinary queue in filing order, so its merges form one dense run of numbers.
    Two other groups appear in the same sample and are not the frontier: a few old stragglers below it,
    and a priority lane far above it (tools/merger_priority.txt, for example the BSD event on 2026-11-30,
    which merged pull requests under an hour old while the ordinary queue was 18 hours behind).
    Take the run that contains the lower quartile and return its top.
    """
    ordered = sorted(merged, key=lambda m: m['number'])
    index = len(ordered)//4
    while index+1 < len(ordered) and ordered[index+1]['number']-ordered[index]['number'] < FRONTIER_RUN_GAP:
        index += 1
    return ordered[index]


def age(text, at):
    minutes = int((at-parse_time(text)).total_seconds()//60)
    return f'{minutes//60}h{minutes % 60:02d}m' if minutes >= 60 else f'{minutes}m'


def problem_id(pr):
    """The platform id is the file name of the single statement, proof or reduction."""
    paths = [f['path'] for f in (pr.get('files') or [])]
    return Path(paths[0]).stem if paths else pr['title'].split(':')[0]


def kind(pr):
    paths = [f['path'] for f in (pr.get('files') or [])]
    return paths[0].split('/')[0].rstrip('s') if paths else '?'


def pr_modifies(pr):
    """True when our pull request already edits a file that exists on main (a replacement, not an addition)."""
    return any(f.get('deletions', 0) > 0 for f in (pr.get('files') or []))


def ci_summary(pr):
    checks = pr.get('statusCheckRollup', [])
    if not checks:
        return 'no CI result'
    return ', '.join(sorted({(c.get('conclusion') or c.get('status') or '?').lower() for c in checks}))


def head_age_minutes(pr, at):
    created = parse_time(pr['createdAt'])
    latest = max(created, last_push(pr) or created)
    return int((at - latest).total_seconds() // 60)


def last_verdict(pr):
    pushed = last_push(pr)
    for comment in reversed(pr.get('comments', [])):
        if comment.get('author', {}).get('login') in BOTS:
            old = pushed and comment.get('createdAt') and parse_time(comment['createdAt']) < pushed
            return ('(before the latest push) ' if old else '')+re.sub(r'\s+', ' ', comment['body'])[:110]
    return None


def queue_note(pr, health):
    """Where this pull request stands relative to the merger's frontier."""
    frontier = health.get('frontier')
    if not frontier:
        return ''
    ahead = pr['number']-frontier
    if ahead <= 0:
        return f'The merger frontier (#{frontier}) has passed it: expect a verdict any time, or read the comments'
    hours = ahead/health['merge_rate']
    return (f'{ahead} numbers behind the merger frontier (#{frontier}); about {hours:.0f} hours '
            f'at {health["merge_rate"]:.0f} numbers an hour ({health["merge_rate_source"]})')


def fork_heads(prs):
    """Verify live fork tips, with one Git query per repository."""
    groups = {}
    for pr in prs:
        owner = (pr.get('headRepositoryOwner') or {}).get('login')
        repo = (pr.get('headRepository') or {}).get('name')
        branch = pr.get('headRefName')
        if all((owner, repo, branch)):
            refs = groups.setdefault(f'{owner}/{repo}', {})
            refs.setdefault(f'refs/heads/{branch}', []).append(pr['number'])

    verified = {}
    missing = []
    for repository, refs in groups.items():
        if SCAN_THROTTLED.is_set() or SCAN_GATEWAY_FAILURE.is_set():
            break
        try:
            result = subprocess.run(
                ['git', 'ls-remote', '--exit-code', f'https://github.com/{repository}.git', *refs],
                capture_output=True, text=True, timeout=15,
                env={**os.environ, 'GIT_TERMINAL_PROMPT': '0'},
            )
        except subprocess.TimeoutExpired:
            result = None
        tips = {}
        if result is not None and result.returncode == 0:
            for line in result.stdout.splitlines():
                fields = line.split()
                if len(fields) == 2:
                    tips[fields[1]] = fields[0]
        for ref, numbers in refs.items():
            if ref in tips:
                verified.update((number, tips[ref]) for number in numbers)
            else:
                missing.append((repository, ref, numbers))

    def api_tip(item):
        repository, ref, numbers = item
        path = quote(ref.removeprefix('refs/'), safe='/')
        response = gh('api', f'repos/{repository}/git/ref/{path}')
        if isinstance(response, dict) and response.get('ref') == ref:
            return numbers, (response.get('object') or {}).get('sha')
        return numbers, None

    with ThreadPoolExecutor(max_workers=3) as queries:
        for numbers, sha in queries.map(api_tip, missing):
            if sha:
                verified.update((number, sha) for number in numbers)
    return verified


def refresh_count(number):
    """Empty commits on the pull request: commits whose tree equals the previous commit's tree.

    Counted from the branch itself, so the wording of the commit message does not matter. None when GitHub
    does not answer.
    """
    commits = gh('api', f'repos/{UPSTREAM}/pulls/{number}/commits?per_page=100')
    if not isinstance(commits, list):
        return None
    trees = [c['commit']['tree']['sha'] for c in commits]
    return sum(1 for before, after in zip(trees, trees[1:]) if before == after)


def refresh_allowed(pr, health):
    """Allow a first refresh, or a second within a day of the frontier."""
    count = pr.get('refreshes')
    if count == 0:
        return pr.get('head_age_minutes', 0) >= 60
    if count != 1:
        return False
    frontier, rate = health.get('frontier'), health.get('merge_rate')
    near = bool(frontier and rate) and pr['number']-frontier <= 24*rate
    return bool(near and pr.get('head_age_minutes', 0) >= 360)


PLAN = ROOT/'PLAN.md'
STAMP = r'(\d{4}-\d{2}-\d{2} \d{2}:\d{2})'


def section(text, title, *, include_subsections=False):
    """Read an H2 body. By default an H3 starts a separate list."""
    end = r'^#{1,2} ' if include_subsections else r'^#{1,3} '
    match = re.search(rf'^## {re.escape(title)}\n(.*?)(?={end}|\Z)', text, re.S | re.M)
    return match.group(1) if match else ''


def parked_section(text):
    """PARKED.md groups the problems under multiple H3 headings."""
    return section(text, 'Parked', include_subsections=True)


AUDIT_PARAGRAPH = re.compile(r'^(?:At|The|By) \d\d:\d\d UTC|^Inventory audit at|^\*\*\d\d:\d\d UTC', re.M)


def plan_log_actions(text, limit=3):
    """PLAN.md holds the current state; timestamped audit paragraphs are a log that buries it."""
    count = sum(bool(AUDIT_PARAGRAPH.match(p.lstrip())) for p in text.split('\n\n'))
    if count <= limit:
        return []
    return [f'PLAN.md HOLDS {count} TIMESTAMPED AUDIT PARAGRAPHS ("At HH:MM UTC ..."). PLAN.md is the current state, '
            'not a log: replace them with one short paragraph of what is true now, and put the facts that still '
            'matter into the rows they concern (GOAL.md, Housekeeping)']


def offline_work(text, sections=('In progress', 'Offline fallback')):
    """Report the next independent task and check its declared local inputs."""
    first = None
    for title in sections:
        for entry in re.split(r'(?=^- Offline action: )', section(text, title), flags=re.M):
            action = re.match(r'^- Offline action: (.+)$', entry, re.M)
            if not action:
                continue
            inputs = re.search(r'^- Offline inputs: (.+)$', entry, re.M)
            tools = re.search(r'^- Offline tools: (.+)$', entry, re.M)
            paths = re.findall(r'`([^`]+)`', inputs[1]) if inputs else []
            commands = re.findall(r'`([^`]+)`', tools[1]) if tools else []
            missing = [path for path in paths if not (ROOT / path).is_file()]
            missing_tools = [command for command in commands if find_tool(command, ROOT) is None]
            work = dict(action=action[1], inputs=paths, missing=missing,
                        tools=commands, missing_tools=missing_tools,
                        ready=bool(paths and not missing and not missing_tools))
            command = re.search(r'^- Offline command: `([^`]+)`$', entry, re.M)
            if command:
                work['command'] = command[1]
            if work['ready']:
                return work
            if first is None:
                first = work
    return first or dict(action=None, inputs=[], missing=[], tools=[], missing_tools=[], ready=False)


def show_offline_work(work, label='OFFLINE WORK'):
    if work['ready']:
        print(f"{label}: {work['action']}")
        if command := work.get("command"):
            print(f"  {command}")
        return
    if work['missing']:
        print(f'{label}: restore missing inputs: ' + ', '.join(work['missing']))
    if work['missing_tools']:
        print(f'{label}: missing executables: ' + ', '.join(work['missing_tools']))
    if not work['inputs']:
        print(f'{label}: record an independent action and its local inputs in PLAN.md')


def offline_report(plan):
    active = offline_work(plan, ('In progress',))
    fallback = offline_work(plan, ('Offline fallback',))
    work = active if active['ready'] or (active['action'] and not fallback['ready']) else fallback
    return dict(offline_work=work, offline_active=active, offline_fallback=fallback)


def show_offline_report(report):
    work = report['offline_work']
    active = report['offline_active']
    fallback = report['offline_fallback']
    show_offline_work(work)
    if active['action'] and active != work:
        show_offline_work(active, 'OFFLINE ACTIVE')
    if fallback != work or not fallback['ready']:
        show_offline_work(fallback, 'OFFLINE FALLBACK')


def stamp(pattern, entry):
    match = re.search(pattern+r':\s*'+STAMP, entry)
    return dt.datetime.strptime(match.group(1), '%Y-%m-%d %H:%M').replace(tzinfo=dt.timezone.utc) if match else None


def time_box_entries(text):
    """Read active entries in any supported format and skip the example."""
    return [re.sub(r'^> ?', '', line) for line in section(text, 'In progress').splitlines()
            if re.match(r'(> ?)?(- )?\*\*.+? — ', line) and '**A…… — ' not in line]


def box_actions(text, at):
    """Time-box checks on the 'In progress' section of PLAN.md (GOAL.md, 'While proving')."""
    entries = time_box_entries(text)
    actions = []
    try:
        events = pace.read(pace.JOURNAL)
        job = pace.current(events, int(at.timestamp()))
        if events:
            singles = (ROOT / 'SINGLES.md').read_text() if (ROOT / 'SINGLES.md').exists() else ''
            _, _, eligible, filed = pace.totals(pace.with_singles(events, singles), 0, int(at.timestamp()))
            losses = {e['target'] for e in events if e.get('kind', '').startswith('lost-')}
            for path in eligible.keys() - filed.keys() - losses:
                if at.timestamp() - eligible[path] >= 900:
                    actions.append(f'OVERDUE {path}: reconcile the authorized filing before another write')
        if pace.review_due(events, int(at.timestamp())):
            actions.append('REVIEW DUE after 24 active hours. Run pace.py report --active-day and record the decision')
    except (OSError, ValueError, TypeError, KeyError):
        job = None
        actions.append('Check the local pace journal before resuming timed work')
    if job and job['stage'] in ('fast', 'ordinary', 'exceptional') and not entries:
        actions.append(f"Add Timer: {job['target']} to PLAN.md In progress or stop the proof timer")
    if job and (alert := pace.warning(job)):
        actions.append(alert)
    if job and job['running'] is None:
        actions.append(f"PAUSED {job['target']}: resume the timer before working on it")

    if len(entries) > 1:
        actions.append(f'PLAN.md lists {len(entries)} problems in progress. Only one is allowed: move filed ones to '
                       '"Waiting on the platform" and park the rest')
    for entry in entries:
        name = re.match(r'(?:- )?\*\*(.+?) — ', entry).group(1)
        timer = re.search(r'Timer: ([^\s]+)', entry)
        if timer:
            if not job or timer[1] != job['target']:
                actions.append(f'{name}: reconcile Timer with pace.py report before more work')
            continue
        start, end = stamp('Started', entry), stamp('Box ends', entry)
        if not start or not end:
            actions.append(f'{name}: start pace.py and write "Timer: PATH" (legacy "Started:" and "Box ends:") in its '
                           'PLAN.md entry before any more proof work')
            continue
        # The answer counts only when it starts with yes or no: "unverified" or "to be assessed" is not an answer.
        answer = re.search(r'Half-time answer[^:]*:\s*(yes|no)\b', entry, re.I)
        if at > end:
            actions.append(f'TIME BOX OVER for {name} (it ended {age(end.isoformat(), at)} ago): write down the one '
                           'obstacle, move it to PARKED.md and stop work on it')
        elif answer and answer.group(1).lower() == 'no':
            actions.append(f'PARK NOW {name}: its half-time answer is no. Write down the one obstacle, move it to '
                           'PARKED.md and stop work on it')
        elif at > start+(end-start)/2 and not answer:
            actions.append(f'HALF-TIME ANSWER due for {name}: start the answer in its PLAN.md entry with "yes" or "no": '
                           'is there a route to a single proof file inside the checker limits, with every step named? '
                           'Unverified or not yet assessed means no. If no, park it now')
    return actions


def parked_actions(text, hours=3):
    """Parked means stopped: flag proof work committed to a problem while PLAN.md listed it as parked."""
    parked = set(re.findall(r'\]\(problems/([^/)]+)/', parked_section(text)))
    if not parked:
        return []
    try:
        log = subprocess.run(['git', 'log', f'--since={hours}.hours', '--name-only', '--format=#%H', '--', 'problems'],
                             capture_output=True, text=True, timeout=60, cwd=ROOT).stdout
    except (subprocess.TimeoutExpired, OSError):
        return []
    counts, newest, commit = {}, {}, None
    for line in log.splitlines():
        if line.startswith('#'):
            commit, seen = line[1:], set()
            continue
        parts = line.split('/')
        if len(parts) < 3 or parts[1] not in parked or parts[-1] == 'README.md' or parts[1] in seen:
            continue
        seen.add(parts[1])
        counts[parts[1]] = counts.get(parts[1], 0)+1
        newest.setdefault(parts[1], commit)
    actions = []
    for name, commit in sorted(newest.items()):
        # A commit can record its final result and park the problem together.
        then = subprocess.run(['git', 'show', f'{commit}^:PLAN.md'], capture_output=True, text=True, cwd=ROOT).stdout
        if '<!-- filing-inventory -->' in then:
            then = subprocess.run(['git', 'show', f'{commit}^:PARKED.md'],
                                  capture_output=True, text=True, cwd=ROOT).stdout
        if f'](problems/{name}/' in parked_section(then):
            actions.append(f'STOP work on {name}: PARKED.md lists it as parked and it got {counts[name]} commits in the '
                           f'last {hours} hours. Parked means stopped; resuming needs a new idea written in PLAN.md and a '
                           'new time box (GOAL.md)')
    return actions


def recent_work(hours=3):
    """Per problem directory, the commits of the last hours that touched more than its README.

    The value is (commits, whether Lean was touched, minutes between the first and the last of them).
    """
    try:
        log = subprocess.run(['git', 'log', f'--since={hours}.hours', '--name-only', '--format=#%H %ct', '--', 'problems'],
                             capture_output=True, text=True, timeout=60, cwd=ROOT).stdout
    except (subprocess.TimeoutExpired, OSError):
        return {}
    return tally(log)


def tally(log):
    work, times, seen, stamp_ = {}, {}, set(), 0
    for line in log.splitlines():
        if line.startswith('#'):
            seen, fields = set(), line.split()
            stamp_ = int(fields[1]) if len(fields) > 1 else 0
            continue
        parts = line.split('/')
        if len(parts) < 3 or parts[-1] == 'README.md':
            continue
        count, lean, _ = work.get(parts[1], (0, False, 0))
        times.setdefault(parts[1], []).append(stamp_)
        span = (max(times[parts[1]])-min(times[parts[1]]))//60
        work[parts[1]] = (count+(parts[1] not in seen), lean or line.endswith('.lean'), span)
        seen.add(parts[1])
    return work


FAST_LANE_MINUTES = 30


def read_watcher(status):
    """Read the recorded state and check whether a process holds the watcher lock."""
    try:
        info = json.loads(status.read_text())
    except (OSError, ValueError):
        return {}, False
    if not isinstance(info, dict):
        return {}, False
    # A replacement may hold the lock while the status still names its predecessor.
    try:
        with status.with_name('lock').open() as lock:
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                return info, True
    except OSError:
        pass
    return info, False


def background_filing(info, locally_checked=False):
    phase = info.get('phase')
    return (
        phase in ('submitting', 'waiting_for_checker')
        or (locally_checked and phase in ('checking', 'waiting_for_network'))
        or (phase == 'waiting_for_network'
            and (info.get('reason') or '').startswith('checker accepted;'))
    )


def checked_entries(text):
    entries = []
    for label, row in re.findall(r'^\| *([^|\n]+?) *\|([^\n]*)',
                                 section(text, 'Checked, not filed'), re.M):
        if label in ('Problem', '---'):
            continue
        if identifier := re.fullmatch(r'`?([\w.-]+)`?', label):
            entries.append((identifier[1], row))
            continue
        paths = set(re.findall(r'\]\((?:proofs|reductions)/([\w.-]+)\.lean\)', row))
        if len(paths) == 1:
            entries.append((paths.pop(), row))
    return entries


def checked_rows(text):
    return [name for name, _ in checked_entries(text)]


def filing_check_time(row):
    retry = re.search(r'Next check at (\d{4}-\d{2}-\d{2} \d{2}:\d{2}(?::\d{2})?) UTC\b', row)
    if retry:
        try:
            return dt.datetime.fromisoformat(retry[1]).replace(tzinfo=dt.timezone.utc)
        except ValueError:
            pass
    return None


def unfiled_actions(text, pending_paths=(), site_retry=None, at=None, *, receipt_retry=None, github_retry=None):
    """Actions for checked submissions awaiting a verified filing."""
    at = at or dt.datetime.now(dt.timezone.utc)
    actions = []
    for name, row in checked_entries(text):
        retry_at = filing_check_time(row)
        receipt_check = 'Next check via site receipts.' in row
        github_check = 'Next check via GitHub.' in row
        native_git_check = 'Next check via native Git.' in row
        service_retry = dt.datetime.fromisoformat(receipt_retry) if receipt_check and receipt_retry else None
        if github_check and github_retry:
            service_retry = max(service_retry or at, github_retry)
        for kind, directory in (('proof', 'proofs'), ('reduction', 'reductions')):
            path = Path(directory) / f'{name}.lean'
            if path.as_posix() not in pending_paths and (ROOT / path).is_file():
                info, running = read_watcher(ROOT/'.oma'/'watch'/name/'status.json')
                phase, url = info.get('phase'), info.get('url')
                label = 'FILE NOW'
                if url and phase == 'proof_submitted':
                    detail = f'The watcher recorded {url}. Verify it and move the row to "Waiting on the platform"'
                elif running and background_filing(info, locally_checked=True):
                    # The locked watcher owns retries until filing succeeds or it stops.
                    break
                elif running:
                    detail = f'The filing watcher is running (PID {info["pid"]}, {phase})'
                    if info.get('reason'):
                        detail += f'. Last report at {info.get("updated_utc", "unknown time")}: {info["reason"]}'
                elif phase in UNCERTAIN:
                    label = 'CHECK FILING'
                    candidate = info.get('pending_pr')
                    detail = (f'The watcher stopped while verifying {candidate}. Confirm the PR head and file'
                              if candidate else
                              'The watcher stopped during submission. Verify the fork branch and search for the PR before restarting')
                    if info.get('branch') and info.get('head'):
                        detail += f'. Recorded branch {info["branch"]} at {info["head"]}'
                    retry_at = watcher_retry_time(info, at, retry_at, github_retry)
                    if at < retry_at:
                        label = 'FILING DEFERRED'
                        precision = 'seconds' if retry_at.second or retry_at.microsecond else 'minutes'
                        timestamp = retry_at.isoformat(sep=' ', timespec=precision).removesuffix('+00:00')
                        detail += f'. Next check at {timestamp} UTC. Continue independent work'
                    elif info.get('branch') and info.get('head'):
                        source_flag = '--proof' if kind == 'proof' else '--reduction-file'
                        detail += (f'. Run python3 scripts/watch_submission.py {name} '
                                   f'{source_flag} {path} --reconcile')
                elif retry_at and service_retry and service_retry > max(at, retry_at):
                    label = 'FILING DEFERRED'
                    detail = (f'Its {kind} is checked. Next check at '
                              f'{service_retry:%Y-%m-%d %H:%M:%S} UTC after the required service cooldown. '
                              'Continue independent work')
                elif retry_at and at < retry_at:
                    label = 'FILING DEFERRED'
                    precision = 'seconds' if retry_at.second else 'minutes'
                    timestamp = retry_at.isoformat(sep=' ', timespec=precision).removesuffix('+00:00')
                    detail = (f'Its {kind} is checked. Next check at {timestamp} UTC. '
                              'Continue independent work while the check is deferred')
                elif retry_at:
                    label = 'CHECK FILING'
                    subject = ('receipt check' if receipt_check else
                               'native Git check' if native_git_check else 'check')
                    detail = (f'The scheduled {subject} is due. Verify the dependency recorded in filings.json '
                              'and update the row. If the check is unavailable, schedule the next check '
                              'and continue independent work')
                elif site_retry:
                    label = 'FILING DEFERRED'
                    detail = (f'Its {kind} is checked. Site POSTs can resume at {site_retry}. '
                              'Continue independent work and verify the prerequisite and competition before filing')
                else:
                    detail = (f'Its {kind} is checked. Reconcile any pending write and verify the prerequisite '
                              f'and live competition before running python3 scripts/site_submit.py {path}. '
                              'Use a PR watcher for explicit fallback')
                actions.append(f'{label} {name}: {detail}')
                break
    return actions


def unboxed_actions(text, work, hours=3, handed_limit=120):
    """A screen that turned into proof work: Lean or several commits on a problem that has no time box.

    A problem that is filed, checked or parked may get short follow-up (records, a refreshed check).
    Longer work on it is new research on its open part and needs its own time box too.
    """
    boxed = '\n'.join(entry for entry in time_box_entries(text)
                      if 'Timer: ' in entry or (stamp('Started', entry) and stamp('Box ends', entry)))
    waiting = section(text, 'Waiting on the platform')
    handed = waiting + parked_section(text) + section(text, 'Checked, not filed')
    filed = set(re.findall(r'^\| *\[[^\]\n]+\]\((?:proofs|reductions|statements)/([\w.-]+)\.lean\) *\|',
                           waiting, re.M))
    actions = []
    filed.update(match[1].lower() for ident in list(filed)
                 if (match := re.match(r'(Erdos\d+)\.erdos_', ident)))
    for name, (count, lean, minutes) in sorted(work.items()):
        # A proof finished within 30 minutes needs no entry (GOAL.md, the fast lane); after that it needs a box.
        if (f'Timer: proofs/{name}.lean' in boxed or f'](problems/{name}/' in boxed
                or not (lean or count >= 4) or minutes < FAST_LANE_MINUTES):
            continue
        what = 'Lean files' if lean else 'more than a screen'
        if name in filed or f'](problems/{name}/' in handed:
            if minutes < handed_limit:
                continue
            actions.append(f'NO TIME BOX on {name}: {count} commits with {what} over {minutes} minutes on a problem '
                           'that is already filed, checked or parked. Follow-up research on its open part is new '
                           'proof work. Box it ("Timer: PATH") only if a named, finite obligation remains and the work clearly '
                           'leads to a solve; partial bounds do not count. Otherwise stop, record the obstacle and switch '
                           '(GOAL.md, Time boxes)')
            continue
        actions.append(f'NO TIME BOX on {name}: {count} commits with {what} in the last {hours} hours, and PLAN.md does '
                       'not list it as in progress. The fast lane is 30 active minutes. Move it to "In progress" with '
                       '"Timer: PATH" now, or stop and record it in CANDIDATES.md')
    return actions


def research_note_actions(count, hours=3, limit=12):
    """Research written into CANDIDATES.md is proof work without a time box: a screen is one entry per lead."""
    if count <= limit:
        return []
    return [f'RESEARCH OUTSIDE A TIME BOX: {count} commits adding lines to CANDIDATES.md or CANDIDATES-notes.md in the last {hours} hours. A screen is the six '
            'checks and one entry per lead. Stop adding results there: pick the one lead with a route to a proof file, '
            'give it an "In progress" entry with "Timer: PATH", and drop the others (GOAL.md)']


def candidate_file_actions(text, limit=5_000, *, at=None, github_retry=None):
    """Report due lead checks and keep the candidate queue short."""
    at = at or dt.datetime.now(dt.timezone.utc)
    actions = []
    if re.search(r'^## Dropped leads|^- \d{4}-\d\d-\d\d, ', text, re.MULTILINE):
        actions.append('Move dropped decisions to CANDIDATES-dropped.md')
    if len(text.encode()) > limit:
        actions.append(f'CANDIDATES.md IS {len(text.encode()) // 1000} KB: it must stay a short queue the agent can read '
                       'whole. Move research notes into CANDIDATES-notes.md (grep only) and cut long table cells to a '
                       'few sentences (GOAL.md)')
    due = []
    for row in section(text, 'Leads to screen').splitlines():
        if not row.startswith('| ') or (scheduled := filing_check_time(row)) is None:
            continue
        if 'Next check via GitHub.' in row and github_retry:
            scheduled = max(scheduled, github_retry)
        if scheduled <= at:
            label = row.split('|', 2)[1].strip()
            due.append(f'SCREEN LEAD {label}: finish the scheduled check in CANDIDATES.md')
    if '## Ready' in text and not any(
        row.startswith('| ') and not row.startswith(('| Problem', '| ---'))
        for row in section(text, 'Ready').splitlines()
    ) and not due:
        actions.append('READY QUEUE EMPTY: screen leads from "Leads to screen" one at a time (one entry each) using pipeline.py until '
                       'one passes all six screens, then start it with a time box')
    return actions + due


def candidate_text():
    try:
        return (ROOT / 'CANDIDATES.md').read_text()
    except OSError:
        return ''


def candidate_commits(hours=3):
    try:
        log = subprocess.run(['git', 'log', f'--since={hours}.hours', '--format=tformat:#', '--numstat', '--',
                              'CANDIDATES.md', 'CANDIDATES-notes.md'],
                             capture_output=True, text=True, timeout=60, cwd=ROOT).stdout
    except (subprocess.TimeoutExpired, OSError):
        return 0
    return count_adding_commits(log)


def count_adding_commits(log):
    """Commits (each opened by a '#' line) in which some file gained lines; notes moved to the archive count too."""
    commits = log.split('#')[1:]
    return sum(any(line.split('\t', 1)[0].isdecimal() and int(line.split('\t', 1)[0]) > 0
                   for line in chunk.splitlines()) for chunk in commits)


def watcher_retry_time(info, at, *deadlines):
    """Combine the saved watcher deadline with applicable plan and service deadlines."""
    deadlines = [deadline for deadline in deadlines if deadline is not None]
    try:
        retry = dt.datetime.fromisoformat(info.get('next_retry_utc', ''))
    except (TypeError, ValueError):
        retry = None
    if retry and retry.tzinfo:
        deadlines.append(retry.astimezone(dt.timezone.utc))
    return max([at, *deadlines])


def waiting_checks(text, at, *, github_retry=None, receipt_retry=None):
    """Describe exact checks scheduled before the staged watcher table."""
    waiting = section(text, 'Waiting on the platform').partition('Staged submissions whose watchers')[0]
    checks = []
    try:
        polls = json.loads((ROOT / '.oma/pipeline-polls.json').read_text())
    except (OSError, ValueError):
        polls = {}
    for row in waiting.splitlines():
        if not row.startswith('|') or (scheduled := filing_check_time(row)) is None:
            continue
        label = row.split('|', 2)[1].strip()
        link = re.fullmatch(r'\[([^\]]+)\]\(([^)]*)\)', label)
        path = None
        if link:
            label = link[1]
            if re.fullmatch(r"(?:proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean", link[2]):
                path = link[2]
        via_receipts = 'Next check via site receipts.' in row
        via_native_git = 'Next check via native Git.' in row
        via_github = 'Next check via GitHub.' in row or not (via_receipts or via_native_git)
        deadlines = [scheduled]
        services = []
        if via_receipts:
            services.append('site_receipts')
            # Only a verified pending receipt with an existing PR can defer a routine poll.
            receipt = re.search(r'Site receipt #?(\d+)\]', row)
            if (receipt and row.count('|') >= 3 and 'pull/' in row.split('|')[2] and path and isinstance(polls, dict)
                    and not via_native_git and not via_github):
                poll = polls.get(path)
                if (isinstance(poll, list) and len(poll) == 2 and poll[0] == receipt[1]
                        and isinstance(poll[1], int) and scheduled.timestamp() <= poll[1] <= at.timestamp()):
                    deadlines.append(dt.datetime.fromtimestamp(poll[1], dt.timezone.utc) + dt.timedelta(hours=2))
            if receipt_retry:
                deadlines.append(dt.datetime.fromisoformat(receipt_retry))
        if via_github:
            services.append('github')
            if github_retry:
                deadlines.append(github_retry)
        if via_native_git:
            services.append('native_git')
        deadline = max(deadlines)
        checks.append(dict(label=label, path=path, services=services, due=deadline <= at,
                           scheduled_utc=scheduled.isoformat(timespec='seconds'),
                           next_check_utc=deadline.isoformat(timespec='seconds')))
    return checks


def waiting_actions(text, at, *, github_retry=None, receipt_retry=None):
    actions = []
    for check in waiting_checks(text, at, github_retry=github_retry, receipt_retry=receipt_retry):
        label = check['label']
        if check['due']:
            method = ' by native Git' if check['services'] == ['native_git'] else ''
            actions.append(f'CHECK FILING {label}: verify the scheduled outcome in filings.json{method}')
        else:
            deadline = dt.datetime.fromisoformat(check['next_check_utc'])
            actions.append(f'FILING DEFERRED WAITING {label}: next check at '
                           f'{deadline:%Y-%m-%d %H:%M:%S} UTC')
    return actions


def staged_actions(text, pending_paths=(), *, at=None, github_retry=None):
    """Report staged files whose prerequisite watcher needs attention."""
    at = at or dt.datetime.now(dt.timezone.utc)
    staged = section(text, 'Waiting on the platform').partition('Staged submissions whose watchers')[2]
    actions = []
    entries = ((row, path) for row in staged.splitlines()
               for path in re.findall(r'\]\(((?:proofs|reductions)/[\w.-]+\.lean)\)', row))
    for row, path in entries:
        if path in pending_paths:
            continue
        name = Path(path).stem
        info, running = read_watcher(ROOT/'.oma'/'watch'/name/'status.json')
        phase, url = info.get('phase'), info.get('url')
        if running and not (url and phase == 'proof_submitted'):
            continue
        if url and phase == 'proof_submitted':
            detail = f'verify the recorded PR {url} and update PLAN.md'
        elif phase in UNCERTAIN:
            detail = 'reconcile the recorded fork branch with upstream before restarting'
            if info.get('branch') and info.get('head'):
                detail += f' ({info["branch"]} at {info["head"]})'
        else:
            detail = 'verify the prerequisite and restore its filing watcher'
        retry_at = watcher_retry_time(info, at, filing_check_time(row), github_retry)
        if retry_at > at:
            actions.append(f'FILING DEFERRED STAGED {name}: at {retry_at:%Y-%m-%d %H:%M:%S} UTC, {detail}')
        else:
            actions.append(f'STAGED {name}: {detail}')
    return actions


def receipt_actions(text, singles, at, *, github_retry=None, receipt_retry=None):
    """A later receipt poll must not hide a missing PR or an unclassified row."""
    actions = []
    if receipt_retry:
        receipt_retry = dt.datetime.fromisoformat(receipt_retry)
    due = max(t for t in (at, github_retry, receipt_retry) if t is not None)
    scheduled = {check["path"] for check in waiting_checks(text, at)}
    for path, receipt, _, cell in filing.rows(text):
        state = filing.competition(cell)
        if path in singles or state in {'rival', 'covered'}:
            continue
        if state == 'site':
            if path not in scheduled:
                actions.append(f'CHECK FILING {path} (receipt #{receipt}) on the site and schedule the next check')
            continue
        if state == 'unknown' and path in scheduled:
            continue  # waiting_actions owns this retry
        if state in ('authorization', 'platform'):
            if path not in scheduled:
                actions.append(f'BLOCKED {path} (receipt #{receipt}): resolve {state} before any send')
            continue
        label = 'CHECK PR' if state == 'clear' else 'REVIEW RIVALS'
        action = (f'{label} {path} (receipt #{receipt}): verify competition and enclosing proofs, '
                  'set competition in filings.json and reconcile the missing PR')
        if due > at:
            action = f'FILING DEFERRED {action} at {due:%Y-%m-%d %H:%M:%S} UTC'
        actions.append(action)
    return actions


def plan_actions(at):
    text = ledger.plan(PLAN) if PLAN.exists() else ''
    attempts = pending_attempts()
    pending_paths = {path for _, record in attempts for path in record['blobs']}
    retry_times = {name: filing_check_time(row) for name, row in checked_entries(text)}
    site = []
    cooldown = site_reconciliation_cooldown(at) if attempts else None
    for attempt, record in attempts:
        for path, blob in record['blobs'].items():
            retry_at = retry_times.get(Path(path).stem) or at
            if cooldown:
                retry_at = max(retry_at, dt.datetime.fromisoformat(cooldown))
            if retry_at and at < retry_at:
                site.append(f'FILING DEFERRED SITE {attempt}: reconcile @{record["handle"]} receipt for '
                            f'{path} (blob {blob}) at {retry_at:%Y-%m-%d %H:%M:%S} UTC')
            else:
                site.append(f'SITE {attempt}: verify @{record["handle"]} receipt for {path} (blob {blob}). '
                            f'Run site_submit.py --verify-receipt {attempt} NUMBER or '
                            f'site_submit.py --verify-attempt {attempt} SUBMISSION')
    github_retry = dt.datetime.fromtimestamp(throttle_deadline(SCAN_COOLDOWN), dt.timezone.utc)
    receipt_retry = site_receipt_cooldown()
    return (site + unfiled_actions(text, pending_paths, site_post_cooldown(at), at=at,
                                   receipt_retry=receipt_retry,
                                   github_retry=github_retry)
            + receipt_actions(text, filing.recorded_paths(ROOT/'SINGLES.md'), at,
                              github_retry=github_retry, receipt_retry=receipt_retry)
            + waiting_actions(text, at, github_retry=github_retry, receipt_retry=receipt_retry)
            + staged_actions(text, pending_paths, at=at, github_retry=github_retry)
            + box_actions(text, at) + parked_actions(text) + unboxed_actions(text, recent_work())
            + research_note_actions(candidate_commits())
            + candidate_file_actions(candidate_text(), at=at, github_retry=github_retry)
            + plan_log_actions(text))


def group_actions(actions, least=3):
    """Merge display lines that differ only in the item name, e.g. 28 due filing checks."""
    pattern = re.compile(r'^(FILE NOW|CHECK FILING|FILING DEFERRED) (.+?): (.+)$', re.S)
    groups = {}
    for action in actions:
        match = pattern.match(action)
        key = (match.group(1), match.group(3)) if match else action
        groups.setdefault(key, []).append(match.group(2) if match else None)
    lines = []
    for key, names in groups.items():
        if isinstance(key, tuple) and len(names) >= least:
            lines.append(f'{key[0]} ({len(names)}): {", ".join(names)}: {key[1]}')
        elif isinstance(key, tuple):
            lines.extend(f'{key[0]} {name}: {key[1]}' for name in names)
        else:
            lines.append(key)
    return lines


def separate_deferred(actions):
    immediate, deferred = [], []
    for action in actions:
        (deferred if action.startswith('FILING DEFERRED ') else immediate).append(action)
    return immediate, deferred


def find_rivals(pr, others, me):
    paths = {f['path'] for f in pr.get('files') or []}
    companion = f'proofs/{problem_id(pr)}.lean' if kind(pr) == 'statement' else None
    rivals = []
    for other in others:
        author = other['author']
        if author['login'] == me or author.get('is_bot') or other['state'] == 'CLOSED':
            continue
        other_paths = {f['path'] for f in other.get('files') or []}
        overlap = paths & other_paths
        if not overlap and companion not in other_paths:
            continue
        categories = sorted({path.split('/')[0].rstrip('s') for path in other_paths})
        rivals.append(dict(number=other['number'], author=author['login'],
                           state=other['state'].lower(), what=', '.join(categories),
                           same_file=bool(overlap), overlapping_paths=sorted(overlap), companion_proof=companion in other_paths))
    return rivals


def merged_rival(rivals):
    """Confirm the overlapping file is actually on main after a batch merge."""
    for rival in rivals:
        if rival['state'] != 'merged' or not rival['same_file']:
            continue
        for path in rival['overlapping_paths']:
            response = gh('api', f'repos/{UPSTREAM}/contents/{quote(path, safe="/")}?ref=main',
                          '--jq', '{path, type}', attempts=1)
            if response == {'path': path, 'type': 'file'}:
                return rival
    return None


def advice(pr, rivals, merging, at, health=None):
    phase, _ = pr_outcome(pr)
    if phase == 'rival_merged_first':
        return 'Rival merged first: measure with tools/prooflen.py; rebase as a modification if 5% and 20 characters shorter, else close'
    if phase == 'declined':
        return 'Declined by the merger: read the comment; close if it cannot merge'
    if phase == 'ci_failed':
        return 'CI failed: fix and push'
    note = queue_note(pr, health or {})
    earlier = [r for r in rivals if r['state'] == 'open' and r['number'] < pr['number'] and r['same_file']]
    later = [r for r in rivals if r['state'] == 'open' and r['number'] > pr['number'] and r['companion_proof']]
    if kind(pr) == 'statement':
        text = 'In the queue; do not push. Do not file the proof before this merges; keep a watcher running'
        if later:
            text += f'. A rival proof (#{later[0]["number"]}) was filed early and will be rejected for good'
    else:
        text = 'In the queue; do not push while its head has a check (a push is a new head that must be checked again)'
    if earlier:
        text += f'. #{earlier[0]["number"]} was filed earlier for the same file and is served first'
    return text+('. '+note if note else '')


def do_now(open_prs, health, watched=()):
    """Actions that must not wait for the current proof work, most urgent first."""
    actions = []
    proofs_filed = {pr['id'] for pr in open_prs if pr['kind'] == 'proof'}
    statements = sorted((pr for pr in open_prs if pr['kind'] == 'statement'), key=lambda pr: pr['number'])
    for pr in statements:
        if pr['id'] in proofs_filed:
            continue
        if (ROOT/'proofs'/f'{pr["id"]}.lean').is_file():
            if pr['id'] not in watched:
                actions.append(f'START A WATCHER for {pr["id"]}: its statement #{pr["number"]} is in the queue and the proof '
                               'must be filed within minutes of the merge, never before it (a proof filed early is '
                               f'rejected for good). Run in the background: python3 scripts/watch_submission.py {pr["id"]} '
                               f'--proof proofs/{pr["id"]}.lean --statement statements/{pr["id"]}.lean --run')
        else:
            actions.append(f'{pr["id"]}: statement #{pr["number"]} is filed without a proof in proofs/. '
                           'Finish and file the proof before any new problem')
    for pr in open_prs:
        if pr['next'].startswith('LOST') or pr['next'].startswith('Rival merged') or pr['next'].startswith('CI failed') \
                or pr['next'].startswith('Declined'):
            actions.append(f'#{pr["number"]} {pr["id"]}: {pr["next"]}')
        elif (pr['ci'] == 'no CI result' and pr.get('head_age_minutes', 0) >= 60
              and not pr.get('head_warning') and not pr.get('rivals_unreadable')
              and refresh_allowed(pr, health)):
            # The merger gives a verdict only to a finished check. A head with no check an hour after it was
            # pushed will not get one by waiting (2026-11-30: #101688 and #81205 merged 11 minutes after one push).
            actions.append(f'PUSH ONCE to #{pr["number"]} {pr["id"]}: its head is {pr["head_age_minutes"]//60}h old and '
                           'has no check, so the merger has nothing to give a verdict to. One empty commit starts the '
                           f'check ({pr.get("refreshes") or 0} refreshes so far; record the new count in filings.json). '
                           'Only one machine should push; a second push cancels the running check')
    # Pushes first: each one takes a minute and starts a check that needs time before the merger arrives.
    return sorted(actions, key=lambda text: not text.startswith('PUSH ONCE'))


def rival_searches(prs):
    """Share each problem search across its statement, proof and reduction PRs."""
    problems = dict.fromkeys(problem_id(pr).split('.R')[0] for pr in prs)
    with ThreadPoolExecutor(max_workers=3) as queries:
        answers = queries.map(
            lambda problem: gh('pr', 'list', '--repo', UPSTREAM, '--search', problem,
                               '--state', 'all', '--limit', '30', '--json', 'number,state,author,createdAt,title,files'),
            problems,
        )
        return dict(zip(problems, answers))


def collect_frontier(at):
    """Read and save merger progress without inspecting individual filings."""
    # Query by merge time first. Unrelated updates to old PRs can crowd recent merges out of the results.
    recent_since = (at-dt.timedelta(hours=1)).isoformat(timespec='seconds').replace('+00:00', 'Z')
    merge_list = ('pr', 'list', '--repo', UPSTREAM, '--state', 'merged',
                  '--limit', '100', '--json', 'number,mergedAt,createdAt')
    merged = gh(*merge_list, '--search', f'merged:>={recent_since} sort:updated-desc')
    if merged == []:
        merged = gh(*merge_list, '--search', 'is:merged sort:updated-desc')
    health = dict(reachable=merged is not None)
    if merged:
        earliest = at - dt.timedelta(hours=1)
        merged = [row for row in merged if parse_time(row['mergedAt']) >= earliest]
    if merged:
        merged.sort(key=lambda m: m['mergedAt'], reverse=True)
        health.update(last_merge=merged[0]['mergedAt'], last_merge_age=age(merged[0]['mergedAt'], at),
                      merging=(at-parse_time(merged[0]['mergedAt'])).total_seconds() < 1800)
        front = frontier_of(merged)
        previous = max(frontier_history(), default=None, key=lambda observation: observation[0])
        if inconsistent_frontier(at, front['number'], previous):
            health['frontier_warning'] = (
                f"sample selected #{front['number']} while the recent saved estimate was "
                f"#{previous[1]}; #{max(row['number'] for row in merged)} "
                "was the highest number in the sample")
            return health
        health.update(frontier=front['number'], frontier_filed_ago=age(front['createdAt'], at),
                      frontier_created=front['createdAt'])
        rate, source = merge_rate(front['number'], at)
        health.update(merge_rate=rate, merge_rate_source=source)
    return health


def collect(*, frontier_only=False):
    at = dt.datetime.now(dt.timezone.utc)
    health = collect_frontier(at)
    data = dict(checked_utc=at.isoformat(timespec='seconds'), platform=health,
                frontier_gateway_failure=SCAN_GATEWAY_FAILURE.is_set())
    if frontier_only:
        return dict(data, open_reachable=False, open=[], frontier_only=True,
                    queue_throttled=SCAN_THROTTLED.is_set(),
                    queue_gateway_failure=SCAN_GATEWAY_FAILURE.is_set())

    newest = gh('pr', 'list', '--repo', UPSTREAM, '--state', 'all', '--limit', '1', '--json', 'number')
    if health.get('frontier'):
        lag_hours = (at-parse_time(health['frontier_created'])).total_seconds()/3600
        if newest and lag_hours > 0:
            health['backlog'] = max(0, newest[0]['number']-health['frontier'])
            health['queue_lag_hours'] = round(lag_hours, 1)
    runs = gh('run', 'list', '--repo', UPSTREAM, '--limit', '20', '--json', 'conclusion,status')
    if runs:
        done = [r['conclusion'] for r in runs if r.get('conclusion')]
        health['startup_failures_in_last_20_runs'] = done.count('startup_failure')
    merging = health.get('merging', False)

    # One light listing, then one request per pull request: a single heavy query times out when GitHub is slow.
    numbers = gh('pr', 'list', '--repo', UPSTREAM, '--author', '@me', '--state', 'open', '--limit', '100', '--json', 'number')
    prs = None
    if numbers is not None:
        with ThreadPoolExecutor(max_workers=3) as queries:
            answers = list(queries.map(
                lambda n: read_pr(n['number']),
                numbers,
            ))
        prs = []
        data['open_unreadable'] = []
        for number, pr in zip(numbers, answers):
            if not isinstance(pr, dict) or not isinstance(pr.get('files'), list):
                data['open_unreadable'].append(number['number'])
                continue
            prs.append(pr)
    data['open'] = []
    unchecked = []
    me = (gh('api', 'user') or {}).get('login')
    rival_answers = rival_searches(prs or [])
    for pr in prs or []:
        pid = problem_id(pr)
        others = rival_answers[pid.split('.R')[0]]
        rivals = find_rivals(pr, others or [], me) if me else []
        same = merged_rival(rivals) if not pr_modifies(pr) else None
        commits = pr.get('commits') or []
        head_message = commits[-1].get('messageHeadline', '') if commits else ''
        rescan_requested = head_message.startswith((
            'Request merger rescan for ',
            'Refresh for the merger rescan',
            'Refresh the platform check for ',
        ))
        pr.setdefault('number', pr.get('number'))
        data['open'].append(dict(number=pr['number'], id=pid, kind=kind(pr), age=age(pr['createdAt'], at),
                                 ci=ci_summary(pr), verdict=last_verdict(pr), stale=is_stale(pr, at),
                                 head_age_minutes=head_age_minutes(pr, at),
                                 rescan_requested=rescan_requested,
                                 rivals=rivals, rivals_unreadable=others is None or me is None, url=pr['url'],
                                 next=(f'LOST: #{same["number"]} by @{same["author"]} merged the same {kind(pr)} file. '
                                       +('Adapt the proof to the merged statement and close this one'
                                         if kind(pr) == 'statement' else
                                         'Measure with tools/prooflen.py; rebase as a modification if 5% and 20 characters shorter, else close')
                                       if same else advice(pr, rivals, merging, at, health))))
        entry = data['open'][-1]
        if entry['ci'] == 'no CI result' and entry['head_age_minutes'] > 60:
            unchecked.append((pr, entry))
    heads = fork_heads(pr for pr, _ in unchecked)
    with ThreadPoolExecutor(max_workers=3) as queries:
        refreshes = queries.map(refresh_count, (pr['number'] for pr, _ in unchecked))
        for (pr, entry), count in zip(unchecked, refreshes):
            number = pr['number']
            entry['refreshes'] = count
            fork_sha = heads.get(number)
            if not fork_sha:
                entry['head_warning'] = 'could not verify the fork branch'
            elif fork_sha != pr.get('headRefOid'):
                entry['head_warning'] = f'PR head has not caught up to fork commit {fork_sha[:10]}'
    data['open_reachable'] = prs is not None

    recent = gh('pr', 'list', '--repo', UPSTREAM, '--author', '@me', '--state', 'merged', '--limit', '10',
                '--json', 'number,title,mergedAt') or []
    data['merged_last_24h'] = [dict(number=p['number'], title=p['title'], merged=p['mergedAt']) for p in recent
                               if (at-parse_time(p['mergedAt'])).total_seconds() < 86400]

    data['queue_throttled'] = SCAN_THROTTLED.is_set()
    data['queue_gateway_failure'] = SCAN_GATEWAY_FAILURE.is_set()
    data['watchers'] = watcher_statuses(at)
    data['do_now'] = do_now(data['open'], health, {w['id'] for w in data['watchers'] if w['running']})
    local, data['deferred_filings'] = separate_deferred(plan_actions(at))
    filing = [action for action in local if action.startswith(('FILE NOW ', 'CHECK FILING '))]
    data['do_now'] = filing+data['do_now']+[action for action in local if action not in filing]
    return data


def watcher_statuses(at):
    checked = set(checked_rows(ledger.plan(PLAN))) if PLAN.exists() else set()
    watchers = []
    for status in sorted(ROOT.glob('.oma/watch/*/status.json')):
        info, alive = read_watcher(status)
        if not info.get('phase'):
            continue
        updated = age(info['updated_utc'], at)+' ago' if info.get('updated_utc') else 'unknown'
        watchers.append(dict(id=info.get('id', status.parent.name), phase=info['phase'],
                             running=alive, updated=updated, reason=info.get('reason'),
                             url=info.get('url'), next_retry_utc=info.get('next_retry_utc'),
                             background_filing=background_filing(info, status.parent.name in checked)))
    return watchers


def show_background(watchers):
    for watcher in watchers:
        if watcher['running'] and watcher.get('background_filing'):
            detail = watcher.get('reason') or watcher['phase'].replace('_', ' ')
            if watcher.get('next_retry_utc'):
                detail += f". Next check {watcher['next_retry_utc']}"
            print(f"BACKGROUND: {watcher['id']} filing watcher: {detail}")


def show(data, todo_only=False):
    if data.get('queue_throttled'):
        print('PR QUEUE: GitHub API cooldown is active. Use local actions and retry later.')
    health = data['platform']
    print(f'Status at {data["checked_utc"]} UTC\n')
    if not health['reachable']:
        print('PLATFORM: GitHub did not answer. Continue with local work and retry the queue check later.\n')
    elif 'last_merge' in health:
        state = 'merging' if health['merging'] else 'NOT MERGING'
        print(f'PLATFORM: {state}; last merge {health["last_merge_age"]} ago; '
              f'{health.get("startup_failures_in_last_20_runs", "?")} of the last 20 workflow runs failed to start')
        if health.get('frontier'):
            print(f'QUEUE: the merger is at about #{health["frontier"]}, filed {health["frontier_filed_ago"]} ago; '
                  f'{health.get("backlog", "?")} pull requests were filed after it. At {health["merge_rate"]:.0f} numbers '
                  f'an hour ({health["merge_rate_source"]}) a pull request filed now waits about '
                  f'{health.get("backlog", 0)/health["merge_rate"]/24:.1f} days')
        print()
    else:
        print('PLATFORM: no merge data returned.\n')
    unreadable = data.get('open_unreadable', [])
    if not data['open_reachable']:
        print('PR QUEUE: GitHub did not return the open pull request list.')
    elif unreadable:
        print('PR QUEUE: unable to read '+', '.join(f'#{number}' for number in unreadable)+'.')
    head_warnings = [pr for pr in data.get('open', []) if pr.get('head_warning')]
    for pr in head_warnings:
        print(f'PR QUEUE: #{pr["number"]} {pr["head_warning"]}.')
    rival_warnings = [pr['number'] for pr in data.get('open', []) if pr.get('rivals_unreadable')]
    if rival_warnings:
        print('PR QUEUE: rival search unavailable for '+', '.join(f'#{number}' for number in rival_warnings)+'.')
    show_background(data.get('watchers', []))
    for filing in data.get('deferred_filings', []):
        print(filing)
    actions = data.get('do_now', [])
    if actions:
        print(f'DO NOW ({len(actions)}): handle actionable items first')
    elif not data['open_reachable'] or unreadable or head_warnings or rival_warnings:
        print('DO NOW: queue check incomplete. Continue with eligible local work.')
    else:
        print('DO NOW: nothing. Carry on with the problem in progress')
    for number, action in enumerate(group_actions(data.get('do_now', [])), 1):
        print(f'  {number}. {action}')
    print()
    if todo_only:
        return
    print(f'OPEN PULL REQUESTS ({len(data["open"])})' if data['open_reachable'] else 'OPEN PULL REQUESTS: not reachable')
    for pr in data['open']:
        refreshes = f'; refreshes: {pr["refreshes"]}' if pr.get('refreshes') is not None else ''
        print(f'  #{pr["number"]} {pr["id"]} [{pr["kind"]}] open {pr["age"]}; CI: {pr["ci"]}{refreshes}')
        if pr['verdict']:
            print(f'      bot: {pr["verdict"]}')
        if pr['rivals']:
            print('      rivals: '+', '.join(f'#{r["number"]} @{r["author"]} ({r["what"]}, {r["state"]})' for r in pr['rivals']))
        print(f'      next: {pr["next"]}')
    for number in data.get('open_unreadable', []):
        print(f'  #{number}: GitHub did not answer for this one; run again')
    print(f'\nMERGED IN THE LAST 24 HOURS ({len(data["merged_last_24h"])})')
    for pr in data['merged_last_24h']:
        print(f'  #{pr["number"]} {pr["title"]} at {pr["merged"]}')
    print(f'\nWATCHERS ({len(data["watchers"])})')
    for w in data['watchers']:
        flag = 'running' if w['running'] else 'NOT RUNNING'
        waiting = w['phase'].startswith('waiting') or w['phase'] == 'checking'
        alarm = ''
        if not w['running']:
            if w['phase'] in UNCERTAIN:
                alarm = '  <-- reconcile the recorded branch before restarting'
            elif waiting:
                alarm = '  <-- inspect and restore the watcher'
        print(f'  {w["id"]}: {w["phase"]} ({flag}, updated {w["updated"]}){alarm}')
        if w['reason']:
            print(f'      reason: {w["reason"][:160]}')
        if w['running'] and w.get('next_retry_utc'):
            print(f'      next check: {w["next_retry_utc"]}')
    waiting_statements = [p for p in data['open'] if p['kind'] == 'statement']
    watched = {w['id'] for w in data['watchers'] if w['running']}
    for pr in waiting_statements:
        if pr['id'] not in watched:
            print(f'  no watcher is running for {pr["id"]}')


def site_receipt_cooldown():
    deadline = throttle_deadline(SITE_RECEIPT_COOLDOWN)
    if deadline > time.time():
        return dt.datetime.fromtimestamp(deadline, dt.timezone.utc).isoformat()


def defer_site_receipts(diagnostics):
    code = diagnostics.get('http_status')
    exhausted = diagnostics.get('x-ratelimit-remaining') == '0'
    retry_after = diagnostics.get('retry-after', '')
    if not (retry_after or exhausted or code in ('429', '500', '502', '503', '504')
            or diagnostics.get('curl_exit')
            or diagnostics.get('error') in ('TimeoutExpired', 'InvalidReceiptResponse')):
        return
    now = dt.datetime.now(dt.timezone.utc)
    reset = diagnostics.get('x-ratelimit-reset', '') if exhausted else ''
    delay = 300 if code == '429' or exhausted else 120
    deadline = retry_deadline(now, delay, retry_after, reset)
    record_throttle(SITE_RECEIPT_COOLDOWN, (deadline - now).total_seconds())
    diagnostics['next_retry_utc'] = site_receipt_cooldown()


def site_receipts(paths, diagnostics=None):
    """Read pending receipts independently of the GitHub queue scan."""
    if not paths:
        return {'paths': [], 'earliest': {}}
    if diagnostics is None:
        diagnostics = {}
    SITE_RECEIPT_LOCK.parent.mkdir(exist_ok=True)
    with SITE_RECEIPT_LOCK.open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            diagnostics.update(deferred=True, reason='receipt lookup already running')
            return None
        return fetch_site_receipts(paths, diagnostics)


def fetch_site_receipts(paths, diagnostics):
    if retry := site_receipt_cooldown():
        diagnostics.update(deferred=True, next_retry_utc=retry)
        return None
    try:
        with TemporaryDirectory() as directory:
            headers = Path(directory) / 'headers'
            try:
                result = subprocess.run(
                    ['curl', '--disable', '--silent', '--connect-timeout', '5', '--max-time', '12',
                     '--dump-header', str(headers), '--write-out', '\n%{http_code}', '--get',
                     'https://lefttosolve.com/api/queue', '--data-urlencode', 'view=earliest',
                     '--data-urlencode', 'paths='+','.join(paths)],
                    capture_output=True, text=True, timeout=13,
                )
            finally:
                diagnostics.update({name: clean(value) for name, value in response_headers(headers).items()})
        body, _, code = result.stdout.rpartition('\n')
        diagnostics.update(http_status=code, curl_exit=result.returncode)
        if result.returncode or code != '200':
            return None
        data = json.loads(body)
        if not isinstance(data, dict) or type(data.get('enabled')) is not bool:
            raise ValueError('missing or invalid queue enabled flag')
        if not data['enabled']:
            return {'paths': paths, 'enabled': False, 'live': False, 'earliest': {}}
        if type(data.get('live')) is not bool or not isinstance(data.get('earliest'), dict):
            raise ValueError('missing or invalid live queue receipts')
        earliest = {}
        for path, receipt in data['earliest'].items():
            if path not in paths:
                continue
            if (not isinstance(receipt, dict) or type(receipt.get('seq')) is not int
                    or not isinstance(receipt.get('handle'), str)):
                raise ValueError('invalid pending receipt')
            earliest[path] = receipt
        return {'paths': paths, 'enabled': True, 'live': data['live'], 'earliest': earliest}
    except ValueError:
        diagnostics['error'] = 'InvalidReceiptResponse'
        return None
    except (OSError, subprocess.SubprocessError) as error:
        diagnostics['error'] = type(error).__name__
        return None
    finally:
        defer_site_receipts(diagnostics)


def show_site_receipts(data):
    if not data['paths']:
        print('SITE QUEUE: no checked proof or reduction paths to look up')
    elif not data['enabled'] or not data['live']:
        print('SITE QUEUE: live intake is off')
    else:
        for path in data['paths']:
            receipt = data['earliest'].get(path)
            detail = (f"pending receipt #{receipt['seq']} by @{receipt['handle']}"
                      if receipt else 'no pending receipt')
            print(f'{path}: {detail}')



def incomplete_queue(data):
    """Whether the live PR details leave actions unverified."""
    return (data.get('queue_throttled') or data.get('queue_gateway_failure')
            or data.get('platform', {}).get('reachable') is False
            or (data.get('frontier_only') and not data['platform'].get('frontier'))
            or (not data.get('frontier_only') and not data['open_reachable']) or data.get('open_unreadable')
            or any(pr.get('head_warning') or pr.get('rivals_unreadable') for pr in data['open']))


def github_retry_utc():
    """Report the shared API deadline independently of broad scan failures."""
    deadline = throttle_deadline(SCAN_COOLDOWN)
    if deadline > time.time():
        return dt.datetime.fromtimestamp(deadline, dt.timezone.utc).isoformat(timespec='seconds')
    return None


def scan_failure_delay(path):
    try:
        delay = int(path.read_text())
    except (FileNotFoundError, ValueError):
        return SCAN_FAILURE_SECONDS
    return max(SCAN_FAILURE_SECONDS, min(delay, SCAN_MAX_FAILURE_SECONDS))


def record_scan_failure(path):
    # A quiet period starts a new incident. The scan lock serializes updates.
    last_failure = throttle_deadline(path)
    delay = SCAN_FAILURE_SECONDS
    if time.time() - last_failure < 2 * SCAN_MAX_FAILURE_SECONDS:
        delay = min(2 * scan_failure_delay(path), SCAN_MAX_FAILURE_SECONDS)
    path.write_text(str(delay))


def queue_cooldown(*, include_scan_failure=True, frontier_only=False):
    """Report the applicable GitHub deadline without a lock or network read."""
    deadlines = [(throttle_deadline(SCAN_COOLDOWN), 'a shared GitHub cooldown')]
    if include_scan_failure:
        deadlines.append((throttle_deadline(FRONTIER_FAILURE) + scan_failure_delay(FRONTIER_FAILURE),
                          'an unsuccessful or incomplete frontier lookup'))
        if not frontier_only:
            deadlines.append((throttle_deadline(SCAN_FAILURE) + scan_failure_delay(SCAN_FAILURE),
                              'an unsuccessful or incomplete live scan'))
    retry_at, reason = max(deadlines, key=lambda deadline: deadline[0])
    if retry_at > time.time():
        until = dt.datetime.fromtimestamp(retry_at, dt.timezone.utc).isoformat(timespec='seconds')
        return f'deferred after {reason} until {until}'
    return None


def local_snapshot(at, actions, deferred, offline):
    point = max(frontier_history(), default=None, key=lambda observation: observation[0])
    frontier = dict(at=point[0].isoformat(timespec='seconds'), number=point[1]) if point else None
    github_retry = github_retry_utc()
    receipt_retry = site_receipt_cooldown()
    scheduled = waiting_checks(ledger.plan(PLAN) if PLAN.exists() else '', at,
                               github_retry=dt.datetime.fromisoformat(github_retry) if github_retry else None,
                               receipt_retry=receipt_retry)
    return dict(scheduled_filing_checks=scheduled, do_now=actions, deferred_filings=deferred, watchers=watcher_statuses(at), queue_cooldown=queue_cooldown(),
                frontier_cooldown=queue_cooldown(frontier_only=True),
                saved_frontier=frontier, github_retry_utc=github_retry,
                site_post_retry_utc=site_post_cooldown(at),
                site_receipt_retry_utc=receipt_retry,
                site_reconciliation_retry_utc=site_reconciliation_cooldown(at),
                wiki_retry_utc=read_cooldown(WIKI_CACHE/'retry-after', at),
                wiki_claim_retry_utc=read_cooldown(claim_cooldown_path(), at), **offline)


def show_saved_frontier(data):
    point = data.get('saved_frontier')
    if point:
        print(f"PR QUEUE: saved merge frontier about #{point['number']} (observed {point['at']}).")


def show_cooldowns(data, skip_queue=None):
    cooldown = data['queue_cooldown']
    if cooldown and cooldown != skip_queue:
        print(f'PR QUEUE: scan {cooldown}.')
    frontier_cooldown = data.get('frontier_cooldown')
    if frontier_cooldown and frontier_cooldown not in (cooldown, skip_queue):
        print(f'PR QUEUE: frontier lookup {frontier_cooldown}.')
    if data.get('github_retry_utc'):
        print(f"GITHUB API: shared cooldown until {data['github_retry_utc']}.")
    if data.get('site_receipt_retry_utc'):
        print(f"SITE QUEUE: receipt reads deferred until {data['site_receipt_retry_utc']}.")
    if data.get('site_reconciliation_retry_utc'):
        print(f"SITE: reconciliation reads deferred until {data['site_reconciliation_retry_utc']}.")
    if data.get('wiki_retry_utc'):
        print(f"WIKI: lead lookups deferred until {data['wiki_retry_utc']}.")
    if data.get('wiki_claim_retry_utc'):
        print(f"WIKI: claim writes deferred until {data['wiki_claim_retry_utc']}.")
    if data['site_post_retry_utc']:
        print(f"SITE: POST deferred until {data['site_post_retry_utc']}.")


def bounded_collect(seconds, *, frontier_only=False):
    """Run at most one live queue scan per checkout and honor recent throttling."""
    SCAN_LOCK.parent.mkdir(exist_ok=True)
    with SCAN_LOCK.open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return None, 'skipped because a live scan is already running'
        cooldown = queue_cooldown(frontier_only=frontier_only)
        if cooldown:
            return None, cooldown
        result, error = run_collector(seconds, frontier_only=True) if frontier_only else run_collector(seconds)
        if result and result.get('platform', {}).get('frontier'):
            FRONTIER_FAILURE.unlink(missing_ok=True)
        if error is not None or (result is not None and incomplete_queue(result)):
            # A full scan begins with the same frontier query. If it failed there,
            # defer both scan modes without imposing a cooldown on exact reads.
            failed_frontier = frontier_only or (result and result.get('frontier_gateway_failure'))
            failure = FRONTIER_FAILURE if failed_frontier else SCAN_FAILURE
            record_scan_failure(failure)
        elif not frontier_only and result is not None:
            SCAN_FAILURE.unlink(missing_ok=True)
        return result, error


def run_collector(seconds, *, frontier_only=False):
    # timeout signals the process group, including any gh or git calls made by worker threads.
    result = subprocess.run(
        ['timeout', '--kill-after=1s', f'{seconds}s', sys.executable, __file__, '--collect-queue',
         *(['--frontier-only'] if frontier_only else [])],
        stdout=subprocess.PIPE, text=True,
    )
    if result.returncode == 124 or result.returncode == 137:
        return None, 'timed out'
    if result.returncode:
        return None, f'failed (exit {result.returncode})'
    try:
        data = json.loads(result.stdout)
    except json.JSONDecodeError:
        return None, 'returned unreadable data'
    if (not isinstance(data, dict) or not isinstance(data.get('open_reachable'), bool)
            or not isinstance(data.get('open'), list)
            or any(not isinstance(pr, dict) for pr in data['open'])):
        return None, 'returned unreadable data'
    return data, None


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--json', action='store_true')
    parser.add_argument('--todo', action='store_true', help='print only the platform line and the DO NOW list')
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--local-only', action='store_true', help='check the local plan without querying GitHub')
    modes.add_argument('--site-receipts', nargs='*', metavar='PATH',
                       help='only query site receipts for exact paths, defaulting to checked files in PLAN.md')
    modes.add_argument('--frontier-only', action='store_true', help='sample merger progress without reading PR details')
    parser.add_argument('--queue-timeout', type=int, default=55, metavar='SECONDS',
                        help='maximum live queue scan time (default: 55 seconds)')
    parser.add_argument('--collect-queue', action='store_true', help=argparse.SUPPRESS)
    options = parser.parse_args()
    if options.queue_timeout < 1:
        parser.error('--queue-timeout must be positive')
    if options.collect_queue:
        LIVE_COLLECTOR = True
        print(json.dumps(collect(frontier_only=options.frontier_only)))
        sys.exit(0)

    if options.site_receipts is not None:
        paths = options.site_receipts
        if not paths and PLAN.exists():
            paths = [f'{directory}/{name}.lean' for name in checked_rows(ledger.plan(PLAN))
                     for directory in ('proofs', 'reductions')
                     if (ROOT / directory / f'{name}.lean').is_file()]
        paths = list(dict.fromkeys(paths))
        if (len(paths) > 200 or len(quote(','.join(paths), safe='')) > 7400
                or any(not re.fullmatch(r"(?:proofs|reductions|statements)/[A-Za-z0-9_.'-]{1,200}\.lean",
                                        path) for path in paths)):
            parser.error('--site-receipts requires exact Lean paths within the site queue query limits')
        diagnostics = {}
        data = site_receipts(paths, diagnostics)
        if data is None:
            detail = ', '.join(f'{key}={value}' for key, value in diagnostics.items())
            print(json.dumps({'reachable': False, **diagnostics}) if options.json else
                  f'SITE QUEUE: receipt lookup unavailable ({detail})')
            sys.exit(2)
        retry = diagnostics.get('next_retry_utc')
        if options.json:
            print(json.dumps(dict(data, next_retry_utc=retry) if retry else data, indent=2))
        else:
            show_site_receipts(data)
            if retry:
                print(f'SITE QUEUE: next receipt lookup after {retry}')
        sys.exit(0)

    at = dt.datetime.now(dt.timezone.utc)
    actions, deferred = separate_deferred(plan_actions(at))
    plan = ledger.plan(PLAN) if PLAN.exists() else ''
    offline = offline_report(plan)
    if not options.json:
        show_offline_report(offline)
        for action in group_actions(actions + deferred):
            print(f'LOCAL CHECK: {action}')
        sys.stdout.flush()
    if options.local_only:
        local = local_snapshot(at, actions, deferred, offline)
        parents = ledger.parent_queue(PLAN.parent) if '<!-- filing-inventory -->' in plan else {}
        local['pending_parent_prs'] = list(parents)
        if options.json:
            print(json.dumps(local, indent=2))
        else:
            if not actions and not offline['offline_work']['ready']:
                print('LOCAL CHECK: no immediate actions')
            show_saved_frontier(local)
            if parents:
                print(f'PR QUEUE: oldest tracked parent with checked children is #{min(parents)}. '
                      'Check near the frontier with python3 scripts/check_pr_heads.py --parents')
                if len(parents) > 10:
                    pages = (len(parents) + 9) // 10
                    print(f'PR QUEUE: {len(parents)} parents across {pages} pages. '
                          'Use --parent-page 2 for the next ten.')
            show_cooldowns(local)
            show_background(local['watchers'])
        sys.exit(3 if actions else 0)

    result, queue_error = bounded_collect(options.queue_timeout, frontier_only=options.frontier_only)
    if result is None:
        local = local_snapshot(at, actions, deferred, offline)
        local.update(open_reachable=False, queue_timed_out=queue_error == 'timed out', queue_error=queue_error)
        if options.json:
            print(json.dumps(local, indent=2))
        else:
            print(f'PR QUEUE: scan {queue_error}.')
            show_saved_frontier(local)
            show_cooldowns(local, skip_queue=queue_error)
            show_background(local['watchers'])
        sys.exit(3 if actions else 2)

    result.update(**offline, queue_cooldown=queue_cooldown(),
                frontier_cooldown=queue_cooldown(frontier_only=True), github_retry_utc=github_retry_utc(),
                site_post_retry_utc=site_post_cooldown(at),
                site_receipt_retry_utc=site_receipt_cooldown(),
                site_reconciliation_retry_utc=site_reconciliation_cooldown(at),
                wiki_retry_utc=read_cooldown(WIKI_CACHE/'retry-after', at),
                wiki_claim_retry_utc=read_cooldown(claim_cooldown_path(), at))
    if options.frontier_only:
        result.update(do_now=actions, deferred_filings=deferred, watchers=watcher_statuses(at))
    if options.json:
        print(json.dumps(result, indent=2))
    else:
        if result.get('queue_gateway_failure'):
            print('PR QUEUE: stopped live scan after a GitHub timeout, gateway or server error.')
        show_cooldowns(result)
        if warning := result['platform'].get('frontier_warning'):
            print(f'PR QUEUE: {warning}.')
        if options.frontier_only:
            health = result['platform']
            if health.get('frontier'):
                print(f"PR QUEUE: merger frontier about #{health['frontier']} (observed {result['checked_utc']}).")
            else:
                print('PR QUEUE: merger frontier unavailable.')
                show_saved_frontier(local_snapshot(at, actions, deferred, offline))
            show_background(result['watchers'])
        else:
            show(result, options.todo)
    if result.get('do_now'):
        sys.exit(3)
    if incomplete_queue(result):
        sys.exit(2)
