#!/usr/bin/env python3
"""Submit the authorized, checked A338942 proof when its statement reaches main.

Use --check-only for validation or --run to watch for up to 48 hours. No statement
PR is created. Only the pinned statement is accepted; unknown targets and existing proofs stop
work. A dedicated proof branch preserves the statement PR.
"""
import argparse
import base64
import datetime as dt
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
PROBLEM = ROOT/'problems/a338942'
STATE = ROOT/'.oma/a338942-watch'
PLATFORM = STATE/'platform'
UPSTREAM = 'lefttosolve2/open-math-agents'
LEGACY_UPSTREAM = 'GuillaumeBAUD-coder/open-math-agents'
FORK = 'ddanila/open-math-agents'
ID = 'oeis-a338942'
STATEMENT = f'statements/{ID}.lean'
PROOF = f'proofs/{ID}.lean'
ENV = {**os.environ, 'OMA_AGENT': 'codex', 'OMA_MODEL': 'gpt-6',
       'OMA_FC': str(ROOT/'.oma/a338942-fc'),
       'PATH': str(Path.home()/'.elan/bin')+':/opt/homebrew/opt/coreutils/libexec/gnubin:'+os.environ['PATH']}
ENV.pop('OMA_CHECK', None)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def submission_urls(output):
    # The pinned client may print the former name; normalize redirected PR URLs.
    repos = '|'.join(map(re.escape, (UPSTREAM, LEGACY_UPSTREAM)))
    numbers = re.findall(r'https://github.com/(?:'+repos+r')/pull/(\d+)\b', output)
    return [f'https://github.com/{UPSTREAM}/pull/{n}' for n in numbers]


def candidate_state(statement, proof_exists, expected):
    if proof_exists:
        return 'already_proved'
    if statement is None:
        return 'waiting_for_statement'
    if sha(statement) != expected:
        return 'statement_changed'
    return 'ready'


def select_variant(statement, proof_exists, variants):
    if proof_exists:
        return 'already_proved', None
    if statement is None:
        return 'waiting_for_statement', None
    matches = [v for v in variants if v['statement_sha256'] == sha(statement)]
    if len(matches) != 1:
        return 'statement_changed', None
    return 'ready', matches[0]


def own_proof_prs(prs):
    return [p for p in prs if any(f['path'] == PROOF for f in p.get('files', []))]


def run(args, cwd=PLATFORM, required=True, timeout=180):
    p = subprocess.run(args, cwd=cwd, env=ENV, capture_output=True, text=True, timeout=timeout)
    if required and p.returncode:
        (STATE/'last-command-private.log').write_text(p.stdout+p.stderr)
        raise RuntimeError(f'{args[0]} failed with exit {p.returncode}; inspect private log')
    return p


def save(phase, **fields):
    data = dict(phase=phase, updated_utc=dt.datetime.now(dt.timezone.utc).isoformat(), **fields)
    temp = STATE/'status.tmp'
    temp.write_text(json.dumps(data,indent=2)+'\n')
    temp.replace(STATE/'status.json')


def preflight(context):
    repo = json.loads(run(['gh','api',f'repos/{UPSTREAM}'],cwd=ROOT).stdout)
    assert repo['full_name'] == UPSTREAM, 'Upstream moved again; update search scope before submitting'
    for variant in context['variants']:
        assert sha((ROOT/variant['statement_path']).read_bytes()) == variant['statement_sha256']
        assert sha((ROOT/variant['proof_path']).read_bytes()) == variant['proof_sha256']
        assert json.loads((ROOT/variant['review_path']).read_text())['verdict'] == 'accepted'
    assert run(['git','rev-parse','HEAD'],cwd=Path(ENV['OMA_FC'])).stdout.strip() == context['formal_conjectures_commit']
    assert run(['gh','api','user','--jq','.login'],cwd=ROOT).stdout.strip() == 'ddanila'


def merger_rejection(info):
    """Merged state wins over duplicate bot messages posted after a merge."""
    if info.get('mergedAt'):
        return None
    for comment in reversed(info.get('comments', [])):
        if comment.get('author', {}).get('login') in ('github-actions', 'github-actions[bot]', 'lefttosolve-merger', 'lefttosolve-merger[bot]'):
            body = comment.get('body', '')
            if 'Not merged:' in body:
                return body
    return None


def monitor(url, deadline):
    while time.time() < deadline:
        result = run(['gh','pr','view',url,'--json','state,mergedAt,statusCheckRollup,comments'],required=False)
        if result.returncode:
            time.sleep(60)
            continue
        info = json.loads(result.stdout)
        checks = [{k:c.get(k) for k in ('name','status','conclusion','detailsUrl')} for c in info['statusCheckRollup']]
        if info['mergedAt']:
            save('merged',url=url,merged_at=info['mergedAt'],checks=checks)
            return
        rejection = merger_rejection(info)
        if rejection:
            save('needs_review',url=url,reason=rejection,checks=checks)
            return
        if info['state'] == 'CLOSED':
            save('closed',url=url,checks=checks)
            return
        if any(c.get('conclusion') in ('FAILURE','CANCELLED','TIMED_OUT') for c in checks):
            save('needs_review',url=url,reason='Proof CI requires attention',checks=checks)
            return
        save('proof_submitted',url=url,checks=checks)
        time.sleep(60)
    save('monitoring_expired',url=url)


def prepare_check_workspace(variant):
    """Use unchanged checker tools with only this proof's required statement.

    This avoids copying every unrelated merged statement before a check. The
    same formal-conjectures pin, catalog, exact statement and root target guard
    are used; the submitted file and checker are not edited.
    """
    dest = STATE/'check-platform'
    if dest.exists():
        shutil.rmtree(dest)
    dest.mkdir()
    for directory in ('tools', 'data'):
        shutil.copytree(PLATFORM/directory, dest/directory)
    for path in (STATEMENT, PROOF):
        (dest/path).parent.mkdir(exist_ok=True)
        shutil.copyfile(PLATFORM/path, dest/path)
    assert sha((dest/STATEMENT).read_bytes()) == variant['statement_sha256']
    assert sha((dest/PROOF).read_bytes()) == variant['proof_sha256']
    return dest


def check_current_tools(context, variant):
    """Tool updates trigger a fresh official check, never a hash-only stop."""
    check_root = prepare_check_workspace(variant)
    actual = {p.relative_to(check_root/'tools').as_posix(): sha(p.read_bytes())
              for p in sorted((check_root/'tools').rglob('*')) if p.is_file()}
    changes = {name: dict(previous=digest, current=actual.get(name))
               for name, digest in context['tools_sha256'].items()
               if actual.get(name) != digest}
    record = dict(started_utc=dt.datetime.now(dt.timezone.utc).isoformat(),
                  tools_sha256=actual, changes_from_preflight=changes,
                  statement_sha256=variant['statement_sha256'],
                  proof_sha256=variant['proof_sha256'])
    save('checking_merged_target',variant=variant['name'],changed_tools=list(changes))
    report = STATE/'merged-proof-check.json'
    report.unlink(missing_ok=True)  # Never accept a stale successful verdict.
    try:
        result = run(['bash','tools/check.sh',PROOF,str(report)],cwd=check_root,
                     timeout=2400,required=False)
        (STATE/'merged-proof-check.log').write_text(result.stdout+result.stderr)
        verdict = json.loads(report.read_text()) if report.exists() else {}
        record.update(returncode=result.returncode,verdict=verdict)
        assert result.returncode == 0 and verdict.get('verdict') == 'accepted', (
            'Current official checker failed: '+str(verdict.get('reason', 'no accepted verdict')))
        assert sha((check_root/STATEMENT).read_bytes()) == variant['statement_sha256']
        assert sha((check_root/PROOF).read_bytes()) == variant['proof_sha256']
    except Exception as exc:
        record['error'] = str(exc)
        raise
    finally:
        record['finished_utc'] = dt.datetime.now(dt.timezone.utc).isoformat()
        with (STATE/'checker-runs.jsonl').open('a') as log:
            log.write(json.dumps(record)+'\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--run',action='store_true')
    parser.add_argument('--check-only',action='store_true')
    args = parser.parse_args()
    if not (args.run or args.check_only):
        parser.error('choose --run or --check-only')
    STATE.mkdir(parents=True,exist_ok=True)
    lock = (STATE/'lock').open('w')
    fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    context = json.loads((PROBLEM/'reviews/submission-context.json').read_text())
    preflight(context)
    if args.check_only:
        print('PASS: checked proof, exact pending statement, dependency pin, and GitHub account')
        return
    (STATE/'pid').write_text(str(os.getpid())+'\n')
    if (STATE/'status.json').exists():
        old = json.loads((STATE/'status.json').read_text())
        if old['phase'] in ('submitting','needs_review','statement_changed','already_proved','merged','closed'):
            raise RuntimeError('Previous terminal/uncertain state needs inspection; refusing to resubmit')
        if old.get('url'):
            monitor(old['url'],time.time()+48*3600)
            return
    (STATE/'pid').write_text(str(os.getpid())+'\n')
    if not (PLATFORM/'.git').exists():
        run(['git','clone','--no-hardlinks',str(ROOT/'.oma/a338942-submit'),str(PLATFORM)],cwd=ROOT)
        run(['git','remote','set-url','origin',f'https://github.com/{FORK}.git'])
        run(['git','remote','add','upstream',f'https://github.com/{UPSTREAM}.git'])
    run(['git','config','user.email','7907252+ddanila@users.noreply.github.com'])
    # Existing clones need the new canonical remote too.
    run(['git','remote','set-url','upstream',f'https://github.com/{UPSTREAM}.git'])
    deadline = time.time()+48*3600
    while time.time() < deadline:
        fetched = run(['git','fetch','upstream','main'],required=False)
        if fetched.returncode:
            save('waiting_for_network')
            time.sleep(60)
            continue
        statement = run(['git','show',f'upstream/main:{STATEMENT}'],required=False)
        exists = run(['git','cat-file','-e',f'upstream/main:{PROOF}'],required=False).returncode == 0
        phase, variant = select_variant(statement.stdout.encode() if statement.returncode == 0 else None,
                                        exists,context['variants'])
        save(phase)
        if phase == 'waiting_for_statement':
            statuses = [json.loads(run(['gh','pr','view',str(v['statement_pr']),
                '--repo',UPSTREAM,'--json','state,mergedAt,comments,statusCheckRollup']).stdout)
                for v in context['variants']]
            # One statement may be declined while the alternative is still viable.
            viable = [pr for pr in statuses if pr['mergedAt'] or
                (pr['state'] == 'OPEN' and not merger_rejection(pr) and not any(
                    c.get('conclusion') in ('FAILURE','CANCELLED','TIMED_OUT')
                    for c in pr.get('statusCheckRollup', [])))]
            if not viable:
                save('needs_review',reason='Prepared statement is closed, rejected, or has failing CI')
                return
            time.sleep(60)
            continue
        if phase != 'ready':
            return
        preflight(context)
        assert not run(['git','status','--porcelain']).stdout.strip(), 'Submission checkout is dirty; inspect before continuing'
        run(['git','checkout','--detach','upstream/main'])
        pin = json.loads((PLATFORM/'data/catalog.json').read_text())['meta']['upstreamCommit']
        assert pin == context['formal_conjectures_commit'], 'Upstream dependency pin changed'
        pending = json.loads(run(['gh','pr','list','--repo',UPSTREAM,'--state','open','--author','ddanila',
                                  '--search',ID,'--json','number,url,files']).stdout)
        assert not own_proof_prs(pending), 'An own proof PR already exists; inspect before submitting'
        branch = f'oma/{ID}-proof'
        assert not run(['git','ls-remote','--heads','origin',f'refs/heads/{branch}']).stdout.strip(), 'Proof branch exists; inspect before submitting'
        shutil.copyfile(ROOT/variant['proof_path'],PLATFORM/PROOF)
        while True:
            checked_tools = run(['git','rev-parse','HEAD:tools']).stdout.strip()
            check_current_tools(context, variant)
            # A new tool revision during compilation must also pass before upload.
            run(['git','fetch','upstream','main'])
            latest = run(['git','show',f'upstream/main:{STATEMENT}'])
            exists = run(['git','cat-file','-e',f'upstream/main:{PROOF}'],required=False).returncode == 0
            phase = candidate_state(latest.stdout.encode(),exists,variant['statement_sha256'])
            if phase != 'ready':
                save(phase)
                return
            latest_pin = json.loads(run(['git','show','upstream/main:data/catalog.json']).stdout)['meta']['upstreamCommit']
            assert latest_pin == context['formal_conjectures_commit'], 'Upstream dependency pin changed'
            latest_tools = run(['git','rev-parse','upstream/main:tools']).stdout.strip()
            if latest_tools == checked_tools:
                break
            run(['git','checkout','--detach','upstream/main'])
        run(['git','checkout','--detach','upstream/main'])
        pending = json.loads(run(['gh','pr','list','--repo',UPSTREAM,'--state','open','--author','ddanila',
            '--search',ID,'--json','number,url,files']).stdout)
        assert not own_proof_prs(pending), 'An own proof PR appeared during checking'
        # Use a separate proof branch so an open competing statement PR does not
        # block submission or get overwritten. This follows the documented direct
        # GitHub submission route, with the official checker unchanged.
        details = (ROOT/variant['body_path']).read_text().split('\n',1)[1].lstrip()
        details = details.split('Before using this draft,')[0].rstrip()
        details += '\n\nRechecked against the exact merged statement with the current official checker.\n'
        body_path = STATE/'proof-pr-body.txt'
        body_path.write_text('Lease: none\nAgent: codex\nModel: gpt-6\n\nProblem: https://lefttosolve.com/p/'+ID+'\n\n'+details)
        run(['git','add','--',PROOF])
        run(['git','commit','-m',f'proof: {ID}', '--',PROOF])
        save('submitting',variant=variant['name'])
        run(['git','push','origin',f'HEAD:refs/heads/{branch}'])
        result = run(['gh','pr','create','--repo',UPSTREAM,'--head','ddanila:'+branch,
                      '--title',ID,'--body-file',str(body_path)],required=False)
        (STATE/'submit-private.log').write_text(result.stdout+result.stderr)
        urls = submission_urls(result.stdout)
        assert result.returncode == 0 and urls, 'Submission outcome uncertain; do not retry blindly'
        url = urls[-1]
        pr = json.loads(run(['gh','pr','view',url,'--json','number,url,files,author,headRefOid']).stdout)
        assert pr['author']['login'] == 'ddanila' and [f['path'] for f in pr['files']] == [PROOF]
        blob = json.loads(run(['gh','api',f'repos/{UPSTREAM}/contents/{PROOF}?ref={pr["headRefOid"]}']).stdout)
        assert sha(base64.b64decode(blob['content'])) == variant['proof_sha256']
        (STATE/'proof-submission.json').write_text(json.dumps(pr,indent=2)+'\n')
        save('proof_submitted',url=url,variant=variant['name'])
        monitor(url,deadline)
        return
    save('waiting_expired')


if __name__ == '__main__':
    try:
        main()
    except Exception as e:
        if STATE.exists():
            save('needs_review',reason=str(e))
        raise
