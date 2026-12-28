"""Shared interpretation of receipt-only PLAN rows. No network or writes."""
import re


def rows(plan):
    """[(path, receipt, head cell, rivals cell)] for the receipt rows of 'Waiting on the platform'."""
    plan = '\n' + plan
    start = plan.find('\n## Waiting on the platform')
    if start < 0:
        return []
    end = plan.find('\n## ', start+1)
    found = []
    for line in plan[start:end if end > 0 else None].splitlines():
        cells = line.split('|')
        if len(cells) < 7:
            continue
        receipt = re.search(r'Site receipt #?(\d+)\]', cells[2])
        path = re.search(r'\(((?:proofs|reductions)/[\w.\'-]+\.lean)\)', cells[1])
        if receipt and path and 'pull/' not in cells[2]:
            found.append((path.group(1), receipt.group(1), cells[3].strip(), cells[5].strip()))
    return found


def competition(cell):
    """Only explicit clearance authorizes filing. Old prose needs a new check."""
    value = cell.strip().casefold()
    if value in {'clear', 'none', 'none recorded'}:
        return 'clear'
    if value in {'rival', 'covered', 'unknown', 'authorization', 'platform', 'site'}:
        return value
    return 'review'


def blocker(cell):
    state = competition(cell)
    if state == 'clear':
        return None
    if state == 'site':
        return 'the site already has the file for delivery'
    if state in ('authorization', 'platform'):
        return f'{state} is unresolved in filings.json'
    if state == 'rival':
        return 'an earlier rival filing is recorded'
    if state == 'covered':
        return 'covered by an enclosing proof'
    return 'recheck rivals and set competition in filings.json'


def recorded_paths(record):
    if not record.is_file():
        return set()
    return set(re.findall(r"`((?:proofs|reductions)/[\w.'-]+\.lean)`", record.read_text(encoding='utf-8')))
