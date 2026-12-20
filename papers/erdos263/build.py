#!/usr/bin/env python3
"""Compile the manuscript and package its source; never publishes or logs in."""
import argparse
import json
import hashlib
import os
from pathlib import Path
import re
import subprocess
import zipfile

ROOT = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--engine', choices=['tectonic', 'pdflatex'], default='tectonic')
args = parser.parse_args()
env = dict(os.environ, SOURCE_DATE_EPOCH='1797724800')  # 2026-12-20 00:00 UTC
if args.engine == 'tectonic':
    subprocess.run(['tectonic', '--keep-logs', 'paper.tex'], cwd=ROOT, env=env, check=True)
else:
    for _ in range(2):
        subprocess.run(['pdflatex', '-interaction=nonstopmode', '-halt-on-error',
                        'paper.tex'], cwd=ROOT, env=env, check=True)
log = (ROOT / 'paper.log').read_text(errors='replace')
problems = re.findall(r'^.*(?:Overfull|undefined references|undefined citations|LaTeX Warning:.*undefined).*$', log, re.M)
if problems:
    raise SystemExit('Fix the TeX diagnostics before packaging:\n' + '\n'.join(problems))
files = ['paper.tex', 'build.py', 'README.md', 'process.md', 'submission.json', 'aixiv.json', 'verification.json']
payload = {name: (ROOT / name).read_bytes() for name in files}
formal = ROOT / 'formal'
if not formal.is_dir():
    formal = ROOT.parents[1] / 'problems' / 'erdos263'
for name, digest in json.loads(payload['verification.json'])['sha256'].items():
    data = (formal / name).read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit(f'{name} has changed since verification. Replay before packaging.')
    payload['formal/' + name] = data
# Fixed ZIP timestamps avoid source archives changing just because of file mtimes.
with zipfile.ZipFile(ROOT / 'source.zip', 'w', compression=zipfile.ZIP_DEFLATED) as archive:
    for name, data in payload.items():
        entry = zipfile.ZipInfo(name, date_time=(2026, 12, 20, 0, 0, 0))
        entry.compress_type = zipfile.ZIP_DEFLATED
        entry.external_attr = 0o644 << 16
        archive.writestr(entry, data)
artifacts = files + ['paper.pdf', 'source.zip']
(ROOT / 'SHA256SUMS').write_text(''.join(
    f'{hashlib.sha256((ROOT / name).read_bytes()).hexdigest()}  {name}\n'
    for name in artifacts))
print('Built paper.pdf, source.zip, and SHA256SUMS.')
