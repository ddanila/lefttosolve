"""Replay all 60,526 rows with four workers, preserving the paper's order.

Use this script only in a scratch copy of snapshot/research/sun-lcm/small/replay21.
Requires a build of moments.cpp in that directory called moments.
"""
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from pathlib import Path
import subprocess

import verify


def batch(task):
    k, period, p, m, rows = task
    out = []
    verify.worker = subprocess.Popen(
        ['./moments'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    try:
        for row in rows:
            assert row[0] > 0 and row[-1] > 0 and p % row[0] == 0 and m % row[-1] == 0
            stride = row[0]*row[-1]
            assert period % stride == 0
            out.append((stride, list(verify.cover_row(k, row[0], stride, row[1:]))))
    finally:
        verify.worker.stdin.close()
        if verify.worker.wait() != 0:
            raise RuntimeError('moment helper failed')
    return out


def checked_rows(k, p, m, period, rows):
    assert (k, len(rows), p*m, period) == (21, 60526, 730048140803520000, 730048140803520000)
    jobs = ((k, period, p, m, rows[i:i+100]) for i in range(0, len(rows), 100))
    periods = {}
    count = 0
    with ProcessPoolExecutor(max_workers=4) as pool:
        for results in pool.map(batch, jobs):
            for stride, intervals in results:
                periods.setdefault(stride, []).extend(intervals)
                count += 1
            if count % 2000 == 0 or count == len(rows):
                print('Rows', count, flush=True)
    assert count == len(rows)
    return periods


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    text = Path('verify.py').read_bytes()
    assert sha256(text).hexdigest() == '2c27f7874659ef4d243d4fac46b1d24682f6f00aff1906efa5cf55333d123597'
    assert sha256(Path('moments.cpp').read_bytes()).hexdigest() == 'ed8e4896d736dde48b2bc06ebd5e90aff32f81558f018ae72412d7493cb83f7c'
    code = text.decode()
    # Keep the original prefix, sorting, period lifts and gap tests verbatim.
    start = code.index('    periods={}\n', code.index('def verify(path):'))
    end = code.index('    import bisect\n', start)
    body = code[:start] + '    periods=checked_rows(k,P,M,period,rows)\n' + code[end:]
    scope = {'__name__': 'replay21', 'checked_rows': checked_rows}
    exec(compile(body, 'replay21', 'exec'), scope)
    scope['verify'](Path('k21.tsv'))
