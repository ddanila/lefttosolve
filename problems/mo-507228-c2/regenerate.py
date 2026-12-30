"""Reproduce the Sun length 15 and 16 source registries in an empty directory.

This calls the release's Python functions. Use an isolated environment with
the release mounted read-only. See README for the pinned commit and command.
"""
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys
import tempfile


def load_generator(folder):
    sys.path.insert(0, str(folder))
    import discover
    import render
    assert Path(discover.__file__).resolve() == folder / 'discover.py'
    assert Path(render.__file__).resolve() == folder / 'render.py'


def make_row(args):
    import discover
    row, pairs, directory = args
    content, _ = discover.packet(row, pairs)
    with (directory / f'row{row[0]}.gz').open('xb') as f:
        f.write(gzip.compress(content.encode(), compresslevel=2, mtime=0))
    return row[0]


def generate(root, out, k):
    here = root / ('largereview/sieve15' if k == 15 else 'smallreview/k16')
    tsv = root / 'snapshot/research/sun-lcm/small' / ('replay14-15' if k == 15 else 'replay16') / f'k{k}.tsv'
    if k == 15:
        assert tsv.read_bytes() == (here / 'k15.tsv').read_bytes()
    sys.modules.pop('render', None)
    sys.modules.pop('discover', None)
    load_generator(here)
    import discover
    import render
    pairs = {int(key): v for key, v in json.loads((here / f'needed{k}.json').read_text()).items()}
    assert len(pairs) == (502 if k == 15 else 1220)
    expected = {}
    for line in (root / f'track/regen07/k{k}.sha256').read_text().splitlines():
        digest, name = line.split()
        assert name not in expected
        expected[name] = digest
    assert len(expected) == (126 if k == 15 else 77)
    with tempfile.TemporaryDirectory() as work:
        scratch = Path(work)
        rows = list(discover.rows(tsv, pairs))
        assert len(rows) == len(pairs) and set(pairs) == {r[0] for r in rows}
        jobs = ((r, pairs[r[0]], scratch) for r in rows)
        with ProcessPoolExecutor(4, initializer=load_generator, initargs=(here,)) as pool:
            for n, result in enumerate(pool.map(make_row, jobs), 1):
                assert result == rows[n-1][0]
                if n % 50 == 0 or n == len(rows):
                    print(f'k={k} rows {n}/{len(rows)}', flush=True)
        src = render.source_rows(tsv)
        assert [x[0] for x in src] == [x[0] for x in rows]
        size = 0
        for n, start in enumerate(range(0, len(src), render.CHUNK)):
            name = render.module(n) + '.lean'
            data = render.render(src, scratch, start).encode()
            assert sha256(data).hexdigest() == expected.pop(name), name
            with (out / name).open('xb') as f:
                size += f.write(data)
        assert not expected
        print(f'k={k} generated {n+1} modules, {size} bytes, all hashes verified', flush=True)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit('Run python3 -B regenerate.py SOURCE NEW_DIRECTORY in isolation')
    root = Path(sys.argv[1]).resolve(strict=True)
    from check import manifest
    manifest(root)
    out = Path(sys.argv[2]).resolve()
    out.mkdir()
    for k in (15, 16):
        generate(root, out, k)
