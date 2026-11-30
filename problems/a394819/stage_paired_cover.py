"""Split generated Lean coverage checks into independently checkable local modules."""

import argparse
from pathlib import Path
import re


def stage_cover(source, output):
    namespace_match = re.search(r"^namespace (FaroCover\w+)$", source, re.MULTILINE)
    if namespace_match is None:
        raise ValueError("expected source from generate_paired_cover.py")
    namespace = namespace_match[1]
    tail = f"end {namespace}\n"
    assembled = source.index("private theorem covered")
    starts = {}
    for match in re.finditer(r"^private (?:def slots|theorem split)_(\d+)_(\d+)\b", source, re.MULTILINE):
        pair = int(match[1]), int(match[2])
        starts.setdefault(pair, match.start())
    if not starts:
        raise ValueError("generate the source with --split-checks or --witness-slots")
    bound = max(blocks for blocks, _ in starts)
    expected = [(blocks, i) for blocks in range(2, bound + 1) for i in range(1, blocks)]
    if list(starts) != expected:
        raise ValueError("unexpected or incomplete split declarations")

    output.mkdir(parents=True, exist_ok=True)
    data = f"{namespace}Data"

    def write_module(name, contents):
        (output / f"{name}.lean").write_text(contents)

    setup = (
        f"open A394819\nnamespace {namespace}\n"
        "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
    )
    header = source[:starts[expected[0]]]
    header = re.sub(r"^private def (buckets\w*|chunks)\b", r"def \1", header, flags=re.MULTILINE)
    write_module(data, header + tail)

    groups = {}
    for k, pair in enumerate(expected):
        blocks, i = pair
        end = starts[expected[k + 1]] if k + 1 < len(expected) else assembled
        if blocks == bound:
            name = f"{namespace}Split{i}"
        elif blocks == bound - 1:
            name = f"{namespace}Penultimate"
        else:
            name = f"{namespace}Prefix"
        body = source[starts[pair]:end]
        groups.setdefault(name, []).append(body.replace("private theorem split_", "theorem split_"))

    for name, bodies in groups.items():
        write_module(name, f"import {data}\n" + setup + "".join(bodies) + tail)

    imports = "".join(f"import {name}\n" for name in groups)
    final = source[assembled:].replace("private theorem certified", "theorem certified")
    write_module(f"{namespace}Assembly", imports + setup + final)
    return [data, *groups, f"{namespace}Assembly"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    for module in stage_cover(args.source.read_text(), args.output):
        print(module)
