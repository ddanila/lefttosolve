"""Render the ascending A284516 reset policy as compressed Lean source."""

import argparse
from pathlib import Path

from pack_closure_indexes import pack_words


def varints(data):
    value = shift = 0
    for byte in data:
        value |= (byte & 127) << shift
        if byte < 128:
            yield value
            value = shift = 0
        else:
            shift += 7
    if shift:
        raise ValueError("truncated policy varint")


def emit(data):
    payload = pack_words(tuple(varints(data)))
    print(f'''import CertificateReset
import PackedClosureIndexes

namespace A284516ResetPolicy

def policy : Option CertificateReset.PolicyDiagram := do
  let tokens ← PackedClosureIndexes.decodePackedWords "{payload}"
  CertificateReset.decodePolicy tokens (smallestFirst := true)

end A284516ResetPolicy''')


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, help="output of --export-reset-policy-ascending")
    emit(parser.parse_args().certificate.read_bytes())
