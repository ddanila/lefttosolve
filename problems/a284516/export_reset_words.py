"""Render a binary A284516 reset-word certificate as Lean source."""

import argparse
from base64 import b64encode
from pathlib import Path


def emit(data):
    if not data or data[0] not in (0, 1):
        raise ValueError("invalid reset-word header")

    flag = "true" if data[0] else "false"
    payload = b64encode(data[1:]).decode("ascii")
    print(f'''import PackedClosureIndexes
import ResetBoxes

namespace A284516ResetWords

def payload : String := "{payload}"

def words : Option (List (List (Fin 10))) := do
  let tokens ← PackedClosureIndexes.decodeVarints payload
  ResetBoxes.decodeSuffixTree {flag} tokens

end A284516ResetWords''')


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    emit(args.certificate.read_bytes())
