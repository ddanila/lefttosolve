"""Check the leading-digit rule on the published b-file."""
import sys
from pathlib import Path


def verify(path):
    suffix = ""
    seen = set()
    expected_index = 1
    for line in Path(path).read_text().splitlines():
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        index, value = line.split()
        if int(index) != expected_index or value in seen or value[0] == "0":
            raise ValueError(f"invalid term at index {index}")
        if expected_index == 1:
            if value != "10":
                raise ValueError("the first term must be 10")
        else:
            distance = int(value[0]) + 1
            if len(suffix) < distance or suffix[-distance] != value[0]:
                raise ValueError(f"leading-digit rule failed at index {index}")
        seen.add(value)
        suffix = (suffix + value)[-10:]
        expected_index += 1
    return expected_index - 1


if __name__ == "__main__":
    print(verify(sys.argv[1]))
