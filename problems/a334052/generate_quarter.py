#!/usr/bin/env python3
"""Emit a proof of one transition range of the generated reduction."""

import argparse

NAMESPACE = "OMA.R_oeis_a334052_R1_H1_R1"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("quarter", type=int, choices=range(1, 5))
    quarter = parser.parse_args().quarter
    bounds = "hn" if quarter == 1 else "hl hn"
    print(f"""import OMAReductions.R_oeis_a334052_R1_H1_R1

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem OMA.solution : {NAMESPACE}.H{quarter} := by
  intro n {bounds}
  interval_cases n <;> decide +kernel""")


if __name__ == "__main__":
    main()
