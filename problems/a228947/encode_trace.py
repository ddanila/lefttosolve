"""Encode a four-prime NDJSON trace for the Lean checker."""

import json
import sys

from search_no15 import prime_after


def encode(events):
    for event in events:
        primes = event["box"][0]
        ordered = event.get("ordered_primes", primes)
        for index, (old, new) in enumerate(zip(primes, ordered)):
            if new != old:
                yield 32 * new + 9 + index
        rule = event["rule"]
        if rule == "split":
            index = event["index"]
            successor = (
                prime_after(ordered[index])
                if index < 4
                else event["box"][2][index - 4] + 1
            )
            yield 32 * successor + 1 + index
        elif rule in {
            "sigma_lower",
            "sigma_upper",
            "divisor_source",
            "outside_prime",
            "multiple_of_15",
            "mod_eight",
        }:
            yield 0
        else:
            raise ValueError(f"unsupported trace rule: {rule}")


if __name__ == "__main__":
    print(",".join(map(str, encode(map(json.loads, sys.stdin)))))
