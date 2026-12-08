"""Generate certificate declarations for BHP.SmallishVerifier."""

import argparse
from pathlib import Path

from check_certificates import targets, verify


def pack(cycle):
    if any(not 0 <= vertex < 32 for vertex in cycle):
        raise ValueError("the packed Lean verifier uses five bits per vertex")
    return sum(vertex << (5 * index) for index, vertex in enumerate(cycle))


def read_certificates(path):
    certificates = {}
    for line in path.read_text().splitlines():
        header, *parts = line.split(";")
        *fields, score = map(int, header.split())
        profile = tuple(fields)
        if score != 0 or profile in certificates:
            raise ValueError(f"{profile}: invalid or duplicate certificate")
        cycles = [list(map(int, part.split())) for part in parts]
        verify(profile, cycles)
        # Key.lengths puts the Hamilton cycle last. The search emits it first.
        certificates[profile] = [pack(cycle) for cycle in cycles[1:] + cycles[:1]]
    return certificates


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", type=Path)
    parser.add_argument("order", type=int)
    args = parser.parse_args()
    certificates = read_certificates(args.certificates)
    profiles = [profile for profile in targets() if profile[0] == args.order]
    if not profiles:
        parser.error("order is outside the H2 statement")
    missing = [profile for profile in profiles if profile not in certificates]
    if missing:
        parser.error(f"{len(missing)} profiles are missing for order {args.order}")

    order = args.order
    namespace = f"BHP.SmallishVerifier.Order{order}"
    print(f"namespace {namespace}\n")
    for index, profile in enumerate(profiles):
        key = "⟨" + ", ".join(map(str, profile[1:])) + "⟩"
        words = ", ".join(map(str, certificates[profile]))
        print("set_option maxRecDepth 8192 in")
        print("set_option maxHeartbeats 0 in")
        print(f"private def item{index} : {{v : Key // Realizes {order} "
              f"(shape {order} v.t v.f v.p v.k)}} :=")
        print(f"  ⟨{key}, verify_sound {order} {key} [{words}] (by decide +kernel)⟩\n")

    print(f"private def checked : List {{v : Key // Realizes {order} "
          f"(shape {order} v.t v.f v.p v.k)}} :=")
    print("  [" + ", ".join(f"item{i}" for i in range(len(profiles))) + "]\n")
    print("set_option maxRecDepth 8192 in")
    print("set_option maxHeartbeats 0 in")
    print(f"private theorem exhaustive : keys {order} = checked.map Subtype.val := by decide +kernel\n")
    print(f"theorem realize {{v : Key}} (h : v ∈ keys {order}) : "
          f"Realizes {order} (shape {order} v.t v.f v.p v.k) := by")
    print("  rw [exhaustive, List.mem_map] at h")
    print("  obtain ⟨w, _, rfl⟩ := h")
    print("  exact w.property\n")
    print(f"end {namespace}")


if __name__ == "__main__":
    main()
