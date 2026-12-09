"""Generate an untrusted Lean rejection certificate for an anchored sieve case."""

import argparse


class Sieve:
    def __init__(self, prime):
        self.prime = prime
        self.modulus = 8 * prime
        self.times = range(4 * prime + 1)
        self.bytes = (len(self.times) + 7) // 8
        self.choices = [
            speed for speed in range(self.modulus) if 1 <= speed % prime <= prime // 2
        ]
        self.bad = [
            sum(1 << t for t in self.times if not self.good(speed, t))
            for speed in range(self.modulus)
        ]
        self.order = sorted(
            self.times, key=lambda t: sum(self.bad[speed] >> t & 1 for speed in self.choices)
        )

    def good(self, speed, time):
        residue = speed * time % self.modulus
        return self.prime <= residue <= 7 * self.prime

    def anchor_mask(self, even, odd):
        return sum(1 << t for t in self.times if self.good(even, t) and self.good(odd, t))

    def certificate(self, left, fuel, budget):
        outstanding = left.bit_count()
        if outstanding == 0:
            raise ValueError("The search found a cover")
        if fuel == 0:
            return f".prune {outstanding} 0", 1
        gains = {s: (left & self.bad[s]).bit_count() for s in self.choices}
        odds = sorted((gains[s] for s in self.choices if s % 2), reverse=True)[:6]
        evens = sorted((gains[s] for s in self.choices if s % 2 == 0), reverse=True)[:6]

        def prices(count, even_budget):
            top = sorted(odds + evens[:even_budget], reverse=True)
            a = top[count] if count < len(top) else 0
            b = max(0, evens[even_budget] - a) if even_budget < len(evens) else 0
            excess = sum(max(0, gain - a - b * (s % 2 == 0)) for s, gain in gains.items())
            return a, b, a * count + b * even_budget + excess

        a, b, upper = prices(fuel, budget)
        if upper < outstanding:
            return f".prune {a} {b}", 1

        free = prices(fuel - 1, budget)
        paid = prices(fuel - 1, max(0, budget - 1))
        candidates = [
            s for s in self.choices
            if (cost := int(s % 2 == 0)) <= budget
            and gains[s] + (paid if cost else free)[2] >= outstanding
        ]
        pivot = min(
            (t for t in self.order if left >> t & 1),
            key=lambda t: sum(self.bad[s] >> t & 1 for s in candidates),
        )
        children = []
        nodes = 1
        for speed in candidates:
            if self.bad[speed] >> pivot & 1:
                child, size = self.certificate(
                    left & ~self.bad[speed], fuel - 1, budget - int(speed % 2 == 0)
                )
                children.append(f"({speed}, {child})")
                nodes += size
        free_a, free_b, _ = free
        paid_a, paid_b, _ = paid
        return (
            f".split {pivot} ({free_a}, {free_b}) ({paid_a}, {paid_b}) [{', '.join(children)}]",
            nodes,
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prime", type=int)
    parser.add_argument("even", type=int)
    parser.add_argument("odd", type=int)
    parser.add_argument("--first-speed", type=int, help="check only the child for this speed")
    args = parser.parse_args()
    sieve = Sieve(args.prime)
    left = sieve.anchor_mask(args.even, args.odd)
    fuel, budget = 5, 4
    if args.first_speed is not None:
        speed = args.first_speed
        if speed not in sieve.choices:
            parser.error("--first-speed must be in the sieve speed pool")
        left &= ~sieve.bad[speed]
        fuel -= 1
        budget -= int(speed % 2 == 0)
    tree, nodes = sieve.certificate(left, fuel, budget)
    print("import MaskSieve\nopen LonelyRunnerSieve")
    print("set_option maxRecDepth 10000\nset_option maxHeartbeats 0")
    print(f"-- {nodes} certificate nodes")
    print(f"private def table : Array ℕ := #{sieve.bad}")
    print(f"private theorem table_correct : maskTable {args.prime} = table := by decide +kernel")
    target_mask = f"anchorMask {args.prime} {args.even} {args.odd}"
    if args.first_speed is not None:
        target_mask = f"maskDiff ({target_mask}) (tableMask {args.prime} {args.first_speed})"
    print(f"private theorem mask_correct : {target_mask} = {left} := by decide +kernel")
    print(f"private def cert : MaskRejection := {tree}")
    print(f"theorem certificate_no_cover : ¬MaskCoverPossible {sieve.bytes}")
    print(f"    (tableMask {args.prime}) evenCost (speedList {args.prime}) "
          f"{fuel} {budget} ({target_mask}) := by")
    print("  rw [mask_correct]")
    print(f"  change ¬MaskCoverPossible {sieve.bytes} "
          f"(fun s => (maskTable {args.prime})[s]?.getD 0) evenCost "
          f"(speedList {args.prime}) {fuel} {budget} {left}")
    print("  rw [table_correct]")
    print("  apply verifyMaskRejection_sound _ _ _ _ (List.Nodup.filter _ List.nodup_range) _ _ _ cert")
    print("  decide +kernel")


if __name__ == "__main__":
    main()
