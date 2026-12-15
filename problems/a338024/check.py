"""Verify an exponential lower bound for adjacent transfer on four cyclic pegs."""

from pathlib import Path


def emit(history, letter):
    """Return the updated suffix and the (possibly empty) list of weight keys."""
    if history.endswith(letter):
        return history, []
    word = history + letter
    if "S" in word or "E" in word:
        key = word
    else:
        key = "".join(str((int(x) - int(word[0])) % 4) for x in word)
    return word[-4:], [key]


START = ("S", "S", 0)


def transitions():
    """Enumerate all reachable edges. None denotes the common terminal."""
    pending = [START]
    seen = {START}
    while pending:
        source = pending.pop()
        before, after, peg = source
        for letter in "0123E":
            if before.endswith(letter):
                continue
            new_before, cost_in = emit(before, letter)
            targets = [1] if letter == "E" else [int(letter), (int(letter) + 1) % 4]
            for target in targets:
                steps = (target - peg) % 4
                new_after = after
                cost_out = []
                gates = [str((peg + j + 2) % 4) for j in range(steps)]
                for gate in gates + [letter]:
                    new_after, keys = emit(new_after, gate)
                    cost_out.extend(keys)
                dest = None if letter == "E" else (new_before, new_after, target)
                if dest is not None and dest not in seen:
                    pending.append(dest)
                    seen.add(dest)
                yield source, dest, cost_in, cost_out, steps


def verify(edges):
    """Find integer potentials by relaxation from a zero-cost super-source."""
    potential = {u: 0 for u, _, _ in edges}
    potential[None] = 0
    # Close every accepted walk into a cycle, so negative paths are detected too.
    edges.append((None, START, 0))
    for _ in range(len(potential)):
        changed = False
        for u, v, cost in edges:
            if potential[u] + cost < potential[v]:
                potential[v] = potential[u] + cost
                changed = True
        if not changed:
            return
    raise ValueError("Negative cycle in the certificate")


def check():
    weights = {}
    for line in Path(__file__).with_name("weights.txt").read_text().splitlines():
        key, *values = line.split()
        if key in weights or len(values) != 6:
            raise ValueError(key)
        seq = list(map(int, values))
        seq.append(seq[-1] + 2 * seq[-3])
        weights[key] = seq
    scale = 1584
    if weights["SE"][:6] != [396 * x for x in (4, 20, 36, 31, 84, 148)]:
        raise ValueError("Wrong boundary values")
    graph = list(transitions())
    for i in range(7):
        edges = []
        for u, v, ins, outs, d in graph:
            budget = scale * d if i == 0 else sum(weights[x][i - 1] for x in outs)
            edges.append((u, v, budget - sum(weights[x][i] for x in ins)))
        verify(edges)
    print(f"Verified seven inequalities on {len(graph)} transitions.")
    seq = weights["SE"].copy()
    while len(seq) < 15:
        seq.append(seq[-1] + 2 * seq[-3])
    for n in range(1, len(seq) + 1):
        # Each disk makes 1 modulo 4 moves.
        lower = n + 4 * ((sum(seq[:n]) - scale * n + 4 * scale - 1) // (4 * scale))
        print(f"{n} disks: at least {lower} moves")


if __name__ == "__main__":
    check()
