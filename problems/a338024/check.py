"""Verify an exponential lower bound for adjacent transfer on four cyclic pegs."""

from pathlib import Path


def emit(history, letter):
    """Return the updated suffix and the (possibly empty) list of weight keys."""
    if letter != "E":
        x = int(letter)
        p = 0 if history == "S" else (int(history[-1]) % 4 + int(history[-1]) // 4) % 4
        if history != "S" and int(history[-1]) % 4 == x:
            return history, []
        letter = str(x + 4 * int(p == (x + 1) % 4))
    word = history + letter
    if "S" in word or "E" in word:
        key = word
    else:
        key = "".join(
            str((int(x) - int(word[0])) % 4 + 4 * (int(x) // 4)) for x in word
        )
    return word[-4:], [key]


START = ("S", "S", 0)


def transitions(weights):
    """Enumerate all reachable edges. None denotes the common terminal."""
    pending = [START]
    seen = {START}
    while pending:
        source = pending.pop()
        before, after, peg = source
        for letter in "0123E":
            if letter != "E" and before != "S" and int(before[-1]) % 4 == int(letter):
                continue
            new_before, cost_in = emit(before, letter)
            if cost_in[0] not in weights:
                continue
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


def extend(seq):
    seq.append(seq[-1] + seq[-2] + seq[-3] - 2 * seq[-5])


def small_distance(n):
    """Breadth-first search with disks indexed from smallest to largest."""
    start = (0,) * n
    queue = [start]
    distances = {start: 0}
    for state in queue:
        for i, p in enumerate(state):
            q = (p + 1) % 4
            if p in state[:i] or q in state[:i]:
                continue
            dest = state[:i] + (q,) + state[i + 1 :]
            if dest not in distances:
                distances[dest] = distances[state] + 1
                queue.append(dest)
    return distances[(1,) * n]


def check():
    weights = {}
    for line in Path(__file__).with_name("weights.txt").read_text().splitlines():
        key, *values = line.split()
        if key in weights or len(values) != 11:
            raise ValueError(key)
        seq = [0] + list(map(int, values))
        extend(seq)
        weights[key] = seq
    scale = 1593
    if weights["SE"][1:12] != [
        27 * x
        for x in (59, 354, 885, 1652, 3127, 5498, 9993, 17092, 29347, 50694, 86125)
    ]:
        raise ValueError("Wrong boundary values")

    graph = list(transitions(weights))
    live = {None}
    while more := {u for u, v, *_ in graph if v in live} - live:
        live.update(more)
    graph = [edge for edge in graph if edge[1] in live]
    if START not in live or any(
        x not in weights for _, _, _, outs, _ in graph for x in outs
    ):
        raise ValueError("Projection failed to preserve the allowed keys")

    for n in range(1, 13):

        def cost(keys, j, difference=n >= 9):
            return sum(
                weights[x][j] - (weights[x][j - 2] if difference else 0) for x in keys
            )

        edges = []
        for u, v, ins, outs, d in graph:
            budget = (scale * d if n <= 8 else 0) + cost(outs, n - 1)
            edges.append((u, v, budget - cost(ins, n)))
        verify(edges)
    print(f"Verified twelve inequalities on {len(graph)} transitions.")
    seq = weights["SE"].copy()
    predicted = [0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519]
    while len(predicted) <= 18:
        extend(predicted)
    while len(seq) <= 18:
        extend(seq)
    # From n=12, two-step differences obey the positive cubic recurrence.
    gap = [1000 * b - 963 * scale * a for b, a in zip(seq, predicted, strict=True)]
    if min(gap[16:18]) < 0 or any(gap[j] < gap[j - 2] for j in (16, 17, 18)):
        raise ValueError("Ratio check failed")
    for n in range(1, len(seq)):
        lower = n + 4 * ((seq[n] - scale * n + 4 * scale - 1) // (4 * scale))
        if n <= 7:
            exact = small_distance(n)
            if exact != predicted[n] or lower > exact:
                raise ValueError(f"Distance mismatch at {n=}")
            lower = exact
        print(f"{n} disks: at least {lower} moves")


if __name__ == "__main__":
    check()
