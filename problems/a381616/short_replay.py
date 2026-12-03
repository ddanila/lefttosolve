"""Generate A381616 snapshots for the runner with a separate prime cursor."""

from generate_checkpoints import Tree, factor_table


def short_snapshot_at(depth, limit, target, prime_bound):
    """Return the history, queues, last factors and action count at target."""
    if not 1 <= target <= limit <= 1 << (depth + 1):
        raise ValueError('require a positive target within the replay horizon and tree capacity')
    width = 1 << depth
    divisors = factor_table(max(prime_bound, 2 * width))
    primes = iter(n for n in range(2, prime_bound + 1) if divisors[n] == n)
    prime = next(primes, None)
    lanes = ((2, lambda i: 2 * (i + 1)), (3, lambda i: 6 * i + 3),
             (0, lambda i: 3 * i + i % 2 + 1))
    queues = [Tree(), Tree(), Tree().write(width, 0, limit)]
    last = [0] * (2 * width + 1)
    last_tree = Tree()
    history = [1]
    actions = 0

    while len(history) < target:
        if prime is None:
            raise ValueError(f'prime pool exhausted at term {len(history)}')
        time = len(history)
        candidates = []
        for lane, (cutoff, value_at) in enumerate(lanes):
            index = queues[lane].first(width, time)
            value = value_at(index)
            if index < width and (not last[cutoff] or last[cutoff] + value <= time):
                candidates.append((value, lane, index))
        actions += 1
        value, lane, index = min(candidates, default=(limit, 0, width))
        if value < min(time, prime):
            factors = []
            remaining = value
            while remaining > 1:
                p = divisors[remaining]
                factors.append(p)
                if last[p] and time < last[p] + value:
                    queues[lane] = queues[lane].write(width, index, last[p] + value)
                    break
                remaining //= p
            if remaining != 1:
                continue
        else:
            value = prime
            prime = next(primes, None)
            factors = [value]
            if value % 2 == 0:
                lane, index = 0, value // 2 - 1
            elif value % 3 == 0:
                lane, index = 1, value // 6
            else:
                lane, index = 2, value // 3
        history.append(value)
        if value <= limit:
            queues[lane] = queues[lane].write(width, index, limit)
            for p in factors:
                last[p] = time + 1
                last_tree = last_tree.write(2 * width, p - 1, time + 1)

    return history, queues, last_tree, actions
