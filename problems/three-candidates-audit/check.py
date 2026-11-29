"""Finite audit checks, standard-library Python. Not a proof of the conjectures."""
from collections import Counter, defaultdict
from math import isqrt
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent


def bfile(seq):
    return dict(tuple(map(int, line.split())) for line in
                (ROOT/'sources'/f'{seq}-bfile.txt').read_text().splitlines()
                if line.strip() and not line.startswith('#'))


def next_digit_term(a, used):
    # First find an unused witness by appending digits to a.
    scale = 10
    while True:
        lo = a*scale
        z = lo + (-lo) % 3
        while z < lo+scale and z//3 in used:
            z += 3
        if z < lo+scale:
            best = z//3
            break
        scale *= 10
    # Every occurrence in 3*k has the form prefix*10^(d+s)+a*10^s+suffix.
    # Enumerate all such intervals below our witness, in exact integers.
    digits = 10**len(str(a))
    suffix_scale = 1
    while a*suffix_scale <= 3*best:
        prefix = 0
        while True:
            lo = (prefix*digits+a)*suffix_scale
            if lo > 3*best:
                break
            hi = min(lo+suffix_scale-1, 3*best)
            z = lo + (-lo) % 3
            while z <= hi and z//3 in used:
                z += 3
            if z <= hi:
                best = min(best, z//3)
            prefix += 1
        suffix_scale *= 10
    assert best not in used and str(a) in str(3*best)
    return best


def digit_check():
    terms, used = [1], {1}
    for _ in range(999):
        nxt = next_digit_term(terms[-1], used)
        # Independent brute-force comparison for the small initial steps.
        if len(terms) < 40:
            brute = next(k for k in range(1, nxt+1)
                         if k not in used and str(terms[-1]) in str(3*k))
            assert brute == nxt
        terms.append(nxt)
        used.add(nxt)
    data = bfile('a338942')
    assert all(terms[n-1] == value for n, value in data.items())
    assert all(terms[n-1] == 100*terms[n-17] for n in range(222, 1001))
    return dict(terms_checked=1000, bfile_terms=len(data),
                recurrence_range=[222, 1000],
                last_failure=max(n for n in range(17,1001)
                                 if terms[n-1] != 100*terms[n-17]),
                cycle_seed_206_to_221=terms[205:221])


def knight_strip_layers(moves, linear_form, max_depth, max_stage):
    """Yield births in a moving strip along one supporting line."""
    speed = max(linear_form(dx, dy) for dx, dy in moves)
    on = {(0, 0)}
    for stage in range(2, max_stage + 1):
        boundary = speed * (stage - 1)
        cutoff = boundary - max_depth
        neighbors = Counter()
        for x, y in on:
            for dx, dy in moves:
                position = (x + dx, y + dy)
                if linear_form(*position) >= cutoff:
                    neighbors[position] += 1
        births = {p for p, count in neighbors.items() if count == 1 and p not in on}
        on = {p for p in on if linear_form(*p) >= cutoff} | births
        yield births


def knight_interior_is_sealed(radius, moves, on, frontier, neighbors):
    """Test whether any future birth chain can cross into depth greater than 20."""
    def depth(position):
        x, y = map(abs, position)
        return min(2 * radius - max(x, y), 3 * radius - x - y)

    def passable(position):
        return depth(position) >= 0 and position not in on and neighbors.get(position, 0) < 2

    # Any step arriving from outside the octagon enters at depth at most six.
    fringe = set()
    edge = 2 * radius
    for x in range(edge + 1):
        top = min(edge, 3 * radius - x)
        bottom = 0 if x >= edge - 6 else max(0, min(edge - 6, 3 * radius - x - 6))
        for y in range(bottom, top + 1):
            fringe.update((sign_x * x, sign_y * y)
                          for sign_x in (-1, 1) for sign_y in (-1, 1))
    fringe.update((x + dx, y + dy) for x, y in frontier for dx, dy in moves)
    reached = {position for position in fringe if passable(position)}
    pending = list(reached)
    while pending:
        x, y = pending.pop()
        if depth((x, y)) > 20:
            return False
        for dx, dy in moves:
            neighbor = (x + dx, y + dy)
            if neighbor not in reached and passable(neighbor):
                reached.add(neighbor)
                pending.append(neighbor)
    return True


def knight_check():
    moves = [(x,y) for x in (-2,-1,1,2) for y in (-2,-1,1,2)
             if abs(x)+abs(y) == 3]
    on, frontier, neighbors = {(0,0)}, {(0,0)}, defaultdict(int)
    sampled = {}
    strip_limit = 128
    vertical = knight_strip_layers(moves, lambda x, y: x, 20, strip_limit)
    diagonal = knight_strip_layers(moves, lambda x, y: x + y, 20, strip_limit)
    for stage in range(2, 1025):
        affected = set()
        for x,y in frontier:
            for dx,dy in moves:
                p = (x+dx,y+dy)
                neighbors[p] += 1
                affected.add(p)
        frontier = {p for p in affected if p not in on and neighbors[p] == 1}
        on.update(frontier)
        if stage <= strip_limit:
            radius = stage - 1
            assert next(vertical) == {p for p in frontier if p[0] >= 2 * radius - 20}
            assert next(diagonal) == {p for p in frontier if sum(p) >= 3 * radius - 20}
        next_stage = stage + 1
        if next_stage >= 32 and next_stage & (next_stage - 1) == 0:
            radius = stage - 1
            for x, y in frontier:
                abs_x, abs_y = abs(x), abs(y)
                vertical_depth = 2 * radius - max(abs_x, abs_y)
                diagonal_depth = 3 * radius - abs_x - abs_y
                assert vertical_depth <= 16 or diagonal_depth == 0
        if stage & (stage-1) == 0:
            assert len(frontier) % 8 == 0
            sampled[stage.bit_length()-1] = len(frontier)//8
            sector = [(x, y) for x, y in frontier if x >= y >= 0]
            assert all(x > y > 0 for x, y in sector)
            assert 8 * len(sector) == len(frontier)
            radius = stage - 1
            vertical_edge = {(2 * radius, y) for y in range(1, radius + 1, 2)}
            diagonal_edge = {(x, 3 * radius - x)
                             for x in range((3 * radius + 1) // 2, 2 * radius + 1)}
            assert {p for p in sector
                    if p[0] == 2 * radius or sum(p) == 3 * radius} == (
                        vertical_edge | diagonal_edge)
            if stage >= 32:
                assert knight_interior_is_sealed(radius, moves, on, frontier, neighbors)
                depths = Counter(min(2 * radius - x, 3 * radius - x - y)
                                 for x, y in sector)
                assert depths == {
                    0: stage - 1,
                    2: stage // 2 - 1,
                    3: 1,
                    4: 3 * stage // 4 - 3,
                    6: stage // 4 - 1,
                    12: stage // 8 - 2,
                    13: stage // 16 - 1,
                    19: stage // 16 - 1,
                    20: stage // 8 - 2,
                }
    data = bfile('a322048')
    assert all(v == data[n] for n,v in sampled.items())
    assert all(sampled[n] == 2*sampled[n-1]+11 for n in range(5,11))
    assert all(data[n] == 2*data[n-1]+11 for n in data if n >= 5)
    return dict(max_stage=1024, sampled=sampled, bfile_terms=len(data),
                note='Persistent ON cells; exactly one neighbor in the full ON set.')


def pell_check():
    valid = []
    for m in range(1, 2_000_001):
        s = (7*m**4+5*m*m)//12
        x2 = 21*m*m+15
        good = isqrt(s)**2 == s
        assert good == (isqrt(x2)**2 == x2)
        if good:
            valid.append(m)
    assert valid == [1,17,127,1871,13969,205793,1536463]
    return dict(max_size=2_000_000, valid_sizes=valid,
                note='Finite check only; prior public descent supplies the proof route.')


print(json.dumps(dict(a336186=pell_check(), a338942=digit_check(),
                      a322048=knight_check()), indent=2))
