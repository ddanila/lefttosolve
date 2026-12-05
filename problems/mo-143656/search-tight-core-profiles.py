#!/usr/bin/env python3
"""Search for profiles that defeat the quarter-bound split test.

Pipe check-shared-forbidden-ports --tight into this script. SciPy's MILP
solver is used for exploration; infeasibility output is not a proof certificate.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import lil_matrix


def labels(triples, pair):
    return {(layer, label) for vertex in pair for layer, label in enumerate(triples[vertex])}


def pair_choices(triples, degree):
    independent = [(u, v) for u, v in combinations(range(8), 2)
                   if all(a != b for a, b in zip(triples[u], triples[v]))]
    for first, second in combinations(independent, 2):
        if set(first) & set(second):
            continue
        a, b = labels(triples, first), labels(triples, second)
        if sum(degree[label] for label in a & b) == 4:
            yield a, b


def core_profiles(degree):
    by_layer = []
    for layer in range(3):
        names = [None] + [label for label in sorted(degree) if label[0] == layer and degree[label]]
        by_layer.append([tuple(x for x in pair if x is not None)
                         for pair in combinations_with_replacement(names, 2)
                         if pair[0] is None or pair[0] != pair[1]])
    return [frozenset(first + second + third) for first, second, third in product(*by_layer)
            if first or second or third]


def shared_interval(profile, first, second):
    shared = len(profile & first & second)
    forced_first = len(profile & (second - first))
    free = len(profile - (first | second))
    unmarked = 6 - len(profile)
    return (max(0, 12 - 4*forced_first - 4*free - 3*unmarked),
            min(4*shared, 12 - 4*forced_first - unmarked))


def passes(profile_multiset, first, second):
    intervals = [shared_interval(profile, first, second) for profile in profile_multiset]
    return (all(lo <= hi for lo, hi in intervals)
            and sum(lo for lo, _ in intervals) <= 8 <= sum(hi for _, hi in intervals))


def passes_unmarked_sums(profiles, first, second):
    # For each sign and layer, bound the sum of the four largest
    # nonnegative deviations from a half, taking at most one per core.
    # A threshold t and core slacks z encode this as 4t + sum(z) <= 1.
    cores = len(profiles)
    ports = []
    for profile in profiles:
        for layer in range(3):
            marked = sorted(label for label in profile if label[0] == layer)
            ports.extend(marked + [None]*(2 - len(marked)))
    columns = len(ports) + 6*(1 + cores)
    equal = np.zeros((cores + 1, columns))
    bounds = [(0, None)]*columns
    for i, label in enumerate(ports):
        equal[i//6, i] = 1
        equal[cores, i] = label in first & second
        if label in first - second:
            bounds[i] = (0, 0)
        elif label in second - first:
            bounds[i] = (1, 1)
        else:
            bounds[i] = (0, 1)

    constraints = []
    upper = []
    for layer in range(3):
        for direction, sign in enumerate((1, -1)):
            offset = len(ports) + (2*layer + direction)*(1 + cores)
            threshold = np.zeros(columns)
            threshold[offset] = 4
            threshold[offset + 1:offset + 1 + cores] = 1
            constraints.append(threshold)
            upper.append(1)
            for core in range(cores):
                for i in range(6*core + 2*layer, 6*core + 2*layer + 2):
                    if ports[i] is not None:
                        continue
                    row = np.zeros(columns)
                    row[i] = sign
                    row[offset] = row[offset + 1 + core] = -1
                    constraints.append(row)
                    upper.append(sign/2)
    result = linprog(np.zeros(columns), A_ub=constraints, b_ub=upper,
                     A_eq=equal, b_eq=[3]*cores + [2], bounds=bounds)
    return result.success


def search(triples, time_limit):
    counts = Counter((layer, label) for row in triples for layer, label in enumerate(row))
    degree = {label: 4 - count for label, count in counts.items()}
    active_degree = {label: count for label, count in degree.items() if count}
    profiles = core_profiles(degree)
    pairs = list(pair_choices(triples, degree))
    core_columns = len(profiles)
    columns = core_columns + 3*len(pairs)
    rows = len(active_degree) + 4*len(pairs)
    matrix = lil_matrix((rows, columns))
    lower = np.full(rows, -np.inf)
    upper = np.full(rows, np.inf)
    for row, (label, count) in enumerate(active_degree.items()):
        matrix[row, :core_columns] = [label in profile for profile in profiles]
        lower[row] = upper[row] = count
    for i, (first, second) in enumerate(pairs):
        row = len(active_degree) + 4*i
        column = core_columns + 3*i
        intervals = [shared_interval(profile, first, second) for profile in profiles]
        # An empty interval already certifies failure. Clip its endpoints
        # so the aggregate indicator constraints can be deactivated safely.
        matrix[row, :core_columns] = [lo > hi for lo, hi in intervals]
        matrix[row, column] = -1
        lower[row] = 0
        matrix[row + 1, :core_columns] = [
            min(lo, 4*len(profile & first & second))
            for profile, (lo, _) in zip(profiles, intervals)
        ]
        matrix[row + 1, column + 1] = -9
        lower[row + 1] = 0
        matrix[row + 2, :core_columns] = [max(0, hi) for _, hi in intervals]
        matrix[row + 2, column + 2] = 9
        upper[row + 2] = 16
        matrix[row + 3, column:column + 3] = 1
        lower[row + 3] = 1
    caps = [min(degree[label] for label in profile) for profile in profiles]
    result = milp(
        np.zeros(columns), integrality=np.ones(columns),
        bounds=Bounds(np.zeros(columns), caps + [1]*(columns - core_columns)),
        constraints=LinearConstraint(matrix.tocsc(), lower, upper),
        options={'time_limit': time_limit},
    )
    if result.x is not None:
        witness = [profile for profile, value in zip(profiles, result.x)
                   for _ in range(round(value))]
        assert Counter(label for profile in witness for label in profile) == active_degree
        assert not any(passes(witness, a, b) for a, b in pairs)
        print('  Verified witness:', [sorted(profile) for profile in witness], flush=True)
        if any(passes_unmarked_sums(witness, a, b) for a, b in pairs):
            print('  The stronger unmarked-port sum test certifies this profile.', flush=True)
    return len(profiles), len(pairs), result.message


def charge_rows(profile, first, second):
    lo, hi = shared_interval(profile, first, second)
    shared = 4*len(profile & first & second)
    return 9*(lo > hi), min(lo, shared), shared - max(0, hi)


def verify_branch_charges(triples, tree):
    counts = Counter((layer, label) for row in triples for layer, label in enumerate(row))
    degree = {label: 4 - count for label, count in counts.items()}
    choices = list(pair_choices(triples, degree))
    profiles = core_profiles(degree)
    contributions = [[charge_rows(profile, a, b) for a, b in choices] for profile in profiles]
    base = [[max(row) for row in contribution] for contribution in contributions]

    def verify(node, path):
        if 'branches' in node:
            pair = node['pair']
            if pair not in range(len(choices)) or len(node['branches']) != 3:
                raise ValueError('invalid failure branch')
            return sum(verify(child, path + [(pair, reason)])
                       for reason, child in enumerate(node['branches']))
        prices = {tuple(map(int, key.split(':'))): Fraction(value)
                  for key, value in node['prices'].items()}
        multipliers = {int(i): Fraction(value) for i, value in node['multipliers'].items()}
        if (not prices.keys() <= degree.keys()
                or not multipliers.keys() <= set(range(len(choices) + len(path)))
                or any(w < 0 for w in multipliers.values())):
            raise ValueError('invalid leaf certificate')
        constant = sum(degree[label]*price for label, price in prices.items())
        if constant + 9*sum(multipliers.values()) <= 0:
            raise ValueError('leaf certificate has no contradiction')
        for profile, row, charges in zip(profiles, base, contributions):
            coefficients = row + [charges[pair][reason] for pair, reason in path]
            lhs = (sum(prices.get(label, 0) for label in profile)
                   + sum(coefficients[i]*w for i, w in multipliers.items()))
            if lhs > 0:
                raise ValueError(f'leaf certificate fails on core profile {sorted(profile)}')
        return 1

    return verify(tree, [])


def verify_charges(triples, certificate):
    counts = Counter((layer, label) for row in triples for layer, label in enumerate(row))
    degree = {label: 4 - count for label, count in counts.items()}
    choices = list(pair_choices(triples, degree))
    weights = {int(i): Fraction(value) for i, value in certificate['weights'].items()}
    prices = {tuple(map(int, key.split(':'))): Fraction(value)
              for key, value in certificate['prices'].items()}
    if not (weights.keys() <= set(range(len(choices))) and min(weights.values()) >= 0
            and sum(weights.values()) == 1 and prices.keys() <= degree.keys()):
        raise ValueError('invalid charge certificate')
    total = sum(degree[label]*price for label, price in prices.items())
    if total >= 9:
        raise ValueError(f'charge bound {total} does not prove a passing pair')
    for profile in core_profiles(degree):
        charge = 0
        for i, weight in weights.items():
            first, second = choices[i]
            charge += weight*max(charge_rows(profile, first, second))
        if charge > sum(prices.get(label, 0) for label in profile):
            raise ValueError(f'charge certificate fails on core profile {sorted(profile)}')
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('patterns', type=int, nargs='*', help='zero-based indices, default all')
    parser.add_argument('--time-limit', type=float, default=10, help='seconds per pattern')
    parser.add_argument('--verify-charges', action='store_true', help='check the saved rational certificates')
    args = parser.parse_args()
    certificates = {}
    branch_certificates = {}
    if args.verify_charges:
        if args.patterns:
            parser.error('--verify-charges needs the complete tight-pattern stream')
        certificates = json.loads(Path(__file__).with_name('tight-profile-charges.json').read_text())
        branch_certificates = json.loads(Path(__file__).with_name('tight-profile-branches.json').read_text())
    for i, line in enumerate(sys.stdin):
        if args.patterns and i not in args.patterns:
            continue
        triples = list(zip(*(map(int, coordinate) for coordinate in line.split())))
        if args.verify_charges:
            key = ' '.join(line.split())
            certificate = certificates.pop(key, None)
            if certificate is not None:
                print(i, 'verified charge bound', verify_charges(triples, certificate))
            tree = branch_certificates.pop(key, None)
            if tree is not None:
                print(i, 'verified failure branches with', verify_branch_charges(triples, tree), 'leaves')
        else:
            print(i, *search(triples, args.time_limit), flush=True)
    if certificates or branch_certificates:
        parser.error('the tight-pattern stream did not contain every certificate pattern')


if __name__ == '__main__':
    main()
