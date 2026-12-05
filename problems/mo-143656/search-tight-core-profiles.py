#!/usr/bin/env python3
"""Search for profiles that defeat the quarter-bound split test.

Pipe check-shared-forbidden-ports --tight into this script. SciPy's MILP
solver is used for exploration; infeasibility output is not a proof certificate.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
import gzip
import json
from pathlib import Path
import subprocess
import sys

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import lil_matrix


def labels(triples, pair):
    return {(layer, label) for vertex in pair for layer, label in enumerate(triples[vertex])}


def pair_choices(triples, degree, shared_cost=4):
    independent = [(u, v) for u, v in combinations(range(8), 2)
                   if all(a != b for a, b in zip(triples[u], triples[v]))]
    for first, second in combinations(independent, 2):
        if set(first) & set(second):
            continue
        a, b = labels(triples, first), labels(triples, second)
        if shared_cost is None or sum(degree[label] for label in a & b) == shared_cost:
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
    shared = first & second
    tight = sum(label in shared for label in ports) == 4
    equal = np.zeros((cores + int(tight), columns))
    bounds = [(0, None)]*columns
    for i, label in enumerate(ports):
        equal[i//6, i] = 1
        if tight:
            equal[cores, i] = label in shared
        if tight and label in first - second:
            bounds[i] = (0, 0)
        elif tight and label in second - first:
            bounds[i] = (1, 1)
        else:
            bounds[i] = (0, 1)

    constraints = []
    upper = []
    if not tight:
        loss_first = np.zeros(columns)
        loss_second = np.zeros(columns)
        loss_first[:len(ports)] = [label in first for label in ports]
        loss_second[:len(ports)] = [-int(label in second) for label in ports]
        constraints.extend([loss_first, loss_second])
        upper.extend([2, 2 - sum(label in second for label in ports)])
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
                     A_eq=equal, b_eq=[3]*cores + ([2] if tight else []), bounds=bounds)
    if not result.success:
        return False

    # The solver only proposes weights. Check the certificate independently.
    weights = [Fraction(float(value)).limit_denominator(10000) for value in result.x[:len(ports)]]
    if any(not 0 <= weight <= 1 for weight in weights):
        raise ValueError('fractional witness has a port outside [0,1]')
    if any(sum(weights[i:i + 6]) != 3 for i in range(0, len(ports), 6)):
        raise ValueError('fractional witness has an incorrect core quota')
    if (sum(w for label, w in zip(ports, weights) if label in first) > 2
            or sum(1 - w for label, w in zip(ports, weights) if label in second) > 2):
        raise ValueError('fractional witness exceeds a forbidden-port budget')
    for layer in range(3):
        for sign in (-1, 1):
            maxima = []
            for core in range(cores):
                start = 6*core + 2*layer
                deviations = [sign*(weights[i] - Fraction(1, 2))
                              for i in range(start, start + 2) if ports[i] is None]
                maxima.append(max([0] + deviations))
            if sum(sorted(maxima, reverse=True)[:4]) > 1:
                raise ValueError('fractional witness exceeds the unmarked-port sum bound')
    return True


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


def verify_small_port_profiles(triples):
    counts = Counter((layer, label) for row in triples for layer, label in enumerate(row))
    degree = {label: 4 - count for label, count in counts.items()}
    active = {label: count for label, count in sorted(degree.items()) if count}
    if sum(active.values()) > 16:
        raise ValueError('small-profile enumeration permits at most sixteen marked ports')
    profiles = core_profiles(degree)
    all_pairs = list(pair_choices(triples, degree, shared_cost=None))
    pairs = [(a, b) for a, b in all_pairs if sum(degree[label] for label in a & b) <= 4]
    # Each loss sum in twelfths is at most 12*16, so packed byte
    # lanes can be added exactly without carry into the next loss.
    packed = {}
    for profile in profiles:
        packed[profile] = 0
        for i, (a, b) in enumerate(pairs):
            left, right, total = anchored_loss_totals((profile,), a, b, degree)
            packed[profile] |= (left | (right << 8) | (total << 16)) << (24*i)
    anchored = {label: [profile for profile in profiles if label in profile] for label in active}
    order = {profile: i for i, profile in enumerate(profiles)}
    totals = Counter()

    def covering_matchings(chosen):
        for core, profile in enumerate(chosen):
            if len(profile) != 6:
                continue
            others = chosen[:core] + chosen[core + 1:]
            if any(len(row) > 4 for row in others) or sum(map(len, others)) > 6:
                continue
            if any(a != b for first, second in all_pairs
                   for a in profile - first for b in profile - second):
                return True
        return False

    def quarter_passes(losses):
        for _ in pairs:
            if (losses & 255) <= 24 and ((losses >> 8) & 255) <= 24 and ((losses >> 16) & 255) <= 48:
                return True
            losses >>= 24
        return False

    def visit(remaining, chosen, losses=0, anchor=None, minimum=0):
        label = next((v for v in active if remaining[v]), None)
        if label is None:
            totals['profiles'] += 1
            if quarter_passes(losses):
                totals['quarter bound'] += 1
            elif covering_matchings(chosen):
                totals['direct matchings'] += 1
            elif any(passes_unmarked_sums(chosen, a, b) for a, b in pairs):
                totals['unmarked sums'] += 1
            else:
                raise ValueError(f'no certificate for core profile {chosen}')
            return
        for profile in anchored[label]:
            index = order[profile]
            if (label == anchor and index < minimum) or not all(remaining[v] for v in profile):
                continue
            for v in profile:
                remaining[v] -= 1
            visit(remaining, chosen + [profile], losses + packed[profile], label, index)
            for v in profile:
                remaining[v] += 1

    visit(active.copy(), [])
    return dict(totals)


def non_tight_charge_table(triples, include_matching=True):
    counts = Counter((layer, label) for row in triples for layer, label in enumerate(row))
    degree = {label: 4 - count for label, count in counts.items()}
    active = {label: count for label, count in degree.items() if count}
    indices = {label: i for i, label in enumerate(active)}
    degrees = list(active.values())
    profiles = core_profiles(degree)
    incidence = np.zeros((len(profiles), len(active)), dtype=np.int64)
    for i, profile in enumerate(profiles):
        for label in profile:
            incidence[i, indices[label]] = 1
    unmarked = 6 - incidence.sum(axis=1)

    def port_counts(names):
        return incidence[:, [indices[label] for label in names if label in indices]].sum(axis=1)

    charges, thresholds, components = [], [], []
    local_matching_failures = []
    for first, second in pair_choices(triples, degree, shared_cost=None):
        shared = sum(degree[label] for label in first & second)
        if shared > 4:
            continue
        a = port_counts(first - second)
        b = port_counts(second - first)
        s = port_counts(first & second)
        first_loss = np.maximum(0, 4*(a + s - 3) + unmarked)
        second_loss = np.maximum(0, 4*(b + s - 3) + unmarked)
        extra_total = np.maximum(0, 4*(a - 3) + unmarked) + np.maximum(0, 4*(b - 3) + unmarked)
        slack = 17 - 4*shared
        rows = np.array([slack*first_loss, slack*second_loss, 9*extra_total])
        charges.append(rows.max(axis=0))
        components.append(rows)
        thresholds.append(9*slack)
        if include_matching:
            allowed = [indices[v] for v in active.keys() - (first | second)]
            capacities = np.array([min(6, 12 // degrees[i]) for i in allowed],
                                  dtype=np.int64)
            score = 3*unmarked + incidence[:, allowed] @ capacities
            local_matching_failures.append((score < 12).astype(np.int64))
    # A Hall-deficient k-core set has at most 4(k-1) allowed
    # ports, so its sum of positive forbidden excesses is at least four.
    if include_matching:
        for group in combinations(range(len(triples)), 3):
            if all(len({triples[i][layer] for i in group}) == 3 for layer in range(3)):
                forbidden = labels(triples, group)
                blocked = port_counts(forbidden)
                charges.append(np.maximum(0, blocked - 2))
                thresholds.append(4)
                allowed = [indices[v] for v in active.keys() - forbidden]
                capacities = np.array([12 // degrees[i] for i in allowed], dtype=np.int64)
                score = 3*unmarked + incidence[:, allowed] @ capacities
                local_matching_failures.append((score < 12).astype(np.int64))
    charges.extend(local_matching_failures)
    thresholds.extend([1]*len(local_matching_failures))
    return (list(active), np.array(degrees), incidence,
            np.array(charges).T, np.array(thresholds), np.array(components))


def anchored_loss_totals(profiles, first, second, degree, lower_anchor=None, upper_anchor=None):
    """Exact minimum losses with independent anchored lower bounds on both sides."""
    def bound(profile, anchor):
        if anchor is None:
            return 3
        near, far = {1: (0, 4), 2: (0, 6), 3: (2, 6)}[degree[anchor]]
        return near if anchor in profile else far

    left = right = total = 0
    for profile in profiles:
        a = len(profile & (first - second))
        b = len(profile & (second - first))
        shared = len(profile & first & second)
        unmarked = 6 - len(profile)
        lower = unmarked*bound(profile, lower_anchor)
        upper = unmarked*bound(profile, upper_anchor)
        left += max(0, 12*(a + shared - 3) + upper)
        right += max(0, 12*(b + shared - 3) + lower)
        total += 12*shared + max(0, 12*(a - 3) + upper) + max(0, 12*(b - 3) + lower)
    return left, right, total


def verify_anchor_example():
    triples = [tuple(map(int, row)) for row in '000 001 111 122 212 230 321 332'.split()]
    counts = Counter((layer, label) for row in triples for layer, label in enumerate(row))
    degree = {label: 4 - count for label, count in counts.items()}
    rows = [('0', '0', ''), ('0', '0', ''), ('12', '12', '0'),
            ('13', '23', '0'), ('23', '13', '12')]
    profiles = [{(layer, int(label)) for layer, labels in enumerate(row) for label in labels}
                for row in rows]
    if Counter(label for profile in profiles for label in profile) != {
            label: d for label, d in degree.items() if d}:
        raise ValueError('example has incorrect outside port counts')
    if not all(profile in core_profiles(degree) for profile in profiles):
        raise ValueError('example includes an invalid core type')
    choices = [(a, b) for a, b in pair_choices(triples, degree, shared_cost=None)
               if sum(degree[label] for label in a & b) <= 4]
    limits = (24, 24, 48)
    if any(all(loss <= limit for loss, limit in zip(anchored_loss_totals(profiles, a, b, degree), limits))
           for a, b in choices):
        raise ValueError('example has a quarter-bound certificate')
    first = labels(triples, (0, 2))
    second = labels(triples, (3, 5))
    losses = anchored_loss_totals(profiles, first, second, degree, lower_anchor=(2, 0))
    if (first, second) not in choices or any(loss > limit for loss, limit in zip(losses, limits)):
        raise ValueError('anchored certificate failed')
    print(f'Quarter bounds fail for {len(choices)} pair choices; anchored minima are {losses} in twelfths.')

def validate_non_tight_charge(degree, incidence, charges, thresholds, prices, weights):
    # The certificate has at most 434 choice weights, all bounded by 10^9.
    # This keeps the integer matrix products well below int64 overflow.
    if (any(abs(value) > 10**9 for value in prices)
            or any(not 0 <= value <= 10**9 for value in weights)):
        raise ValueError('non-tight charge certificate coefficient out of range')
    if not np.all(charges @ weights <= incidence @ prices):
        raise ValueError('non-tight charge certificate fails on a core type')
    if prices @ degree >= weights @ thresholds:
        raise ValueError('non-tight charge certificate has no strict bound')


def generate_non_tight_charge(triples):
    names, degree, incidence, costs, thresholds, _ = non_tight_charge_table(triples)
    choices = len(thresholds)
    result = linprog(
        np.r_[degree, np.zeros(choices)],
        A_ub=np.c_[-incidence, costs], b_ub=np.zeros(len(incidence)),
        A_eq=[np.r_[np.zeros(len(degree)), thresholds]], b_eq=[1],
        bounds=[(None, None)]*len(degree) + [(0, None)]*choices,
    )
    if not result.success or result.fun >= 1:
        return None
    scale = 10**7
    prices = np.ceil(result.x[:len(degree)]*scale).astype(np.int64) + 1
    weights = np.floor(np.maximum(0, result.x[len(degree):])*scale).astype(np.int64)
    if prices @ degree >= weights @ thresholds:
        return None
    validate_non_tight_charge(degree, incidence, costs, thresholds, prices, weights)
    return {
        'prices': {f'{layer}:{label}': int(price) for (layer, label), price in zip(names, prices) if price},
        'weights': {str(i): int(weight) for i, weight in enumerate(weights) if weight},
    }


def verify_non_tight_charge(triples, certificate):
    names, degree, incidence, costs, thresholds, _ = non_tight_charge_table(triples)
    verify_charge_weights(names, degree, incidence, costs, thresholds, certificate)


def verify_charge_weights(names, degree, incidence, costs, thresholds, certificate):
    recorded_prices = {tuple(map(int, key.split(':'))): value
                       for key, value in certificate['prices'].items()}
    recorded_weights = {int(key): value for key, value in certificate['weights'].items()}
    if (not recorded_prices.keys() <= set(names)
            or not recorded_weights.keys() <= set(range(len(thresholds)))
            or any(type(value) is not int for value in (*recorded_prices.values(), *recorded_weights.values()))):
        raise ValueError('invalid non-tight charge certificate')
    prices = [recorded_prices.get(label, 0) for label in names]
    weights = [recorded_weights.get(i, 0) for i in range(len(thresholds))]
    validate_non_tight_charge(degree, incidence, costs, thresholds, prices, weights)



def first_core_indices(names, incidence):
    label_bits = {name: 1 << i for i, name in enumerate(sorted(names))}
    masks = incidence @ np.array([label_bits[name] for name in names], dtype=np.int64)
    return {int(mask): i for i, mask in enumerate(masks) if mask & 1}


def verify_root_charges(triples, certificates):
    names, degree, incidence, costs, thresholds, _ = non_tight_charge_table(triples)
    root_index = first_core_indices(names, incidence)
    for key, certificate in certificates.items():
        mask = int(key)
        if str(mask) != key or mask not in root_index:
            raise ValueError('invalid first-anchor core mask')
        if 'branch' in certificate:
            verify_non_tight_branches(triples, certificate['branch'], fixed_mask=mask)
            continue
        index = root_index[mask]
        # The first core accounts for exact ports and a known contribution
        # to each necessary failure inequality. Charge the remaining cores.
        verify_charge_weights(names, degree-incidence[index], incidence, costs,
                              thresholds-costs[index], certificate)
    return len(certificates)


def generate_non_tight_branches(triples, max_depth=3, max_calls=70, width=4,
                                with_matching=False, allow_deferred=False, integral=False):
    names, degree, incidence, costs, thresholds, components = non_tight_charge_table(
        triples, include_matching=with_matching or integral
    )
    profiles = len(incidence)
    choices = len(components)
    calls = 0

    def relax(path):
        nonlocal calls
        calls += 1
        rows, rhs = [], []
        for kind, index, value in path:
            if kind == 'pair':
                rows.append(components[index, value])
                rhs.append(thresholds[index])
            else:
                sign = 1 if kind == 'min' else -1
                row = np.zeros(profiles, dtype=np.int64)
                row[index] = sign
                rows.append(row)
                rhs.append(sign*value)
        branch = np.asarray(rows, dtype=np.int64).reshape((-1, profiles))
        matrix = np.c_[costs, branch.T]
        target = np.r_[thresholds, rhs].astype(np.int64)
        result = linprog(np.zeros(profiles), A_eq=incidence.T, b_eq=degree,
                         A_ub=-matrix.T, b_ub=-target, options={'time_limit': 1})
        return result, matrix, target

    def exact_leaf(matrix, target):
        size = len(degree)
        result = linprog(
            np.zeros(size + len(target)), A_ub=np.c_[incidence, matrix], b_ub=np.zeros(profiles),
            A_eq=[np.r_[degree, target]], b_eq=[1],
            bounds=[(None, None)]*size + [(0, None)]*len(target), options={'time_limit': 2},
        )
        if not result.success:
            return None
        scale = 10**7
        prices = np.floor(result.x[:size]*scale).astype(np.int64) - 1
        values = np.maximum(0, result.x[size:])*scale
        weights = np.where(np.any(matrix < 0, axis=0), np.ceil(values), np.floor(values)).astype(np.int64)
        if (any(abs(value) > 10**12 for value in prices) or any(value > 10**12 for value in weights)
                or prices @ degree + weights @ target <= 0
                or np.any(incidence @ prices + matrix @ weights > 0)):
            return None
        return {
            'prices': {f'{layer}:{label}': int(price) for (layer, label), price in zip(names, prices) if price},
            'weights': {str(i): int(weight) for i, weight in enumerate(weights) if weight},
        }

    def walk(path, result, matrix, target):
        if result.status == 2:
            return exact_leaf(matrix, target)
        if not result.success or len(path) >= max_depth or calls > max_calls:
            return None
        scores = (components @ result.x).max(axis=1)/thresholds[:choices]
        if integral:
            pair = int(np.argmin(scores))
            if scores[pair] < 1 - 1e-7:
                paths = [path + [('pair', pair, reason)] for reason in range(3)]
                node = {'pair': pair}
            else:
                distances = np.abs(result.x - np.rint(result.x))
                index = int(np.argmax(distances))
                if distances[index] <= 1e-7:
                    return None  # an integral quarter-bound obstruction
                split = int(np.floor(result.x[index]))
                paths = [path + [('max', index, split)], path + [('min', index, split + 1)]]
                node = {'profile': index, 'split': split}
            children = []
            for child in paths:
                certificate = walk(child, *relax(child))
                if certificate is None:
                    return None
                children.append(certificate)
            return {**node, 'branches': children}

        remaining = set(range(choices)) - {index for kind, index, _ in path if kind == 'pair'}
        deferred = None
        for pair in sorted(remaining, key=lambda i: (scores[i], i))[:width]:
            paths = [path + [('pair', pair, reason)] for reason in range(3)]
            children = [relax(child) for child in paths]
            if not any(result.status == 2 for result, _, _ in children):
                if allow_deferred and deferred is None:
                    deferred = (pair, paths, children)
                continue
            certificates = [walk(child, *args) for child, args in zip(paths, children)]
            if all(certificate is not None for certificate in certificates):
                return {'pair': pair, 'branches': certificates}
            if calls > max_calls:
                break
        if deferred is not None and calls <= max_calls:
            pair, paths, children = deferred
            certificates = [walk(child, *args) for child, args in zip(paths, children)]
            if all(certificate is not None for certificate in certificates):
                return {'pair': pair, 'branches': certificates}
        return None

    tree = walk([], *relax([]))
    if tree is not None:
        if integral:
            tree = {'integer': tree}
        elif with_matching:
            tree = {'matching': tree}
        verify_non_tight_branches(triples, tree)
    return tree


def verify_non_tight_branches(triples, tree, fixed_mask=None):
    integral = 'integer' in tree
    with_matching = 'matching' in tree or integral
    if with_matching:
        tree = tree['integer'] if integral else tree['matching']
    names, degree, incidence, costs, thresholds, components = non_tight_charge_table(
        triples, include_matching=with_matching
    )
    pair_thresholds = np.repeat(thresholds[:len(components), None], 3, axis=1)
    if fixed_mask is not None:
        indices = first_core_indices(names, incidence)
        if fixed_mask not in indices:
            raise ValueError('invalid first-anchor core mask')
        fixed_index = indices[fixed_mask]
        degree = degree - incidence[fixed_index]
        thresholds = thresholds - costs[fixed_index]
        if len(components):
            pair_thresholds = pair_thresholds - components[:, :, fixed_index]
    choices = len(components)
    base_rows = len(thresholds)

    def verify(node, path):
        if 'branches' in node:
            if len(path) >= (32 if integral else 10):
                raise ValueError('failure branch exceeds the depth limit')
            if 'pair' in node:
                pair = node['pair']
                if pair not in range(choices) or len(node['branches']) != 3:
                    raise ValueError('invalid non-tight failure branch')
                conditions = [('pair', pair, reason) for reason in range(3)]
            else:
                index, split = node['profile'], node['split']
                if (not integral or type(index) is not int or index not in range(len(incidence))
                        or type(split) is not int or not 0 <= split < 3 or len(node['branches']) != 2):
                    raise ValueError('invalid integer profile branch')
                conditions = [('max', index, split), ('min', index, split + 1)]
            return sum(verify(child, path + [condition])
                       for child, condition in zip(node['branches'], conditions))
        recorded_prices = {tuple(map(int, key.split(':'))): value
                           for key, value in node['prices'].items()}
        recorded_weights = {int(key): value for key, value in node['weights'].items()}
        if (not recorded_prices.keys() <= set(names)
                or not recorded_weights.keys() <= set(range(base_rows + len(path)))
                or any(type(value) is not int or abs(value) > 10**12
                       for value in (*recorded_prices.values(), *recorded_weights.values()))
                or any(value < 0 for value in recorded_weights.values())):
            raise ValueError('invalid non-tight branch certificate')
        # At most 868 base rows and 32 branch rows, with
        # integer row coefficients below 300, fit in int64.
        prices = np.array([recorded_prices.get(label, 0) for label in names], dtype=np.int64)
        weights = np.array([recorded_weights.get(i, 0) for i in range(base_rows + len(path))],
                           dtype=np.int64)
        proof = incidence @ prices + costs @ weights[:base_rows]
        lower = prices @ degree + weights[:base_rows] @ thresholds
        for offset, (kind, index, value) in enumerate(path, base_rows):
            weight = weights[offset]
            if kind == 'pair':
                proof += components[index, value]*weight
                lower += pair_thresholds[index, value]*weight
            else:
                sign = 1 if kind == 'min' else -1
                proof[index] += sign*weight
                lower += sign*value*weight
        if lower <= 0 or np.any(proof > 0):
            raise ValueError('non-tight branch certificate has no contradiction')
        return 1

    return verify(tree, [])


def quarter_obstruction_checker(triples):
    counts = Counter((layer, label) for row in triples for layer, label in enumerate(row))
    degree = {label: 4 - count for label, count in counts.items()}
    active = {label: count for label, count in degree.items() if count}
    legal = set(core_profiles(degree))
    choices = [(a, b) for a, b in pair_choices(triples, degree, shared_cost=None)
               if sum(degree[label] for label in a & b) <= 4]
    limits = (24, 24, 48)

    def verify(profiles):
        if Counter(label for profile in profiles for label in profile) != active:
            raise ValueError('quarter obstruction has incorrect marked port counts')
        if not set(profiles) <= legal:
            raise ValueError('quarter obstruction has an invalid core type')
        if any(all(loss <= limit for loss, limit in zip(anchored_loss_totals(profiles, a, b, degree), limits))
               for a, b in choices):
            raise ValueError('record is not an obstruction to the uniform quarter bounds')
        if not any(passes_unmarked_sums(profiles, a, b) for a, b in choices):
            raise ValueError('no stronger unmarked-port certificate for this record')

    return sorted(active), verify


def verify_quarter_obstruction(triples, record):
    _, verify = quarter_obstruction_checker(triples)
    verify([frozenset(map(tuple, core)) for core in record])


def verify_pruned_profiles(pattern, enumerator, enumeration_timeout=None, max_exceptions=None,
                           shards=1, memoize=False, symmetry=False, root_charges=None,
                           shard_index=None, second_shard=None):
    triples = list(zip(*(map(int, coordinate) for coordinate in pattern.split())))
    names, verify = quarter_obstruction_checker(triples)
    certified_roots = []
    if root_charges:
        verify_root_charges(triples, root_charges)
        certified_roots = sorted(root_charges, key=int)

    def enumerate_shard(shard):
        command = [str(enumerator.resolve())]
        if shards != 1:
            command.extend(['--shard', str(shard), str(shards)])
        if second_shard is not None:
            command.extend(['--second-shard', *map(str, second_shard)])
        if memoize:
            command.append('--memo')
        if symmetry:
            command.append('--symmetry')
        for mask in certified_roots:
            command.extend(['--covered-root', mask])
        return subprocess.run(command, input=pattern + '\n', capture_output=True, check=True,
                              text=True, timeout=enumeration_timeout).stdout

    def check_output(output):
        lines = output.splitlines()
        if len(lines) < 2 or lines[0] != pattern or not lines[-1].startswith('TOTAL '):
            raise ValueError('enumerator returned an incomplete pattern')
        nodes, exceptions, pruned = map(int, lines[-1].split()[1:])
        if exceptions != len(lines) - 2 or not 0 <= exceptions + pruned <= nodes:
            raise ValueError('invalid enumerator summary')
        if max_exceptions is not None and exceptions > max_exceptions:
            raise ValueError('residual profile count exceeds the search limit')
        for line in lines[1:-1]:
            masks = list(map(int, line.split()))
            if not masks or any(not 0 < mask < 1 << len(names) for mask in masks):
                raise ValueError('invalid profile mask')
            profiles = [frozenset(label for i, label in enumerate(names) if mask & (1 << i))
                        for mask in masks]
            verify(profiles)
        return nodes, exceptions, pruned

    if shard_index is not None:
        if not 0 <= shard_index < shards:
            raise ValueError('profile shard index is out of range')
        return check_output(enumerate_shard(shard_index))
    if shards == 1:
        return check_output(enumerate_shard(0))
    with ThreadPoolExecutor(max_workers=shards) as pool:
        return tuple(map(sum, zip(*(check_output(output) for output in
                                   pool.map(enumerate_shard, range(shards))))))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('patterns', type=int, nargs='*', help='zero-based indices, default all')
    parser.add_argument('--time-limit', type=float, default=10, help='seconds per pattern')
    parser.add_argument('--verify-charges', action='store_true', help='check the saved rational certificates')
    parser.add_argument('--verify-anchor-example', action='store_true',
                        help='check the cost-three example using asymmetric unmarked bounds')
    parser.add_argument('--verify-pruned-profiles', type=Path, metavar='EXECUTABLE',
                        help='run the exact obstruction enumerator and check every residual profile')
    parser.add_argument('--profile-shards', type=int, default=1,
                        help='parallel root shards for the pruned profile checker')
    parser.add_argument('--profile-shard-index', type=int,
                        help='verify one zero-based shard of the declared count')
    parser.add_argument('--profile-second-shard', type=int, nargs=2, metavar=('INDEX', 'COUNT'),
                        help='verify one partition of the second-core choices in a selected root shard')
    parser.add_argument('--profile-memo', action='store_true',
                        help='cache quarter-certified subtrees within each enumerator shard')
    parser.add_argument('--profile-symmetry', action='store_true',
                        help='search only orbit-minimal types at the first anchor')
    parser.add_argument('--profile-root-charges', type=Path, metavar='JSON',
                        help='verify and skip certified first-anchor core types during enumeration')
    parser.add_argument('--verify-small-port-patterns', action='store_true',
                        help='exhaustively verify a stream of patterns with at most sixteen marked ports')
    parser.add_argument('--verify-exceptional', action='store_true',
                        help='exhaustively verify tight patterns 15 and 16')
    charge_mode = parser.add_mutually_exclusive_group()
    charge_mode.add_argument('--generate-non-tight-charges', action='store_true',
                             help='write integer certificates as JSON on stdout')
    charge_mode.add_argument('--verify-quarter-obstructions', type=Path, metavar='JSON',
                             help='check quarter-bound counterprofiles and their stronger certificates')
    charge_mode.add_argument('--verify-root-charges', type=Path, metavar='JSON',
                             help='check integer charge certificates for first-anchor core types')
    charge_mode.add_argument('--verify-non-tight-charges', type=Path, metavar='JSON',
                             help='verify integer certificates from the given file')
    charge_mode.add_argument('--generate-non-tight-branches', action='store_true',
                             help='search for integer failure branches and write JSON')
    charge_mode.add_argument('--verify-non-tight-branches', type=Path, metavar='JSON',
                             help='verify integer failure branches from the given file')
    parser.add_argument('--branch-depth', type=int, default=3)
    parser.add_argument('--branch-calls', type=int, default=70)
    parser.add_argument('--branch-width', type=int, default=4)
    parser.add_argument('--branch-with-matching', action='store_true',
                        help='include independent-triple and local matching bounds')
    parser.add_argument('--branch-integral', action='store_true',
                        help='also split on integer core-type counts')
    parser.add_argument('--branch-deferred', action='store_true',
                        help='also explore a split when none of its children closes immediately')
    args = parser.parse_args()
    if args.profile_shard_index is not None and not args.verify_pruned_profiles:
        parser.error('--profile-shard-index requires --verify-pruned-profiles')
    if args.profile_second_shard is not None:
        index, count = args.profile_second_shard
        if args.profile_shard_index is None or not 0 <= index < count:
            parser.error('--profile-second-shard requires a selected root shard and 0 <= INDEX < COUNT')
    if args.profile_root_charges and not args.verify_pruned_profiles:
        parser.error('--profile-root-charges requires --verify-pruned-profiles')
    if args.verify_anchor_example:
        verify_anchor_example()
        return
    if args.verify_pruned_profiles:
        if args.profile_shards < 1:
            parser.error('profile shard count must be positive')
        if args.profile_shard_index is not None and not 0 <= args.profile_shard_index < args.profile_shards:
            parser.error('profile shard index must be smaller than the shard count and nonnegative')
        root_charges = json.loads(args.profile_root_charges.read_text()) if args.profile_root_charges else {}
        for line in sys.stdin:
            pattern = ' '.join(line.split())
            print(pattern, verify_pruned_profiles(pattern, args.verify_pruned_profiles,
                                                  shards=args.profile_shards,
                                                  memoize=args.profile_memo,
                                                  symmetry=args.profile_symmetry,
                                                  root_charges=root_charges.pop(pattern, None),
                                                  shard_index=args.profile_shard_index,
                                                  second_shard=args.profile_second_shard), flush=True)
        if root_charges:
            parser.error('the stream did not contain every root-charge pattern')
        return
    if args.verify_small_port_patterns:
        for line in sys.stdin:
            pattern = ' '.join(line.split())
            triples = list(zip(*(map(int, coordinate) for coordinate in pattern.split())))
            print(pattern, verify_small_port_profiles(triples), flush=True)
        return
    if args.generate_non_tight_branches and not (
            1 <= args.branch_depth <= (32 if args.branch_integral else 10)
            and args.branch_calls > 0 and args.branch_width > 0):
        parser.error('branch depth must be 1..10 (1..32 with --branch-integral); calls and width must be positive')
    generating = args.generate_non_tight_charges or args.generate_non_tight_branches
    if (generating or args.verify_root_charges or args.verify_non_tight_charges or args.verify_non_tight_branches
            or args.verify_quarter_obstructions):
        if args.patterns or args.verify_exceptional or args.verify_charges:
            parser.error('non-tight charge modes use their own pattern stream')
        certificates = {}
        source = (args.verify_root_charges or args.verify_non_tight_charges
                  or args.verify_non_tight_branches or args.verify_quarter_obstructions)
        if source:
            if source.suffix == '.gz':
                with gzip.open(source, 'rt', encoding='utf-8') as stream:
                    certificates = json.load(stream)
            else:
                certificates = json.loads(source.read_text())
        verified = leaves = roots = 0
        for line in sys.stdin:
            key = ' '.join(line.split())
            triples = list(zip(*(map(int, coordinate) for coordinate in key.split())))
            if generating:
                if args.generate_non_tight_charges:
                    certificate = generate_non_tight_charge(triples)
                else:
                    certificate = generate_non_tight_branches(
                        triples, args.branch_depth, args.branch_calls, args.branch_width,
                        args.branch_with_matching, args.branch_deferred, args.branch_integral
                    )
                if certificate is not None:
                    certificates[key] = certificate
            else:
                certificate = certificates.pop(key, None)
                if certificate is not None:
                    if args.verify_root_charges:
                        roots += verify_root_charges(triples, certificate)
                    elif args.verify_non_tight_branches:
                        leaves += verify_non_tight_branches(triples, certificate)
                    elif args.verify_quarter_obstructions:
                        verify_quarter_obstruction(triples, certificate)
                    else:
                        verify_non_tight_charge(triples, certificate)
                    verified += 1
        if generating:
            print(json.dumps(certificates, separators=(',', ':')))
        else:
            if certificates:
                parser.error('the stream did not contain every certificate pattern')
            if args.verify_root_charges:
                print(f'Verified {roots} first-anchor root charges in {verified} patterns.')
            elif args.verify_non_tight_branches:
                print(f'Verified {verified} non-tight branch certificates with {leaves} leaves.')
            elif args.verify_quarter_obstructions:
                print(f'Verified {verified} quarter-bound obstructions with stronger certificates.')
            else:
                print(f'Verified {verified} non-tight charge certificates.')
        return
    if args.verify_exceptional and (args.patterns or args.verify_charges):
        parser.error('--verify-exceptional uses the complete tight-pattern stream')
    certificates = {}
    branch_certificates = {}
    if args.verify_charges:
        if args.patterns:
            parser.error('--verify-charges needs the complete tight-pattern stream')
        certificates = json.loads(Path(__file__).with_name('tight-profile-charges.json').read_text())
        branch_certificates = json.loads(Path(__file__).with_name('tight-profile-branches.json').read_text())
    exceptional = {15, 16} if args.verify_exceptional else set()
    for i, line in enumerate(sys.stdin):
        if (args.patterns and i not in args.patterns) or (args.verify_exceptional and i not in exceptional):
            continue
        triples = list(zip(*(map(int, coordinate) for coordinate in line.split())))
        if args.verify_exceptional:
            print(i, verify_small_port_profiles(triples), flush=True)
            exceptional.remove(i)
        elif args.verify_charges:
            key = ' '.join(line.split())
            certificate = certificates.pop(key, None)
            if certificate is not None:
                print(i, 'verified charge bound', verify_charges(triples, certificate))
            tree = branch_certificates.pop(key, None)
            if tree is not None:
                print(i, 'verified failure branches with', verify_branch_charges(triples, tree), 'leaves')
        else:
            print(i, *search(triples, args.time_limit), flush=True)
    if certificates or branch_certificates or exceptional:
        parser.error('the tight-pattern stream did not contain every certificate pattern')


if __name__ == '__main__':
    main()
