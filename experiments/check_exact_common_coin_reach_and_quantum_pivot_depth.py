"""Finite frame certificate, original-loss checks, circuit cones and exact output variances."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

from check_passing_native_words_at_positive_component_ceilings import paired_rows
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from fair_pivot_words_from_one_or_two_shared_coins import FairOptimalPivots, native_fair_optimum
from sampling_joint_loss_budgets_on_named_corner_cells import optimal_split_counts


def requirements(a, b):
    # Exterior row i, column j. Column four is the group of two spare q-bins.
    return {(i, j): int(j == b) for i in range(4) for j in range(5) if (i == a) ^ (j == b)}


def size(types):
    return sum(1+(j == 4) for i, j in types)


def equality_certificates():
    pairs = list(product(range(4), repeat=2))
    masks = {ab: requirements(*ab) for ab in pairs}
    one_tests = 0
    for x, y in product(pairs, repeat=2):
        ex, ey = masks[x], masks[y]
        same = {t for t in ex.keys() & ey.keys() if ex[t] == ey[t]}
        if x[0] == y[0] or x[1] == y[1]:
            assert size(same) >= 2
            continue
        assert not same and size(ex.keys() | ey.keys()) == 14
        for z in set(pairs)-{x}:
            ez = masks[z]
            oppose_x = {t for t in ex.keys() & ez.keys() if ex[t] != ez[t]}
            agree_y = {t for t in ey.keys() & ez.keys() if ey[t] == ez[t]}
            assert max(size(oppose_x), size(agree_y), size(ez.keys()-ex.keys()-ey.keys())) >= 2
            one_tests += 1

    states = list(product(range(2), repeat=2))
    balanced = []
    for ones in combinations(range(4), 2):
        tab = tuple(int(i in ones) for i in range(4))
        reads = tuple(j for j in range(2) if any(tab[i] != tab[i ^ (2 >> j)] for i in range(4)))
        balanced.append((tab, reads))
    labels = [x for x in product(range(4), repeat=4) if
              all(v <= 1+max(x[:i], default=-1) for i, v in enumerate(x))]
    prices = Counter()
    best = []
    for aa, bb in product(labels, repeat=2):
        edges = [masks[a, b] for a, b in zip(aa, bb)]
        loads = Counter()
        for t in set().union(*(e.keys() for e in edges)):
            legal = {uses for table, uses in balanced if
                     all(t not in e or e[t] == bit for e, bit in zip(edges, table))}
            if not legal:
                break
            singles = legal & {(0,), (1,)}
            if len(singles) == 2:
                kind = "either"
            elif singles:
                kind = next(iter(singles))[0]
            else:
                kind = "both"
            loads[kind] += size([t])
        else:
            cost = loads["both"]+max(loads[0], loads[1], F(loads[0]+loads[1]+loads["either"], 2))
            prices[cost] += 1
            if cost == 8:
                best.append((aa, bb))
    split1, split2 = (0, 0, 1, 1), (0, 1, 0, 1)
    assert len(labels) == 15 and set(best) == {(split1, split2), (split2, split1)}
    assert min(prices) == 8 and min(p for p in prices if p > 8) == 9 and sum(prices.values()) == 100
    grid = [masks[a, b] for a, b in states]
    covered = set().union(*(e.keys() for e in grid))
    assert size(covered) == 16
    two_tests = 0
    for j, e in enumerate(grid):
        forced = {}
        for t in covered:
            tags = [g.get(t) for g in grid]
            if tags[j] is not None:
                forced[t] = tags[j]
            else:
                for bit in range(2):
                    if tags.count(bit) == 2:
                        forced[t] = 1-bit
        for alt in masks.values():
            if alt == e:
                continue
            contradictions = [t for t in alt.keys() & forced.keys() if alt[t] != forced[t]]
            assert size(contradictions) >= 1 or size(alt.keys()-covered) >= 2
            two_tests += 1
    # Read loads below 8q/3 cannot cover E_ab using signed copies.
    positions = list(product(range(4), range(5)))
    incidences = {t: {ab for ab in pairs if t in masks[ab]} for t in positions}
    assert all(len(edges) == (4 if t[1] == 4 else 6) for t, edges in incidences.items())
    assert max(len(incidences[t] & incidences[u]) for t, u in combinations(positions, 2)) == 3
    assert 16*4 == 64 and 128**2 == 64*(72*F(8, 3)+64)
    return one_tests, len(labels)**2, sorted((str(p), n) for p, n in prices.items()), two_tests


def circuit_draws():
    rng = Random(948271)
    words = ordinary = native = wires = 0
    for k, q in ((1, 1), (2, 2), (1, 6), (1, 17), (2, 32)):
        rows, _ = transformed(paired_rows(k, q), rng)
        for mode in (1, 2):
            source = FairOptimalPivots(rows, mode)
            load = (14 if mode == 1 else 8)*q
            assert {len(g) for g in source.groups} == {load}
            layers = source.circuit()
            assert len(layers) <= (load-1).bit_length()+2
            # Each output is one fair root (or a private fair wire), with its signed frame.
            roots = {}
            for layer in layers:
                used = set()
                for op, *vs in layer:
                    assert not used.intersection(vs)
                    used.update(vs)
                    v = vs[0]
                    if op == "H":
                        assert v not in roots
                        roots[v] = (v, 0)
                    elif op == "X":
                        r, off = roots[v]
                        roots[v] = (r, 1-off)
                    else:
                        child = vs[1]
                        assert op == "CX" and child not in roots
                        roots[child] = roots[v]
            assert roots.keys() == source.source.model.pivots
            assert max(Counter(r for r, _ in roots.values()).values()) == load
            wires += len(roots)
            for common in product(range(2), repeat=len(source.groups)):
                private = [rng.randrange(2) for _ in source.free]
                for v in (private, [1-b for b in private]):
                    sample = source.complete(common, v)
                    assert literal_score(rows, sample.word) == sample.loss == 15*q*k
                    sent = {min(group): b for group, b in zip(source.groups, common)}
                    sent.update(zip(source.free, v))
                    assert all((sent[r] ^ off) == sample.word[p] for p, (r, off) in roots.items())
                    ordinary += len(rows)
                    words += 1
            if (k, q) == (2, 2):
                for decorated in (False, True):
                    _, _, blocks = print_native(rows, decorated)
                    printed, _ = transformed([r for block in blocks for r in block], rng)
                    lifted = native_fair_optimum(printed, rng, mode)
                    assert lifted.loss == literal_score(printed, lifted.word) == 15*q*k
                    native += len(printed)
    for q in (1, 2, 6, 17, 32):
        total = sum(optimal_split_counts(q))
        rejection = 1-F(total, 16 << (16*q))
        assert F(3, 8)+rejection < F(1, 2)
    return words, wires, ordinary, native


def quantum_variances():
    # Product |0...0>, rational one-site rotations and two-qubit rotations.
    rng = Random(73281)
    checks = 0
    n = 6
    for _ in range(16):
        amp = [F(i == 0) for i in range(1 << n)]
        cones = [{i} for i in range(n)]
        for v in range(n):
            for z in range(1 << n):
                if not z & (1 << v):
                    w = z | (1 << v)
                    a, b = amp[z], amp[w]
                    amp[z], amp[w] = (3*a-4*b)/5, (4*a+3*b)/5
        for _ in range(rng.randrange(1, 4)):
            order = rng.sample(range(n), n)
            for v, w in zip(order[::2], order[1::2]):
                s = cones[v] | cones[w]
                cones[v], cones[w] = s, s
                lo, hi = rng.sample(range(4), 2)
                def place(num):
                    return ((num & 1) << v) | ((num >> 1) << w)
                for base in range(1 << n):
                    if not base & ((1 << v) | (1 << w)):
                        i, j = base | place(lo), base | place(hi)
                        a, b = amp[i], amp[j]
                        amp[i], amp[j] = (3*a-4*b)/5, (4*a+3*b)/5
        probabilities = [a*a for a in amp]
        assert sum(probabilities) == 1
        k = max(sum(i in s for s in cones) for i in range(n))
        marginal = [sum(p for z, p in enumerate(probabilities) if z >> i & 1) for i in range(n)]
        variance_sum = sum(q*(1-q) for q in marginal)
        for frame in range(1 << n):
            values = [(z ^ frame).bit_count() for z in range(1 << n)]
            mean = sum(n*p for n, p in zip(values, probabilities))
            variance = sum(p*(n-mean)**2 for n, p in zip(values, probabilities))
            assert variance <= k*variance_sum
            checks += 1
    return checks


if __name__ == "__main__":
    print("One-coin comparisons, two-bit frames and remaining primary tests", equality_certificates(), flush=True)
    print("Fair words, circuit wires, ordinary and native clause scores", circuit_draws(), flush=True)
    print("Exact rational quantum variances", quantum_variances())
