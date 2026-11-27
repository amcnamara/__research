"""Pinned 6/5 conflict solver and exhaustive GF(8) exclusion-budget controls."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, product
from random import Random

from coded_tangent_readout import interpolate, prefix_roots
from learning_guard_clauses_from_raw_implications import binary, bit, raw_loss
from list_decoding_excluded_guard_buckets import field_values, fibres
from q_horn_guard_conflicts_and_rooted_right_components import (
    cycle_compile, dual_certificate, small_sets, smt_sum, strict_model, z3_query,
)
from three_hole_augmentations import two_sat


def as_word(sites):
    return sum(1 << (i-1) for i in sites)


def pinned_solve(blocks, n, pins, seeds=()):
    """Always retain pinned rows. Conflict supports and LP coordinates are free guards."""
    known = list(seeds)
    counts = Counter(g for g, *_ in blocks if g not in pins)
    frozen = [row for row in blocks if row[0] in pins]
    epoch_kept = []
    nright = max(abs(l) for row in blocks for l in row[2:])
    pin_word = as_word(i for i, value in pins.items() if value)
    endpoints = [(g, v) for g, v in pins.items()]

    def query(word, subset):
        assert all(bit(word, g) == v for g, v in endpoints)
        selected = subset | pins.keys()
        assert all(row[0] in selected for row in frozen)
        _, pairs = binary(blocks, word, selected)
        return two_sat(nright, pairs)

    while True:
        weights = strict_model(n, small_sets(known))
        if weights is None:
            support, score = dual_certificate(n, known)
            assert support <= len(counts)+1
            return 'dual', (known, score), epoch_kept
        high = {i for i in counts if abs(weights[i-1]-Fraction(1,2)) >= Fraction(1,10)}
        low = counts.keys()-high
        horn = sum(counts[i] for i in high) >= sum(counts[i] for i in low)
        kept = high if horn else low
        epoch_kept.append(len(frozen) + sum(counts[i] for i in kept))
        heads, binaries = set(), set()
        while True:
            if horn:
                true_guards = {i for i in kept if (i in heads if weights[i-1] >= Fraction(3,5)
                                                   else -i not in heads)}
            else:
                model = two_sat(n, binaries)
                if model is None:
                    return 'refute', None, epoch_kept
                true_guards = model & kept
            guards = pin_word | as_word(true_guards)
            model = query(guards, kept)
            if model is not None:
                rights = as_word(model)
                assert raw_loss(frozen, guards, rights) == 0
                for i in counts.keys()-kept:
                    rows = [r for r in blocks if r[0] == i]
                    flip = guards ^ as_word([i])
                    if raw_loss(rows, flip, rights) < raw_loss(rows, guards, rights):
                        guards = flip
                return 'word', (guards, rights), epoch_kept
            conflict = set(kept)
            for i in sorted(kept):
                if query(guards, conflict-{i}) is None:
                    conflict.remove(i)
            clause = tuple(-i if bit(guards, i) else i for i in sorted(conflict))
            heavy = [l for l in clause if (weights[l-1] if l > 0 else 1-weights[-l-1])
                     >= Fraction(3,5)]
            if (horn and len(heavy) > 1) or (not horn and len(clause) > 2):
                assert set(small_sets([clause]))-set(small_sets(known))
                known.append(clause)
                break
            if horn and heavy:
                assert heavy[0] not in heads
                heads.add(heavy[0])
            elif horn or not clause:
                return 'refute', None, epoch_kept
            else:
                pair = clause if len(clause) == 2 else (clause[0], clause[0])
                assert pair not in binaries
                binaries.add(pair)


def brute_right_oracle(blocks):
    """Enumerate all right words on each connected component, directly on raw rows."""
    incident = defaultdict(set)
    for _, _, x, y in blocks:
        incident[abs(x)].add(abs(y))
        incident[abs(y)].add(abs(x))
    pending = set(incident)
    components = []
    while pending:
        todo = [pending.pop()]
        sites = set(todo)
        while todo:
            new = pending & incident[todo.pop()]
            pending -= new
            sites |= new
            todo.extend(new)
        ordered = sorted(sites)
        rows = [row for row in blocks if abs(row[2]) in sites]
        models = [as_word(x for j, x in enumerate(ordered) if bits >> j & 1)
                  for bits in range(1 << len(ordered))]
        components.append((rows, models))

    def feasible(partial):
        word = as_word(i for i, b in partial.items() if b)
        return all(any(raw_loss([r for r in rows if r[0] in partial], word, right) == 0
                       for right in models) for rows, models in components)
    return feasible


def verify_dual(clauses, pins, free, feasible):
    """Check minimality by direct raw truth tables and the dual by all orientations."""
    for clause in clauses:
        false = {abs(l): int(l < 0) for l in clause}
        assert not pins.keys() & false.keys() and not feasible(pins | false)
        for i in false:
            assert feasible(pins | {j:v for j,v in false.items() if j != i})
    names = [f'p{j}' for j in range(len(clauses))]
    lines = [statement for p in names for statement in
             (f'(declare-const {p} Real)', f'(assert (>= {p} 0))')]
    lines.append(f'(assert (= {smt_sum(names)} 1))')
    rows = []
    for values in product((0, 1), repeat=len(free)):
        orientation = dict(zip(free, values))
        counts = [sum(orientation[abs(l)] == (l > 0) for l in c) for c in clauses]
        rows.append(counts)
        cost = smt_sum(f'(* {k} {p})' for p,k in zip(names,counts))
        lines.append(f'(assert (>= (* 5 {cost}) 6))')
    law = z3_query(lines, names)
    assert law and sum(law.values()) == 1 and min(law.values()) >= 0
    return min(sum(law[p]*k for p,k in zip(names,counts)) for counts in rows)


def solver_controls():
    path = [(1,3,5), (-2,-4,-6), (-1,2,7), (-3,4,8), (-5,6,7)]
    rng = Random(58576)
    unseeded = list(product((-1,1),(-2,2),(-3,3)))[:-1] + [(4,5)]
    families = [(8, path), (8, path+[(7,8)]), (5, unseeded)]
    for _ in range(6):
        clauses = [tuple(i*rng.choice((1,-1)) for i in sorted(rng.sample(range(1,7),3)))
                   for _ in range(13)]
        families.append((6, clauses))
    counters = Counter()
    epochs = 0
    for index, (n, clauses) in enumerate(families):
        blocks = cycle_compile(clauses)
        feasible = brute_right_oracle(blocks)
        for values in product((0,1), repeat=2):
            pins = dict(zip((n-1,n), values))
            ordinary = [()]
            if index == 0 and not any(values):
                ordinary.append([(1,3,5),(-2,-4,-6),(-1,2),(-3,4),(-5,6)])
            frozen = [r for r in blocks if r[0] in pins]
            free = list(range(1, n-1))
            for seeds in ordinary:
                kind, payload, kept = pinned_solve(blocks, n, pins, seeds)
                assert all(2*(k-len(frozen)) >= len(blocks)-len(frozen) for k in kept)
                epochs += len(kept)
                if kind == 'word':
                    guards, rights = payload
                    assert all(bit(guards,i) == b for i,b in pins.items())
                    assert raw_loss(frozen,guards,rights) == 0
                    assert 4*raw_loss(blocks,guards,rights) <= len(blocks)-len(frozen)
                elif kind == 'refute':
                    assert not any(feasible(pins | dict(zip(free,w)))
                                   for w in product((0,1),repeat=len(free)))
                else:
                    family, score = payload
                    assert verify_dual(family, pins, free, feasible) >= Fraction(6,5)
                    assert score >= Fraction(6,5)
                if index == 2:
                    assert kind == ('dual' if any(values) else 'refute')
                counters[kind] += 1
    assert all(counters[k] for k in ('dual','word','refute'))
    return counters, epochs


def budget_controls():
    q = 8
    checked = 0
    for Q in (2,4,8):
        buckets = fibres(Q)
        maxima = defaultdict(lambda: [0,0])
        for mask in range(1,1 << q):
            size = mask.bit_count()
            holes = [sum(not (mask & b) for b in row) for row in buckets]
            positions = sum(k > 0 for k in holes)
            all_buckets = sum(holes)
            assert all_buckets*size <= (Q-1)**2*(q-size)
            # Every sound selection of refutations is a subset of these missing buckets.
            maxima[size][0] = max(maxima[size][0], positions)
            maxima[size][1] = max(maxima[size][1], all_buckets)
        # Addresses can make independent extremal choices. Histograms cover all
        # eight-address tables, up to permutation and the extremal local bound.
        for sizes in combinations_with_replacement(range(1,q+1),q):
            S = sum(Fraction(1,l) for l in sizes)
            positions = sum(maxima[l][0] for l in sizes)
            missing = sum(maxima[l][1] for l in sizes)
            assert positions <= missing <= q*(Q-1)**2*(S-1)
            for d in range(2,q+1):
                if S <= d-1:
                    budget = q*(Q-1)**2*(d-2)
                    assert q*(q-1)-positions >= q*(q-1)-budget
                    assert q*(q-1)*Q-missing >= q*(q-1)*Q-budget
            checked += 1
    return checked


def decoder_control():
    q, Q, d = 8,4,3
    target = (5,3,6)
    values = field_values(target)
    buckets = fibres(Q)
    for singletons in (0, 6):
        allowed = []
        missing = positions = 0
        for z,t in enumerate(values):
            mask = 1 << t if z < singletons else (1 << q)-1
            refuted = [[b for b in row if not (b & mask)] for row in buckets]
            missing += sum(map(len,refuted))
            positions += sum(bool(r) for r in refuted)
            survivors = [u for u in range(q) if all(not (b >> u & 1) for row in refuted for b in row)]
            assert t in survivors
            allowed.append(survivors)
        S = sum(Fraction(1,len(row)) for row in allowed)
        if S <= d-1:
            assert positions == missing == 0
            continue
        points = {(z,u): 8//len(row) for z,row in enumerate(allowed) for u in row}
        poly, degree, *_ = interpolate(points,d)
        roots, _ = prefix_roots(poly,d)
        consistent = {w for w in product(range(q), repeat=d)
                      if all(u in row for row,u in zip(allowed,field_values(w)))}
        assert sum(points[z,u] for z,u in enumerate(values)) > degree
        assert consistent == {target} and consistent <= roots
        assert (positions,missing) == (6*7,6*7*3)
    return q**d


if __name__ == '__main__':
    outcomes, epochs = solver_controls()
    print(f'Pinned solver: {dict(outcomes)}, {epochs} checked epochs; two assigned guards per query.')
    print(f'GF(8): {budget_controls():,} address-size histograms across three widths; '
          f'outer interpolation compared to {decoder_control()} degree-<3 polynomials.')
