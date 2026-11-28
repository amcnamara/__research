"""Calibration transfers and the first physical edge with a finite matching penalty."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random

from check_affine_xor_path_evidence import direct_loss, encode, evidence_rows, satisfies
from check_two_layers_of_path_observations import equal, layers_for_rows, lift


def calibration_scopes():
    """Return the distinct c-copy indices in each hard local check and boundary."""
    used = Counter()

    def take(label):
        index = 3*(label-1) + used[label]
        used[label] += 1
        return index

    checks = []
    for labels in ((3, 5, 6), (1, 6, 7), (2, 5, 7), (4, 3, 7)):
        checks.append((tuple(take(i) for i in labels), 1))
    for labels in ((1, 2), (2, 4)):
        checks.append((tuple(take(i) for i in labels), 0))
    incoming, outgoing = take(1), take(4)
    for label in (3, 5, 6):
        checks.append(((take(label),), None))
    assert all(used[i] == 3 for i in range(1, 8))
    return checks, incoming, outgoing


def allowed(checks):
    words = [0]
    for sites, rhs in checks:
        choices = [sum(b << i for i, b in zip(sites, bits))
                   for bits in product(range(2), repeat=len(sites))
                   if rhs is None or sum(bits) % 2 == rhs]
        words = [parent | value for parent in words for value in choices]
    return words


def histograms():
    checks, inp, out = calibration_scopes()
    words = allowed(checks + [((inp,), None), ((out,), None)])
    result = defaultdict(Counter)
    flat = {(v, a, b): result[a, b, v & 1]
            for v in range(128) for a, b in product(range(2), repeat=2)}
    options = [((c >> inp) & 1, (c >> out) & 1, c.bit_count(), c) for c in words]
    for v in range(128):
        triple = sum(7 << (3*j) for j in range(7) if v & (1 << j))
        v_ones = triple.bit_count()
        for a, b, c_ones, c in options:
            flat[v, a, b][v_ones+c_ones, (triple ^ c).bit_count()] += 1
    return result


def total(hist, q, penalty):
    qpow = [q.numerator**j * q.denominator**(42-j) for j in range(43)]
    penalty_pow = [penalty.numerator**j * penalty.denominator**(21-j) for j in range(22)]
    return sum(count * qpow[j] * penalty_pow[d] for (j, d), count in hist.items())


def direct_table(a, b, first, q, penalty):
    checks, inp, out = calibration_scopes()
    checks += [((inp,), a), ((out,), b)]
    answer = 0
    for bits in product(range(2), repeat=7):
        if bits[0] != first:
            continue
        value = q.numerator**(3*sum(bits)) * q.denominator**(21-3*sum(bits))
        for sites, rhs in checks:
            subtotal = 0
            for c in product(range(2), repeat=len(sites)):
                if rhs is not None and sum(c) % 2 != rhs:
                    continue
                term = 1
                for site, bit in zip(sites, c):
                    term *= q.numerator if bit else q.denominator
                    term *= penalty.numerator if bits[site//3] != bit else penalty.denominator
                subtotal += term
            value *= subtotal
        answer += value
    return answer


def front(hist):
    return [min((j for j, cost in hist if cost <= d), default=99) for d in range(22)]


def boundary_read(hist, q, penalty, length, right):
    weights = {key: total(table, q, penalty) for key, table in hist.items()}
    records = []
    for first in range(2):
        row = [sum(weights[a, b, first] for a in range(2)) for b in range(2)]
        for _ in range(1, length):
            row = [sum(row[a]*weights[a, b, x] for a, x in product(range(2), repeat=2))
                   for b in range(2)]
        records.append(row[right])
    return F(records[1], sum(records))


def local_controls():
    hist = histograms()
    items = sum(sum(h.values()) for h in hist.values())
    assert items == 2**22
    first = {(x, b): hist[0, b, x] + hist[1, b, x] for x, b in product(range(2), repeat=2)}
    interior = {(a, b): hist[a, b, 0] + hist[a, b, 1] for a, b in product(range(2), repeat=2)}
    good = [18, 7, 7, 7] + [4]*18
    assert front(first[0, 0]) == front(interior[0, 0]) == good
    for h in (first[1, 0], first[1, 1], interior[1, 0], interior[1, 1]):
        assert all(x > y for x, y in zip(front(h), good))
    assert interior[0, 1][19, 1] >= 1
    calls = 0
    for q, penalty in ((F(1, 3), F(2, 5)), (F(2, 31), F(1, 33)),
                       (F(1, 1024), F(1, 1024**32)), (F(1, 2**89), F(1, 2**65))):
        for key, table in hist.items():
            assert total(table, q, penalty) == direct_table(*key, q, penalty)
            calls += 1

    q, penalty = F(1, 1024), F(1, 1024**32)
    short = boundary_read(hist, q, penalty, 1, 1)
    ends = [boundary_read(hist, q, penalty, 4, b) for b in range(2)]
    assert short > F(99, 100) and all(0 < p < F(1, 10**90) for p in ends)
    assert F(16, 15)*(120*F(1, 2**96) + F(1008, 700*1024)) < F(1, 500)
    assert F(42, 500) < F(1, 2)
    return items, calls, [float(p) for p in ends]


def sources(groups, no):
    """All eight corners on neighboring triples, with the zero corner removed on YES."""
    clauses = []
    for i in range(groups):
        sites = (i+1, i+2, groups+2+i)
        for corner in range(8):
            mask = corner if no or corner else 1
            clauses.append(tuple(-v if mask & (1 << j) else v for j, v in enumerate(sites)))
    return clauses


def wall_controls():
    rng = Random(73421)
    count = 0
    for r in (1, 2, 3, 8):
        for no in (False, True):
            g, m = 4*r, 32*r
            old = sources(g, no)
            old_vars = sorted({abs(v) for row in old for v in row})
            assert max(Counter(abs(v) for row in old for v in row).values()) <= 16
            switch = max(old_vars) + 1
            cal = [(switch,)*3]*r
            guards = []
            for j, (a, b, c) in enumerate(old):
                z = switch+1+j
                guards.extend(((-switch, a, z), (-z, b, c)))
            full = cal+guards
            triples, checks, matching = layers_for_rows(7*len(full), evidence_rows(full))
            for trial in range(7):
                assignment = {i: rng.randrange(2) if trial else 0 for i in old_vars}
                cost = direct_loss(old, assignment)
                if no:
                    assert cost == g
                elif not trial:
                    assert cost == 0
                assignment[switch] = 0
                assignment.update({switch+1+j: 0 for j in range(m)})
                hard = lift(encode(full, assignment))
                assert satisfies(checks, hard) and equal(hard, triples) and equal(hard, matching)
                assert hard.bit_count() == 18*len(full)+24*r and hard & 1
                local = lift(encode(cal, {switch: 1}))
                patch = (hard >> (42*r) << (42*r)) | local
                broken = [mask for mask, rhs in checks if (mask & patch).bit_count() % 2 != rhs]
                assert len(broken) == 1
                boundary = broken[0] & ((1 << (42*r))-1)
                assert boundary.bit_count() == 1 and not (patch & boundary)
                patch ^= boundary
                assert not (patch & 1) and patch.bit_count() == 18*len(full)+1
                assert satisfies(checks, patch) and equal(patch, triples)
                assert sum(not equal(patch, [mask]) for mask in matching) == 1
                count += 1
    return count


if __name__ == "__main__":
    n, tables, probabilities = local_controls()
    print(f"{n} literal calibration fillings; {tables} exact table sums against independent factorizations.")
    print("Four-cell first-one probabilities at fixed right bits:", *probabilities)
    print(f"{wall_controls()} single-wall words on connected divisible YES and NO fixtures.")
