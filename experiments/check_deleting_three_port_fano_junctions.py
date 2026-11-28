"""Rational certificates for three-port deletion and checks against the printed native rows."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, prod
from random import Random

from check_three_lead_native_fano_junctions import T, TRIPLES, atom, local_literal, printed_network
from check_two_contact_fano_sampling import factors, loss
from deleting_three_port_fano_junctions import (
    JunctionDeletion, cavity_odds, conditional_masses, exact_small_odds, pin_problem,
)
from gram_on_a_linear_nae_core import copy


def endpoint_profiles():
    profiles, raw = factors(T, 1)
    signed = profiles | {tuple((b, a) for a, b in rows) for rows in profiles}
    ordered = {tuple(sorted(rows)) for rows in signed}
    ordered.update((((0, 1), (0, 1)), ((1, 0), (1, 0))))
    return sorted(ordered), raw


def field_coefficients(m, n, k):
    """Integer A,B for the complete port table A+lambda B, up to a common scalar."""
    result = []
    for h in (0, 1):
        repeated = [[sum(m[a][x] * n[b][y] * (1 if x == y == h else 64)
                         for x, y in product((0, 1), repeat=2))
                     for b in (0, 1)] for a in (0, 1)]
        single = [sum(k[c][z] * (65 if h == z else 128) for z in (0, 1)) for c in (0, 1)]
        result.append(tuple(repeated[a][b] * single[c] for a, b, c in TRIPLES))
    return result


SCALE = 1 << 16


@lru_cache(maxsize=32768)
def dyadic_coefficient(a, b):
    """Integer upper bound, in units of 1/SCALE, for |sqrt(a/b)-1|/(sqrt(a/b)+1)."""
    root = isqrt(min(a, b) * SCALE ** 2 // max(a, b))
    return (SCALE * (SCALE - root) + SCALE + root - 1) // (SCALE + root)


def cell_bound(lo, hi):
    def influence(i, j, k, l):
        def coefficient(a, b):
            divisor = gcd(a, b)
            return dyadic_coefficient(a // divisor, b // divisor)
        return max(coefficient(lo[i]*lo[j], lo[k]*lo[l]),
                   coefficient(lo[i]*hi[j] + hi[i]*lo[j], lo[k]*hi[l] + hi[k]*lo[l]),
                   coefficient(hi[i]*hi[j], hi[k]*hi[l]))

    primary = max(influence(4+y, 2+z, y, 6+z) for y, z in product((0, 1), repeat=2))
    secondary = max(influence(4+i, i+1, i, 5+i) for i in (0, 2))
    within = min(influence(i, i+3, i+1, i+2) for i in (0, 4))
    return primary * (SCALE + 2*within) + secondary * SCALE


def field_certificate():
    profiles, raw = endpoint_profiles()
    accepted = deepest = max_certified = 0
    for m, n, k in product(profiles, repeat=3):
        base, slope = field_coefficients(m, n, k)
        end = tuple(a + b for a, b in zip(base, slope))
        # A repeated root uses the other repeated endpoint first. A single root can use either.
        for order in ((0, 1, 2), (2, 0, 1)):
            idx = [4*x[order.index(0)] + 2*x[order.index(1)] + x[order.index(2)] for x in TRIPLES]
            stack = [(tuple(base[i] for i in idx), tuple(end[i] for i in idx), 0)]
            while stack:
                lo, hi, depth = stack.pop()
                bound = cell_bound(lo, hi)
                if 25 * bound < 12 * SCALE ** 2:
                    max_certified = max(max_certified, bound)
                    deepest = max(deepest, depth)
                    accepted += 1
                else:
                    assert depth < 20, (m, n, k, order, depth)
                    mid = tuple(a + b for a, b in zip(lo, hi))
                    stack.append((mid, tuple(2*b for b in hi), depth + 1))
                    stack.append((tuple(2*a for a in lo), mid, depth + 1))
    return raw, len(profiles), accepted, deepest, F(max_certified, SCALE ** 2)


def literal_fields():
    checks = 0
    for exterior in product((0, 1), repeat=4):
        for q, r in product((0, 1), repeat=2):
            d = loss(1, q, r, exterior) - loss(0, q, r, exterior)
            assert d == sum(exterior) - 2
            checks += 1
    return checks


def correlated_children():
    count = 0
    profiles, _ = endpoint_profiles()
    for i in range(0, len(profiles), 2):
        a, b = field_coefficients(profiles[i], profiles[-1-i], profiles[(i+7) % len(profiles)])
        values = [F(x)+T*y for x, y in zip(a, b)]
        for w in ((1, 3, 7, 2), (11, 1, 2, 19), (1, 1, 1, 1)):
            for ref in (0, 1):
                unary = values[4*ref+1]/values[4*ref]
                tilted = [w[j] * (unary if j % 2 else 1) for j in range(4)]
                x_odds = sum(tilted[2:])/sum(tilted[:2])
                y_odds = [tilted[j+1]/tilted[j] for j in (0, 2)]
                zero, one = conditional_masses(values, unary, x_odds, y_odds)
                direct = [sum(w[j]*values[4*h+j] for j in range(4)) for h in (0, 1)]
                assert one/zero == direct[1]/direct[0]
                count += 1
    return count


def balanced_reuse():
    _, balanced = printed_network(8)
    odds_factor = F(2113413120, 274946068609)
    checked = 0

    def cubic(f):
        even = prod(w for x, w in f.table.items() if sum(x) % 2 == 0)
        odd = prod(w for x, w in f.table.items() if sum(x) % 2 == 1)
        return even / odd

    for ones in (1, 3):
        _, actual = printed_network(8, junction_ones=(ones,) * 8)
        bounds = []
        for old, new in zip(balanced.junctions, actual.junctions):
            assert old.star.scope == new.star.scope and old.ports == new.ports
            if ones == 1:
                assert F(59, 50) < cubic(new) < F(119, 100)
                assert F(53, 50) < cubic(old) < F(107, 100)
                assert cubic(new) / cubic(old) > F(11, 10)
            for word in old.boundaries:
                old_weights = old.star.port_weights(old.star.keys(word))
                new_weights = new.star.port_weights(new.star.keys(word))
                d = old_weights[1] / old_weights[0]
                lam = new_weights[1] / (new_weights[0] * d)
                assert lam in (T, 1/T)
                excess = sum(p**2/q for p, q in zip(new_weights, old_weights))
                excess *= sum(old_weights) / sum(new_weights)**2
                assert excess == 1 + d * (1-lam)**2 / (1+lam*d)**2
                bounds.append(excess-1)
                checked += 1
        assert min(bounds) == odds_factor
    assert 2542 < (1+odds_factor)**1024 < 2543
    return checked


def network_checks():
    rng = Random(703)
    hidden = odds = words = completions = enclosures = 0
    for n, signed, hetero, pin, ones in (
        (4, False, False, False, (3, 1, 2, 3)), (4, True, True, True, (0, 3, 4, 1)),
        (7, True, True, False, (1, 3, 4, 2, 1, 0, 3)),
    ):
        rows, law = printed_network(n, signed, hetero, pin, ones)
        if n == 4:
            hidden += sum(local_literal(rows, law, f) for f in law.junctions)
        target = {bits: law.weight(dict(zip(law.ports, bits)))
                  for bits in product((0, 1), repeat=n)}
        for pins in ({}, {law.ports[1]: 1}):
            deletion = JunctionDeletion(law, pins)
            assert deletion.rate < F(24, 25)
            allowed = {bits: w for bits, w in target.items()
                       if all(bits[law.ports.index(v)] == b for v, b in pins.items())}
            total = sum(allowed.values())
            eps = F(1, 32)
            estimate = law.deterministic_partition(eps, pins)
            assert (1-eps)*total <= estimate <= (1+eps)*total
            enclosures += 1
            for j, v in enumerate(deletion.initial):
                f, g = deletion.initial, deletion.factors
                for earlier in tuple(deletion.initial)[:j]:
                    f, g = pin_problem(earlier, rng.randrange(2), f, g)
                direct = exact_small_odds(v, f, g)
                assert cavity_odds(v, f, g, n) == direct
                odds += 1
            for bits, w in allowed.items():
                complete = dict(zip(law.ports, bits))
                if n <= 4 or bits[0:4] == (0,)*4:
                    recovered, q = deletion.word_probability(n, complete)
                    assert recovered == complete and q == w/total
                    words += 1
            for _ in range(2):
                full = deletion.sample(rng)
                assert pins.items() <= full.items()
                atom(rows, law, full)
                completions += 1
    return hidden, odds, words, completions, enclosures


def noncontracting_heat_bath():
    n = 7
    edges = []
    for i in range(n):
        slots = (4, 5, 4) if i == n-3 else (4, 4, 5)
        for j, offset in enumerate((0, 1, 3)):
            edges.append(((n+i, slots[j]), ((i+offset) % n, 4+j), 1 if slots[j] == 4 else -1))
    rows, law = printed_network(n, links=edges, body_changes={copy(4, 0): 0}, junction_ones=(1,)*n)
    center = copy(1, 0)
    row_sum = sum(law.influences[center].values())
    assert F(14013, 10000) < row_sum < F(14014, 10000)
    assert JunctionDeletion(law).rate < F(24, 25)
    for pins in ({}, {center: 1}):
        word = law.sample(Random(271), pins)
        assert pins.items() <= word.items()
        atom(rows, law, word)
    return len(rows), len(law.influences[center]), row_sum


if __name__ == "__main__":
    raw, profiles, cells, depth, bound = field_certificate()
    print(f"{raw} native endpoint pin profiles, {profiles} canonical matrices, {cells} rational field intervals, depth {depth}, maximum certificate {bound}", flush=True)
    print("Native private fields and correlated two-child identities", literal_fields(), correlated_children(), flush=True)
    print("Hidden assignments, deletion odds, exact prefix words, full draws and deterministic counts", network_checks(), flush=True)
    print("Balanced and imbalanced full-wire conditional moments", balanced_reuse(), flush=True)
    native, neighbors, row_sum = noncontracting_heat_bath()
    print(f"{native} native rows, {neighbors} neighbors, heat-bath influence sum {float(row_sum):.8f}, two exact fallback draws")
