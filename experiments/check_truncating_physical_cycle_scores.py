"""Check fixed-order field bounds and exact linked log coefficients against finite physical controls."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb
from types import SimpleNamespace

from check_fractional_matching_orientations import physical_fixture
from fields_at_a_given_spacer_order import color_series, normalize_log
from interior_selector_marginal import IDENTITY, mul
from second_order_spacer_fields import left_law
from truncating_physical_cycle_scores import (canonical_series, depth_for_log_error, field_certificate,
                                             marked_log_series, subsets, syndrome_score)
from xor_output_parity_path import ParityStage


BITS = (0, 1)


def cyclic_series():
    cases = 0
    for n in (4, 5, 6):
        ports = [frozenset(((v-1)%n, (v+1)%n)) for v in range(n)]
        for truths in product(BITS, repeat=n):
            @cache
            def activity(component):
                mat = IDENTITY
                for i, c in enumerate(truths):
                    q = left_law(c)
                    table = [[q[u]*(int(u == v) if c else F(1, 3)) if i in component else q[u]
                              for v in range(3)] for u in range(3)]
                    mat = mul(mat, table)
                return sum(mat[i][i] for i in range(3))
            d = 4
            linked = marked_log_series(ports, activity, d)
            assert linked == tuple(normalize_log(color_series(truths, d)))
            cases += d
    return cases


def physical_coefficients():
    body, _ = physical_fixture(1)
    full = induced = 0
    for z, b in product(BITS, repeat=2):
        stage = ParityStage(body.stage, {(0, 1): z}, 2)
        reference, series = syndrome_score(stage, b, 1)
        assert reference == stage.reference(b) and series[0] == 0
        gas = stage.gas(b)
        assert series[1] == sum(gas.activity(frozenset({v})) for v in gas.host)
        full += 1
        # Three consecutive native spacers in the same pinned-input gate group.
        host = frozenset({1, 2, 3})
        poly = [F(1), F(0), F(0), F(0)]
        weights = {s: gas.activity(s) for s in subsets(host) if s}
        for s, mass in weights.items():
            poly[len(s)] += mass
        actual = marked_log_series(gas.ports, weights.__getitem__, 3, host)
        assert actual == tuple(normalize_log(poly))
        induced += len(weights)
    return full, induced


def bounds():
    orders = []
    for r in (1, 2, 3, 5, 8, 12, 20):
        c = field_certificate(r, 190)
        assert c['certified']
        sig = c['signal']
        # Bound the coefficient-visible score perturbation far below the tied-center information price.
        assert c['selector_range']*32 < c['entropy']
        nbits = sig.denominator.bit_length()-sig.numerator.bit_length()
        orders.append((r, nbits))
    counts = 0
    for sites in (1, 5, 1000, 10**8):
        for eps in (F(1), F(1, 8), F(1, 999), F(1, 1 << 202)):
            r = depth_for_log_error(sites, eps)
            assert (sites+1) <= (1 << r)*eps
            assert r == 0 or (sites+1) > (1 << (r-1))*eps
            counts += 1
    return orders, counts


def canonical_ties():
    # All marks are isolated, so the component cap alone can retain a wrong total majority.
    n, spacers = 4, 3
    rate = F(1, 128)
    gas = SimpleNamespace(ports=[frozenset()]*(n+spacers), activity=lambda cell: rate**len(cell))
    checked = 0
    for d, phase in product(range(6), BITS):
        expected = [F(0)]*(d+1)
        for s, t in product(range(n+1), range(spacers+1)):
            if s+t <= d and (2*s < n or 2*s == n and phase == 0):
                expected[s+t] += comb(n, s)*comb(spacers, t)*rate**(s+t)
        assert canonical_series(gas, n, phase, d) == tuple(normalize_log(expected))
        checked += 1
    return checked


def hidden_centers():
    n = 9
    signs = (0, 1, 1, 0, 1, 0, 0, 1)
    centers = (1, 4, 7)
    supplied = list(product(BITS, repeat=len(centers)))
    # A deliberately nonuniform distribution on label words, independent of the hidden marking.
    proposals = [0]*len(supplied)
    expected = total = 0
    for word in product(BITS, repeat=n):
        good = [j for j, i in enumerate(centers) if (word[i-1]^signs[i-1]) != (word[i+1]^signs[i])]
        weight = 1+sum((j+3)*b for j, b in enumerate(word))%19
        total += weight
        if not good:
            continue
        cutoff = (2*len(good)+2)//3
        for k, hidden in enumerate(supplied):
            proposals[k] += weight*(sum(word[centers[j]] == hidden[j] for j in good) >= cutoff)
        expected += weight*(1 << (len(centers)-len(good)))*sum(comb(len(good), k) for k in range(cutoff, len(good)+1))
    assert sum(proposals) == expected and min(proposals)*len(supplied) <= expected
    return len(supplied), 1 << n, F(min(proposals), total)


if __name__ == "__main__":
    print("literal color coefficients recovered by connected-support enumeration", cyclic_series(), flush=True)
    print("complete physical singleton scores and literal three-spacer mark masses", physical_coefficients(), flush=True)
    print("true canonical tie and minority cutoffs", canonical_ties(), flush=True)
    print("retained orders and reciprocal field bit lengths, certified logarithmic depths", bounds(), flush=True)
    print("hidden masks, proposal orientations, least conditional-event mass", hidden_centers(), flush=True)
