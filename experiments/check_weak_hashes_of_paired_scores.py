"""Finite controls for exposed zeros, hidden magnitudes, and prime-field soft list recovery."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
from random import Random

from average_and_pointwise_projective_support import registered_prime
from check_one_random_hash_of_a_paired_score import FixedDraw
from check_random_scores_on_paired_permanent_prints import direct_path
from counting_witnesses_from_prime_field_scores import _value
from one_random_hash_of_a_paired_score import anchor_tournament, exterior_factor, walsh_sample
from pinned_gate_sign_cnf import zero_pad_rows
from prime_field_curve_lists import curve_list
from random_scores_on_paired_permanent_prints import fixed_panel_core
from signed_exact_cover_component_prints import packet
from weak_hashes_of_paired_scores import (
    FIELD_BUDGET, first_dilution, interpolation_terms, inverse_dyadic_excess,
    physical_multiplicities, soft_curve_list, visible_predictor, walsh_multiplicities, weak_hash_schedule,
)


def character(h, label):
    return (h & label).bit_count() % 2


def directions(p):
    return [(1, x) for x in range(p)]+[(0, 1)]


def exact_one(points, p):
    a, b, c = points
    return (a[1]*b[0]*c[0]+a[0]*b[1]*c[0]+a[0]*b[0]*c[1]) % p


def known_zeros():
    p = 3
    event = Counter()
    for suffix in product(directions(p), repeat=7):
        outer = exterior_factor(p, suffix, 1)
        assert outer == suffix[0][0]*direct_path(p, suffix[1:]) % p
        event[outer == 0] += 1
    e = Fraction(event[True], event.total())
    lower = 1-Fraction(p, p+1)**4 * (1-Fraction(2, (p+1)**3))
    assert lower <= e < 1
    for guard, frozen, path in product(directions(p), directions(p), product(directions(p), repeat=3)):
        full = [guard, frozen, *path, *((1, 0),)*3]
        outer = frozen[0]*direct_path(p, full[2:]) % p
        label = guard[0]*outer % p
        for use_guess, choices in ((False, 2), (True, p)):
            matches = 0
            for coin in range(choices):
                predict = visible_predictor(1, 2, FixedDraw(coin), (0,), use_guess)
                matches += sum(predict(p, (), full, h) == character(h, label) for h in range(4))
            expected = 1 if not guard[0]*outer else Fraction(1, 2)+Fraction(int(use_guess), 2*p)
            assert Fraction(matches, 4*choices) == expected
    guards = []
    for side in (2, 3, 5):
        core, m, reps = fixed_panel_core(side)
        clauses = set(core)
        for j in range(m//2+1, m+1, 3):
            assert set(zero_pad_rows((j, j+1, j+2))) <= clauses
        assert max(reps[0]) <= m//2 and len(set(reps[0])) == side**2
        guards.append((side, m, m//2))
    return str(e), str(lower), guards


def hidden_read_bound():
    """Optimize every conditional reply by direct grouping of two adaptive missing-site transcripts."""
    observations = []
    for p in (7, 19, 31):
        vals = directions(p)
        h_count = 1 << (p-1).bit_length()
        masks = [(a, b, c, exact_one((a, b, c), p)) for a, b, c in product(vals, repeat=3)]
        hits = 0
        for h in range(h_count):
            groups = {}
            for a, b, c, label in masks:
                # Read the first magnitude; its parity and h choose which remaining site to hide.
                second, hidden = (b, c) if (a[1]+h) % 2 else (c, b)
                flag = 0 if hidden == (1, 0) else 1 if hidden == (0, 1) else 2
                key = a, second, flag
                votes = groups.setdefault(key, [0, 0])
                votes[character(h, label)] += 1
            hits += sum(max(votes) for votes in groups.values())
        accuracy = Fraction(hits, h_count*len(masks))
        prior = sum(abs(sum(1-2*character(h, y) for y in range(p))) for h in range(h_count))
        assert prior <= h_count*p.bit_count()
        excess = Fraction(p.bit_count()+2, 2*p)+Fraction(2*(3+1), 2*(p+1))
        assert Fraction(1, 2) < accuracy <= Fraction(1, 2)+excess
        observations.append((p, str(accuracy)))
    return observations


def checked_list(samples, degree, p, width):
    cost = sum(k*(k+1)//2 for _, labels in samples for k in labels.values())
    bound, terms = interpolation_terms(cost, degree, width)
    assert len(terms) > cost
    actual = soft_curve_list(samples, degree, p, width)
    expected = sorted(g for g in product(range(p), repeat=degree+1)
                      if sum(labels.get(_value(g, t, p), 0) for t, labels in samples) > bound)
    assert actual == expected
    return bound, actual


def soft_lists():
    for table in range(256):
        weights = walsh_multiplicities(5, lambda h: table >> h & 1, 3, 16)
        direct = {}
        for y in range(5):
            score = sum(1-2*((table >> h & 1) ^ character(h, y)) for h in range(8))
            if score > 0:
                direct[3*y % 5] = 2*score
        assert weights == direct and sum(k*k for k in weights.values()) <= 16**2
    rng = Random(202133)
    for p, degree in ((3, 0), (3, 1), (5, 2), (7, 1)):
        for _ in range(5):
            samples = [(t, {y: rng.randrange(5 if p == 3 else 3) for y in range(p)}) for t in range(p)]
            checked_list(samples, degree, p, 6)
    p = 17
    soft, hard = [], []
    rng = Random(63)
    for t in range(1, p):
        def reply(h):
            return character(h, t if h & 16 == 0 else t ^ 1)
        soft.append((t, walsh_multiplicities(p, reply, 1, 4)))
        hard.append((t, walsh_sample(p, reply, rng)))
    bound, found = checked_list(soft, 1, p, 8)
    hits = sum(t == y for t, y in hard)
    hard_bound = (p-1)//(isqrt(p-1)+1)+isqrt(p-1)
    assert (0, 1) in found and hits <= hard_bound and (0, 1) not in curve_list(hard, 1, p)
    return 20, (bound, sum(w[t] for t, w in soft)), (hard_bound, hits)


def finite_selection():
    p, rng, calls = 37, Random(607), [0, 0]
    def receive(x):
        a, b = x[0], sum(x) % p
        switch = 32 if a ^ b != 32 else 16
        def reply(h):
            calls[0] += 1
            return character(h, b if h & switch else a)
        return walsh_multiplicities(p, reply, 1, 2)

    def verifies(bits):
        calls[1] += 1
        return bits == (0,)

    answer = anchor_tournament((5, 14), p, receive, verifies, rng, 1,
                               lambda samples, d, prime: soft_curve_list(samples, d, prime, 6))
    assert answer == 5 and calls[1] > 0
    return p, answer, *calls


def physical_queries():
    rng = Random(20567)
    core, m, triples = packet((1, 2, 3), (1,)), 3, 1
    sites = m+3*triples
    p, total = registered_prime(sites), (sites+16)**3
    state = {"points": None, "label": None, "hashes": 0}

    def predict(prime, rows, points, h):
        if points is not state["points"]:
            assert prime == p and len(points) == total and tuple(rows[:len(core)]) == tuple(core)
            num = exact_one(points[:m], p)*direct_path(p, points[sites:])
            for a, _ in points[m:sites]:
                num *= a
            state["points"], state["label"] = points, num % p
        state["hashes"] += 1
        z = state["label"]
        return character(h, z ^ int(bool(h & 512)))

    receive = physical_multiplicities(core, m, triples, predict, rng, 4)
    assert receive((1, 4, 0, 0, 0, 5)) == {0: 4} and state["hashes"] == 0
    erased = physical_multiplicities(core, m, triples, predict, FixedDraw(p), 4)
    assert erased((1, 2, 1, 3, 1, 4)) == {} and state["hashes"] == 0
    tests = [(0, 2, 1, 1, 1, 3), (1, 1, 1, 1, 1, p-2)]
    tests += [tuple(rng.randrange(1, p) for _ in range(2*m)) for _ in range(30)]
    live = 0
    for raw in tests:
        label = exact_one(list(zip(raw[::2], raw[1::2], strict=True)), p)
        scores = receive(raw)
        if scores:
            live += 1
            assert scores[label] == 2 and sum(v*v for v in scores.values()) <= 16
    assert live >= 28 and state["hashes"] == 1024*live
    return total, p, live, state["hashes"]


def schedules():
    c = Fraction(1, 4)
    scales = []
    for m in (1, 3, 1512):
        for alpha in (0, Fraction(1, 24), Fraction(1, 12), Fraction(1, 7)):
            start = first_dilution(m, alpha, c)
            roots = [m+16+3*(start+bump) for bump in (0, 1, start+5, 10*start+23)]
            for root in roots:
                inverse = inverse_dyadic_excess(root, alpha, c)
                assert 32*root >= FIELD_BUDGET*(m+1)*inverse**2
            scales.append((m, str(alpha), roots[0].bit_length()))
    registered = list(weak_hash_schedule(1, 70, Fraction(1, 24), c))
    assert len(registered) >= 2 and len({p for _, p in registered}) == len(registered)
    for q, p in registered:
        root = 17+3*q
        assert p == registered_prime(root-16)
        assert p-1 >= 2*FIELD_BUDGET*inverse_dyadic_excess(root, Fraction(1, 24), c)**2
    try:
        first_dilution(10, Fraction(1, 6), c)
    except ValueError:
        pass
    else:
        raise AssertionError("endpoint would not fund the required field size")
    return scales, registered


if __name__ == "__main__":
    print("Visible zeros, disjoint lower bound, and original fixed guards", known_zeros(), flush=True)
    print("Optimal bit with an adaptively hidden magnitude", hidden_read_bound(), flush=True)
    print("Hasse lists, soft score versus cutoff, sampled hits versus cutoff", soft_lists(), flush=True)
    print("Registered masks, field, live draws and binary calls", physical_queries(), flush=True)
    print("Physical schedule and distinct actual primes", schedules(), flush=True)
    print("All-label soft tournament, answer, hash calls and verified leaves", finite_selection(), flush=True)
