"""Check Walsh ambiguity, odd-field curve lists and uniform selection by the actual verifier."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from random import Random

from average_and_pointwise_projective_support import registered_prime
from check_random_scores_on_paired_permanent_prints import direct_path
from counting_witnesses_from_prime_field_scores import _value
from one_random_hash_of_a_paired_score import (
    anchor_tournament, hash_schedule, physical_receiver, select_by_pins, walsh_sample,
)
from prime_field_curve_lists import anchored_labels, curve_list
from signed_exact_cover_component_prints import packet


class FixedDraw:
    def __init__(self, value):
        self.value = value

    def randrange(self, size):
        assert 0 <= self.value < size
        return self.value


def walsh_controls():
    p, size = 5, 8
    for table in range(256):
        def reply(h):
            return (table >> h) & 1
        expected = Counter()
        for label in range(size):
            correlation = sum(1 if (h & label).bit_count() % 2 == reply(h) else -1 for h in range(size))
            expected[label if label < p else 0] += correlation**2
        observed = Counter(walsh_sample(p, reply, FixedDraw(j)) for j in range(size**2))
        assert expected == observed
    p, size = 17, 32

    def ambiguous(h):
        return (h & (5 if h & 16 == 0 else 11)).bit_count() % 2
    agreement = [Fraction(sum(ambiguous(h) == (h & a).bit_count() % 2 for h in range(size)), size)
                 for a in (5, 11)]
    assert agreement == [Fraction(3, 4)]*2
    hist = Counter(walsh_sample(p, ambiguous, FixedDraw(j)) for j in range(size**2))
    assert hist[5] == hist[11] == size**2//4
    return 256, str(agreement[0]), str(Fraction(hist[5], size**2))


def curve_controls(rng):
    sizes = []
    for p, degree in ((7, 1), (11, 2), (17, 1), (43, 2)):
        left = tuple([1, 1, 1][:degree+1])
        right = tuple([3, p-1, 2][:degree+1])
        samples = [(x, _value(left if x % 2 else right, x, p)) for x in range(1, p)]
        found = set(curve_list(samples, degree, p))
        width = min(64, max(1, int(((p-1)//degree)**0.5)))
        limit = (p-1)//(width+1)+width*degree
        if p < 43:
            brute = {g for g in product(range(p), repeat=degree+1)
                     if sum(_value(g, x, p) == y for x, y in samples) > limit}
            assert found == brute
        else:
            assert found == {left, right}
        sizes.append((p, degree, len(found)))
    p = 97
    f = lambda x: (1+2*x[0]+x[1]) % p
    g = lambda x: (2-x[0]+3*x[1]) % p
    target, anchor = (3, 7), (20, 6)
    assert f(anchor) != g(anchor)
    for _ in range(8):
        table = anchored_labels(target, anchor, 1, p, lambda x: (f if rng.randrange(2) else g)(x), rng)
        assert table.get(f(anchor), 0) == f(target) and table.get(g(anchor), 0) == g(target)
    return sizes, (f(target), g(target))


def term(bits, coords, p):
    result = 1
    for i, b in enumerate(bits):
        result = result*coords[2*i+b] % p
    return result


def pin_controls():
    p, n = 101, 8
    special = tuple((i % 3) % 2 for i in range(n))
    # The two valid tables differ on a single input among 256. Ordinary endpoint checks agree.
    yes = tuple((i+1) % 2 for i in range(n))
    true = lambda x: term(yes, x, p)
    decoy = lambda x: (true(x)+term(special, x, p)) % p
    bad_linear = lambda x: (3*true(x)+term(tuple(1-b for b in special), x, p)) % p
    bad_nonlin = lambda x: (pow(sum(x), 2, p)+1) % p
    target = tuple(1 for _ in range(2*n))
    named = []

    def verify(bits):
        named.append(bits)
        return bits == yes
    for order in permutations((true, decoy, bad_linear, bad_nonlin)):
        assert select_by_pins(target, p, order, verify) == 1
    before = len(named)
    assert select_by_pins(target, p, (decoy, true), verify) == 1
    assert named[before:] == [special]
    return 24, special, len(named)


def finite_tournament():
    # A scaled finite control runs the actual decoder at every one of 67 trial labels.
    p, rng = 67, Random(617)
    calls = [0, 0]

    def received(x):
        label = x[0] if x[0] < p//2 else sum(x) % p
        def reply(h):
            calls[0] += 1
            return (h & label).bit_count() % 2
        return walsh_sample(p, reply, rng)

    def verifies(bits):
        calls[1] += 1
        return bits == (0,)

    answer = anchor_tournament((5, 14), p, received, verifies, rng, 1)
    assert answer == 5 and calls[1] > 0
    return p, answer, *calls


def physical_masks(rng):
    core, active, groups = packet((1, 2, 3), (1,)), 3, 1
    sites = active+3*groups
    p, total = registered_prime(sites), (sites+16)**3
    state = {"points": None, "rows": None, "hashes": 0, "masks": 0}

    def predict(prime, rows, points, h):
        assert prime == p
        if points is not state["points"]:
            if state["rows"] is None:
                assert tuple(rows[:len(core)]) == tuple(core) and len(points) == total
                assert max(Counter(abs(v) for row in rows for v in row).values()) == 8
                state["rows"] = rows
            assert rows is state["rows"]
            x, y, z = points[:active]
            score = (x[1]*y[0]*z[0]+x[0]*y[1]*z[0]+x[0]*y[0]*z[1]) % p
            for a, _ in points[active:sites]:
                score = score*a % p
            score = score*direct_path(p, points[sites:]) % p
            direction = x[1] if x[0] else p
            # On one third of activity vectors all hashes use the true label.
            # Elsewhere use a wrong character. Those rows individually have only half agreement.
            state["label"] = score if direction < (p+3)//3 else (score+1) % p
            state["points"] = points
            state["masks"] += 1
        state["hashes"] += 1
        return (h & state["label"]).bit_count() % 2

    receive = physical_receiver(core, active, groups, predict, rng)
    hits = 0
    for _ in range(96):
        x, y, z = [tuple(rng.randrange(p) for _ in range(2)) for _ in range(3)]
        exact = (x[1]*y[0]*z[0]+x[0]*y[1]*z[0]+x[0]*y[0]*z[1]) % p
        hits += receive(x+y+z) == exact
    assert hits >= 12 and state["hashes"] == state["masks"]*(1 << (p-1).bit_length())
    return total, p, hits, state["masks"], state["hashes"]


def budgets():
    schedules = []
    for m in (1, 3, 30, 1512):
        q, p = next(hash_schedule(m, 1))
        length = p-1
        assert p >= (1 << 20)*(m+1) and p == registered_prime(m+3*q)
        assert length//65+128*m < Fraction(length, 32)
        assert Fraction(256+128*m, length) <= Fraction(1, 1024)
        schedules.append((m, q, p))
    hit = Fraction(1, 9)-Fraction(1, 32)-Fraction(130, 32768)
    assert hit > Fraction(1, 16)
    return str(hit), schedules


if __name__ == "__main__":
    rng = Random(98201)
    print("Walsh tables, ambiguous agreement, squared mass", walsh_controls(), flush=True)
    print("Odd-field restrictions and two hidden anchor labels", curve_controls(rng), flush=True)
    print("Literal pins and the rare differing coefficient", pin_controls(), flush=True)
    print("All-label finite decoder, returned value, hash and verifier calls", finite_tournament(), flush=True)
    print("Actual registered masks, scalar hits and Boolean calls", physical_masks(rng), flush=True)
    print("Live hit lower bound and exact registrations", budgets(), flush=True)
