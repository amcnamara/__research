"""Physical private-corner costs and exact finite bounds at and above the read threshold."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
from random import Random

from check_cold_samples_on_mixed_warm_stars import dense_fixture
from check_ordinary_pairs_in_warm_syndrome_preparation import star_rows
from cold_samples_on_mixed_warm_stars import COLD, ColdMixedPhases, MixedSheet
from ordinary_pairs_in_warm_syndrome_preparation import mixed_clauses
from reading_private_corners_on_mixed_sheets import P_FALSE, binomial, draw_with_reads, shell_bounds


def hidden_group():
    # At this rational control the square root in the minimax core tilt is rational.
    p, root = Q(13, 244), Q(67, 61)
    t = 3*p/(1-p)
    assert root**2 == 4 * (p*p + (1-p)**2/3)
    native, pairs = star_rows()
    clauses = mixed_clauses(native + [(1, 16, 17), (6, 17, 18)], pairs, 0,
                            dict(enumerate((1, 3, 0, 7, 2, 5))))
    sheet = MixedSheet(clauses)
    groups = defaultdict(Q)
    for x in range(1 << len(sheet.names)):
        exposed = tuple((x >> sheet.index[leaf.host]) & 1 == leaf.sign for leaf in sheet.ordinary_leaves)
        groups[exposed] += sheet.weight(x, t)
    normalizer = sum(groups.values())
    source = {a: val/normalizer for a, val in groups.items()}
    mean = sum(v * root**sum(a) for a, v in source.items())
    proposal = {a: v*root**sum(a)/mean for a, v in source.items()}
    assert len(groups) == 8 and sum(proposal.values()) == 1
    checks = 0
    for signing in product(range(4), repeat=3):
        moment = 0
        for active, px in source.items():
            conditional_squares = 0
            for y in product(range(4), repeat=3):
                mass = prod((p if u == b else (1-p)/3) if a else Q(1, 4)
                            for a, u, b in zip(active, signing, y))
                conditional_squares += mass**2
                checks += 1
            moment += 64 * px**2 * conditional_squares / proposal[active]
        assert moment == mean**2
    return checks


def shifted_laws():
    checked = 0
    for d in range(1, 5):
        for u in range(d+1):
            read = d-u
            subsets = list(combinations(range(d), read))
            low, high, shell = shell_bounds(d, u, Q(1, 32))
            assert sum(shell) == 1 and low <= high <= (read+1)*low
            if u:
                assert sum((-3)**k * a for k, a in enumerate(shell)) == 0
            for y in product(range(4), repeat=d):
                k = y.count(0)
                probability = 0
                for subset in subsets:
                    j = sum(y[i] == 0 for i in subset)
                    probability += Q(1, (read+1) * comb(read, j) * 3**(read-j) * 4**u)
                probability /= len(subsets)
                assert probability == shell[k] / (comb(d, k) * 3**(d-k))
                checked += 1
    return checked


def inverse_type(n, k, p):
    """exp(n D(k/n||p)), including both endpoint conventions."""
    if n == 0:
        return Q(1)
    return (Q(k)/n/p)**k * (Q(n-k)/n/(1-p))**(n-k)


def threshold_controls():
    types = intervals = 0
    for p in (Q(1, 64), Q(1, 32), Q(1, 16)):
        for d in (1, 4, 9, 16, 31, 64, 97):
            for u in range(int(4*p*d)+1):
                low, high, _ = shell_bounds(d, u, p)
                assert low <= high <= (d-u+1)*(d+1)*(u+1)
                for k in range(d+1):
                    lo, hi = max(0, k-d+u), min(u, k)
                    if 4*hi < u or 4*lo > u:
                        edge = hi if 4*hi < u else lo
                        assert inverse_type(u, edge, Q(1, 4)) <= inverse_type(d, k, p)**2
                    types += 1
                intervals += 1
    # Exact original threshold at a nonzero number of unread corners, indexed in binary.
    d = 3*(1 << 256) + 1
    assert P_FALSE*d == 1 and int(4*P_FALSE*(d-1)) == 3 and int(4*P_FALSE*d) == 4
    for d in range(1, 13):
        p = P_FALSE
        baseline = 4*(p*p+(1-p)**2/3)
        lo, hi, _ = shell_bounds(d, d)
        assert lo == hi == baseline**d
        common = 4*p
        assert common/4 == p and common/4 + (1-common)/3 == (1-p)/3
    # A linear excess of unread leaves bounds a lower-tail target event exponentially.
    p, d, u, k = Q(1, 64), 320, 128, 14
    target = sum(binomial(d, p)[:k+1])
    incoming = sum(binomial(u, Q(1,4))[:k+1])
    assert target**2/incoming > 6000
    return types, intervals


def native_reads():
    core, (rows, pairs) = dense_fixture()
    actual = {i: (5*i+3) % 8 for pair in pairs for i in pair}
    public = dict(actual)
    for _, leaf in pairs:
        public[leaf] &= 1       # All unknown end signs replaced by zero on the public input.
    chart = ColdMixedPhases(MixedSheet(mixed_clauses(rows, pairs, 0, public)))
    full = MixedSheet(mixed_clauses(rows, pairs, 0, actual))
    for c in chart.centers:
        assert full.weight(c) == chart.sheet.weight(c)
    answers = {leaf.host: leaf.corner for leaf in full.ordinary_leaves}
    assert len(set(answers.values())) > 1
    rng = Random(42119)
    trials = 0
    for beta in (None, Q(0), 4*P_FALSE, Q(1, 2), Q(1)):
        for _ in range(9):
            accesses = []
            def read(host):
                assert host not in accesses
                accesses.append(host)
                return answers[host]
            word, count = draw_with_reads(chart, read, rng, unread_fraction=beta)
            exposed = {leaf.host for leaf in full.ordinary_leaves if word[leaf.host-1] == leaf.sign}
            assert count == len(accesses) and set(accesses) <= exposed
            if beta is not None:
                assert count == len(exposed) - int(beta*len(exposed))
            trials += 1
    return trials


if __name__ == "__main__":
    print("full sign-blind minimax atoms", hidden_group(), flush=True)
    print("wordwise shifted proposal probabilities", shifted_laws(), flush=True)
    print("rational type bounds and hard cap controls", threshold_controls(), flush=True)
    print("complete native draws through a private-row oracle", native_reads())
