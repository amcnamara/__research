"""Certify the retained-rank bound and signed leave-one-out diagnostics on actual mark frames."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from affine_heat_bath_on_received_signed_marks import PENALTY
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE, log_bounds
from scoring_one_affine_sweep_on_full_degree_cyclic_four_sets import CyclicFourSetPrint, open_positions


def reduced_log(x):
    """Enclose log(x) by reducing to an argument between one and two."""
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    scale = F(2)**exponent
    if scale > x:
        exponent -= 1
        scale /= 2
    low, high = log_bounds(x/scale, 6)
    a, b = log_bounds(F(2), 6)
    return low + min(exponent*a, exponent*b), high + max(exponent*a, exponent*b)


def entropy_certificate():
    eps = F(1, 10000)
    worst = F(0)
    for j in range(5000):
        left, right = F(j, 10000), F(j+1, 10000)
        entropy = -right*reduced_log(right)[0] - (1-right)*reduced_log(1-right)[0]
        q = min(1, (1+(1-2*left)**4+min(eps+2*right, 1-2*left)**4)/2)
        worst = max(worst, entropy+reduced_log(F(q))[1])
    assert worst < F(202, 10000)
    penalty_for_imbalance = 4*eps**4*F(DEGREE, 60)
    low_l2 = reduced_log(F(2))[0]
    assert worst + penalty_for_imbalance < F(3, 100)*low_l2
    assert 2*F(1, 2**48)*F(DEGREE, 60) < F(1, 10**8)
    density = (1-PENALTY)*DEGREE/120
    missing = F(301, 10000)/(density-F(101, 100))
    assert missing < F(15, 100)
    mean = F(1, 2)-F(1, 4)*(1-missing-F(8, 100))
    direct = 1-mean/F(30967, 100000)
    assert direct > F(7, 1000)
    return float(worst), float(missing), float(direct)


class LeaveOneOut:
    """One elimination identifies the retained basis rows lost by single deletion."""

    def __init__(self, rows):
        self.basis = {}
        independent = []
        in_dependency = 0
        for key, row in rows:
            remainder, expression = self.reduce(row)
            if remainder:
                index = len(independent)
                independent.append(key)
                self.basis[remainder.bit_length()-1] = (remainder, expression ^ (1 << index))
            else:
                in_dependency |= expression
        self.coloops = {key for i, key in enumerate(independent) if not (in_dependency >> i) & 1}

    def reduce(self, row):
        expression = 0
        while row:
            pivot = row.bit_length()-1
            if pivot not in self.basis:
                break
            reduced, coeff = self.basis[pivot]
            row ^= reduced
            expression ^= coeff
        return row, expression

    def forced(self, key, row):
        return key not in self.coloops and self.reduce(row)[0] == 0


def exhaustive_small():
    fixtures = ((3, 5, 6), (3, 5, 6, 3), (15, 51, 60, 15), (3, 6, 12, 9))
    tests = profiles = 0
    beta = F(2, 3)
    for rows in fixtures:
        n = max(rows).bit_length()
        for rhs in product(range(2), repeat=len(rows)):
            totals = Counter()
            for x in range(1 << n):
                old = [(m & x).bit_count() % 2 ^ b for m, b in zip(rows, rhs)]
                eligible = [i for i, err in enumerate(old) if not err]
                for choices in product((0, 1), repeat=len(eligible)):
                    keep = [i for i, use in zip(eligible, choices) if use]
                    mass = beta**len(keep)*(1-beta)**(len(eligible)-len(keep))/2**n
                    query = LeaveOneOut((i, rows[i]) for i in keep)
                    kernel = [w for w in range(1 << n)
                              if all((w & rows[i]).bit_count() % 2 == 0 for i in keep)]
                    for i, m in enumerate(rows):
                        omitted = [w for w in range(1 << n)
                                   if all((w & rows[k]).bit_count() % 2 == 0 for k in keep if k != i)]
                        closure = all((w & m).bit_count() % 2 == 0 for w in omitted)
                        assert query.forced(i, m) == closure
                        totals['bad_forced' if old[i] else 'good_forced'] += mass*closure
                        totals['next_wrong'] += mass*F(sum(old[i] ^ ((w & m).bit_count() % 2)
                                                           for w in kernel), len(kernel))
                        tests += 1
            cg, cb = [2*totals[k]/len(rows) for k in ('good_forced', 'bad_forced')]
            bracket = beta+(1-beta)*cg-cb
            assert totals['next_wrong']/len(rows) == F(1, 2)-bracket/4
            profiles += 1
    return tests, profiles


def signed_type_prices():
    rng = Random(87321)
    checked = 0
    for _ in range(1000):
        columns = []
        for _ in range(4):
            # The two d-classes have equal size but have unrelated y frequencies.
            p, q = rng.randrange(9), rng.randrange(9)
            columns.append((8-p, p, 8-q, q))
        u = [F(c[0]+c[2]-c[1]-c[3], 16) for c in columns]
        v = [F(c[0]+c[3]-c[1]-c[2], 16) for c in columns]
        for sign in (0, 1):
            kept = allowed = 0
            for kinds in product(range(4), repeat=4):
                if sum(k//2 for k in kinds) % 2 != sign:
                    continue
                weight = prod(c[k] for c, k in zip(columns, kinds))
                kept += weight
                if sum(k % 2 for k in kinds) % 2 == 0:
                    allowed += weight
            exact = F(allowed, kept)
            assert exact == (1+prod(u)+(-1)**sign*prod(v))/2
            assert (2*exact)**4 <= prod(1+a**4+b**4 for a, b in zip(u, v))
            checked += 1
    copies = 479
    incidence = Counter()
    for star in range(2):
        for j in range(copies):
            pos, neg = divmod((star*copies+j) % 225, 15)
            incidence.update([2*pos, 2*pos+1, 30+2*neg, 31+2*neg])
    assert min(incidence.values()) >= 2*15*(copies//225)
    return checked, sum(incidence.values())

def cyclic_diagnostic():
    model = CyclicFourSetPrint(293, DEGREE//4)
    rng = Random(316)
    x = rng.getrandbits(293)
    retained = []
    for key in open_positions(model.pivots, PENALTY, rng):
        orbit, i = divmod(key, model.width)
        mask = model.mask(orbit, i)
        if (mask & x).bit_count() % 2 == (model.flips.get(orbit, 0) >> i) & 1:
            retained.append((key, mask))
    probe = LeaveOneOut(retained)
    assert not probe.coloops and len(probe.basis) == model.width-2
    assert all((m & x).bit_count() % 2 == 0 for _, m in retained)
    # The codimension-two rowspace is precisely the even masks perpendicular to the old word.
    counts = Counter()
    for orbit in range(len(model.orbits)):
        a, b, c = model.offsets(orbit)
        odd = x ^ model.rotate(x, a) ^ model.rotate(x, b) ^ model.rotate(x, c)
        bad = odd ^ model.flips.get(orbit, 0)
        good = model.full ^ bad
        counts['good'] += good.bit_count()
        counts['bad'] += bad.bit_count()
        counts['good_forced'] += (good & ~odd).bit_count()
        counts['bad_forced'] += (bad & ~odd).bit_count()
    assert tuple(counts[k] for k in ('good', 'bad', 'good_forced', 'bad_forced')) == (
        130791268, 130807922, 130791267, 1)
    return counts


if __name__ == '__main__':
    print('Signed-pool entropy, unforced good fraction, certified passage floor',
          entropy_certificate(), flush=True)
    print('Signed four-column costs and typed sockets', signed_type_prices(), flush=True)
    print('Literal deletion tests and exact signed identities', exhaustive_small(), flush=True)
    print('Full-degree cyclic all-address deletion census', cyclic_diagnostic())
