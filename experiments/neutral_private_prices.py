"""Exact controls for neutral unary prices on three anchored OR occurrences."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import comb, lcm
from random import Random


PARTITIONS = (((0, 1), (2,)), ((0, 2), (1,)), ((0,), (1, 2)),
              ((0,), (1,), (2,)))
SLOT = tuple(sum(0 in injection for injection in permutations(range(3), n))
             for n in range(4))


def atoms(anchor, groups, odds):
    """The eight raw bits are p1,p2,p3,v1,v2,v3,t2,t3. Omit failing states."""
    states = {}
    for gs in product(range(2), repeat=len(groups)):
        p = [0]*3
        weight = Fraction(1)
        for g, value, price in zip(groups, gs, odds):
            for i in g:
                p[i] = value
            if value:
                weight *= price
        for satellites in product(range(2), repeat=5):
            v = satellites[:3]
            t = (anchor, *satellites[3:])
            multiplicity = 1
            for j in range(3):
                multiplicity *= SLOT[p[j]+v[j]+t[j]]
            if multiplicity:
                w = sum(b << i for i, b in enumerate((*p, *satellites)))
                states[w] = weight*multiplicity
    return states


def grouped_sums(states):
    sums = Counter()
    for word, weight in states.items():
        sums[word & 7] += weight
    return sums


def consistent(word):
    return (word & 7) in (0, 7)


def sharp_ratio_check():
    assert SLOT == (0, 1, 4, 6)
    controls = 0
    medians = []
    for a, groups in product((0, 1), PARTITIONS):
        g = len(groups)
        base = grouped_sums(atoms(a, groups, [1]*g))
        assert (base[0], base[7]) == ((36, 1125) if a == 0 else (180, 2250))
        for k in base:
            assert base[k]*base[k ^ 7] == base[0]*base[7]
        ratio = Fraction(base[7], base[0])
        for exps in product(range(-3, 4), repeat=g):
            if sum(exps):
                continue
            odds = [Fraction(2)**k for k in exps]
            physical = atoms(a, groups, odds)
            actual = grouped_sums(physical)
            good = actual[0]+actual[7]
            bad = sum(actual.values())-good
            assert good == base[0]+base[7] and 3*bad > good
            assert good <= 64 * 216
            # Complementary nonconstant copy patterns with v_j=1-p_j and
            # t_2=t_3=0 always pass. Their price factors are reciprocal.
            first = sum(1 << j for j in groups[0])
            anchors = [x | ((x ^ 7) << 3) for x in (first, first ^ 7)]
            assert all(w in physical and not consistent(w) for w in anchors)
            assert max(physical[w] for w in anchors) >= 1
            z = []
            for i, block in enumerate(groups):
                mask = sum(1 << j for j in block)
                z.append(Fraction(base[mask], base[0])*odds[i])
            zprod = prod(z)
            assert zprod == ratio
            assert base[0]*prod(q+1 for q in z) == sum(actual.values())
            if g == 2:
                assert bad**2 >= 4*base[0]*base[7]
            controls += 1
        # The minimum for two groups is attained at z1=z2=sqrt(R).
        # Approximate that choice with rational prices on the actual three rows.
        if g == 2 and a == 0:
            mask = sum(1 << j for j in groups[0])
            odds0 = Fraction(28, 5)*base[0]/base[mask]
            near = grouped_sums(atoms(a, groups, [odds0, 1/odds0]))
            b_over_g = (sum(near.values())-near[0]-near[7])/(near[0]+near[7])
            assert Fraction(1, 3) < b_over_g < Fraction(347, 1000)
            medians.append(b_over_g)
    # Global sharp ratio is 20 sqrt(5)/129. The three-group lower bound
    # already exceeds the corresponding two-group bound by strict AM-GM.
    assert 60**2*5 > 129**2
    assert 4*Fraction(125, 4)/(1+Fraction(125, 4))**2 == Fraction(2000, 129**2)
    return controls, medians


def prod(xs):
    out = 1
    for x in xs:
        out *= x
    return out


def paired_decomposition(states):
    good = {w: wt for w, wt in states.items() if consistent(w)}
    bad = {w: wt for w, wt in states.items() if not consistent(w)}
    total_bad = sum(bad.values())
    rebuilt = Counter()
    c = Fraction(1, 3)
    pairs = 0
    for g, gw in good.items():
        for b, bw in bad.items():
            good_share = gw*bw/total_bad
            bad_share = c*good_share
            assert bad_share/(good_share+bad_share) == Fraction(1, 4)
            rebuilt[g] += good_share
            rebuilt[b] += bad_share
            pairs += 1
    for b, bw in bad.items():
        remainder = bw-rebuilt[b]
        assert remainder >= 0
        rebuilt[b] += remainder
    assert rebuilt == states
    return pairs


def verify_affine_evidence():
    n = 4
    controls = 0
    for h in range(4):
        for rows in product(range(1 << n), repeat=h):
            evidence = Counter()
            for w in range(1 << n):
                syndrome = sum(((r & w).bit_count() % 2) << j for j, r in enumerate(rows))
                evidence[syndrome] += 3**(n-w.bit_count())
            rank = len(evidence).bit_length()-1
            assert len(evidence) == 1 << rank
            for probability_num in evidence.values():
                assert probability_num*4**rank >= 4**n
                controls += 1
    return controls


def integer_atoms(states):
    scale = lcm(*(f.denominator for f in states.values()))
    return {w: int(k*scale) for w, k in states.items()}


def actual_pinned_checks():
    rng = Random(814229)
    n = 12
    tables = []
    for i in range(n):
        groups = PARTITIONS[i % 4]
        exps = [rng.randrange(-2, 3) for _ in groups[:-1]]
        odds = [Fraction(2)**e for e in (*exps, -sum(exps))]
        tables.append(integer_atoms(atoms(i % 2, groups, odds)))
    evidence_tests = 0
    nonvacuous = 0
    highest = Fraction(0)
    for h in range(4):
        # Each pin can use arbitrary raw bits of each module including satellites.
        rows = [[rng.randrange(256) for _ in range(n)] for _ in range(h)]
        counts = {(0, 0): 1}
        for i, table in enumerate(tables):
            current = Counter()
            for word, wt in table.items():
                syn = sum((((row[i] & word).bit_count() % 2) << bit)
                          for bit, row in enumerate(rows))
                current[(syn, int(not consistent(word)))] += wt
            new = defaultdict(int)
            for (old_syn, old_bad), old_wt in counts.items():
                for (syn, bad), wt in current.items():
                    new[(old_syn ^ syn, old_bad+bad)] += old_wt*wt
            counts = new
        for s in range(1 << h):
            den = sum(counts[s, j] for j in range(n+1))
            if not den:
                continue
            for k in range(n+1):
                observed = Fraction(sum(counts[s, j] for j in range(k+1)), den)
                binom = Fraction(sum(comb(n, j)*3**(n-j) for j in range(k+1)), 4**n)
                upper = 4**h*binom
                assert observed <= upper
                evidence_tests += 1
                if upper < 1:
                    nonvacuous += 1
                    highest = max(highest, observed/upper)
    return evidence_tests, nonvacuous, float(highest)


if __name__ == "__main__":
    print("local neutral price grids and attained near-sharp ratios", sharp_ratio_check())
    decomposed = sum(paired_decomposition(atoms(a, g, [Fraction(3), Fraction(1, 3)]
                        if len(g) == 2 else [Fraction(3), Fraction(2, 3), Fraction(1, 2)]))
                     for a, g in product((0, 1), PARTITIONS))
    print("good/bad atom pairs at exact q=1/4", decomposed)
    print("affine evidence checks against q^rank", verify_affine_evidence())
    print("12-module conditional bounds, nonvacuous, largest observed/bound",
          actual_pinned_checks())
