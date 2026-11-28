"""Check which old literal a fully resolved native row changes, and its old-word drift."""

from fractions import Fraction as F
from itertools import product

from failed_clause_walk_on_paired_expander_sites import pin_rows
from repairing_printed_failed_clauses import failed


def service_weights(degrees):
    inverse = [F(1, d) for d in degrees]
    return tuple(v/sum(inverse) for v in inverse)


def episode_checks():
    states = equations = 0
    for ds in ((7,6,6), (6,7,7), (7,8,8), (8,8,6)):
        winners = service_weights(ds)
        t0 = (3 + F(3, 2)*sum(d-1 for d in ds)) / sum(F(1, d) for d in ds)
        def values(i, s):
            v = F(s, ds[i])
            return tuple(v*int(i == j)+(1-v)*w for j, w in enumerate(winners)) + (
                F(3, 2)*s*(ds[i]-s)+(1-v)*t0,)
        for a in range(4):
            base = (winners + (t0,))[a]
            change = sum(values(i, 1)[a]-base for i in range(3))/3
            assert change == -int(a == 3)
            equations += 1
        for i, d in enumerate(ds):
            for correct in (0, 1):
                for root, s in product(range(d), range(1, d)):
                    direction = 1 if correct else -1
                    inside = {(root+direction*j) % d for j in range(s)}
                    word = [correct if j in inside else 1-correct for j in range(d)]
                    descents = [j for j in range(d) if word[j] > word[(j+1) % d]]
                    assert len(descents) == 1 and word[root] == correct
                    counts = []
                    for j in (descents[0], (1+descents[0]) % d):
                        following = word.copy()
                        following[j] ^= 1
                        count = following.count(correct)
                        expected = {(root+direction*a) % d for a in range(count)}
                        assert {z for z in range(d) if following[z] == correct} == expected
                        counts.append(count)
                    assert sorted(counts) == [s-1, s+1]
                    for a, v in enumerate(values(i, s)):
                        change = sum(values(i, c)[a]-v for c in counts)/3
                        assert change == -int(a == 3)
                        equations += 1
                    states += 1
    return states, equations


G = F(2, 23)
X = 5*G
Y = 20*G/3
BETA = F(4831, 4669)
ARC = F(167, 667)


def value(bits, pinned):
    a, b, h, l = bits
    if not (a or b):
        return 0
    if not pinned:
        return BETA
    if a and b:
        return 1
    return 1+(0, X, Y)[h+l]


def drift_checks():
    cases = 0
    for word in product(range(2), repeat=5):
        gain = F(0)
        for row in pin_rows(1,2,3,4,5):
            if not failed(row, word):
                continue
            ds = [(7,7,8,8,6)[abs(v)-1] for v in row]
            for v, prob in zip(row, service_weights(ds)):
                i = abs(v)-1
                after = word[:i]+(1-word[i],)+word[i+1:]
                gain += prob*(value(after[:4], True)-value(word[:4], True))
            cases += 1
        assert gain == -G*int(sum(word[:2]) == 1)
    attained = []
    for pinned in (False, True):
        minimum = 10
        for w in product(range(2), repeat=8):
            for i in (0, 1):
                if not w[i] or any(w[4:6]):
                    continue
                ds = (7,6,6) if pinned else (6,7,7)
                def charge(t):
                    return value(t[:4], pinned)+value(t[4:], not pinned)
                gain = 0
                for j, p in zip((i, 4, 5), service_weights(ds)):
                    after = w[:j]+(1-w[j],)+w[j+1:]
                    gain += p*(charge(after)-charge(w))
                minimum = min(minimum, gain)
                cases += 1
        attained.append(minimum)
    assert attained == [ARC, ARC]
    mu = ((ARC-G/4)*F(99,505)-G/2)*F(99,200)/(1+Y)/8
    cap = (BETA*F(20,13)+(1+Y-BETA)*F(9,13))/4
    assert mu == F(53757,1021635200) > F(1, 2**15)
    assert cap == F(4597,9338) < F(99,200)
    return cases


if __name__ == "__main__":
    print("Rooted intervals and marked generator identities:", *episode_checks())
    print("Pinned and arc drift cases:", drift_checks())
