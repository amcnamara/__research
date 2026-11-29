"""Exact distance laws of all priority-order sublevels on the seven-point Fano block."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from math import comb


OPTIMAL = tuple(F(x,32) for x in (4,15,12,1,0))
TAIL_COMPETITOR = tuple(F(x,62) for x in (5,30,26,1,0))


@cache
def cutoff_laws():
    """Rebuild both target sets and record rational histograms for all 2,835 sublevels."""
    lines = tuple(sum(1 << ((i+d) % 7) for d in (0,1,3)) for i in range(7))
    assert {pair for line in lines for pair in range(128)
            if pair.bit_count() == 2 and pair & line == pair} == {
                x for x in range(128) if x.bit_count() == 2}
    perfect = tuple(x for x in range(128) if all((x & line).bit_count()%2 == 0 for line in lines))
    seven = tuple(x for x in perfect if x)
    assert len(seven) == 7 and all(x.bit_count() == 4 for x in seven)
    assert len(perfect) == 8

    # Three negative-singleton clause types of multiplicity five, plus the
    # all-negative clause of multiplicity three, on each actual line.
    literal = [(pattern, line ^ pattern, 3 if line == pattern else 5) for line in lines
               for pattern in range(128) if pattern & line == pattern and pattern.bit_count()%2]
    assert sum(weight for _, _, weight in literal) == 126
    native = [sum(w for neg,pos,w in literal if x & neg == neg and not x & pos) for x in range(128)]
    assert [x for x in range(128) if not native[x]] == list(perfect)
    targets = (seven, perfect)
    distances = [[min((x ^ y).bit_count() for y in target) for x in range(128)] for target in targets]
    results = [Counter(), Counter()]
    examples = [{}, {}]
    geometries = {}
    order_count = 0
    for order in permutations(range(7)):
        edges = tuple(sorted(line ^ (1 << next(v for v in order if line & (1 << v))) for line in lines))
        order_count += 1
        geometries.setdefault(edges, order)
    assert len(geometries) == 357 and order_count == 5040
    for edges, order in geometries.items():
        scores = [sum(edge & x != edge for edge in edges) for x in range(128)]
        if order in (tuple(range(7)), (0,1,2,4,3,5,6)):
            # Retain the last two literals in the actual order and score their signs.
            projected = []
            for neg, pos, w in literal:
                first = next(1 << v for v in order if (neg | pos) & (1 << v))
                projected.append((neg & ~first, pos & ~first, w))
            assert all(21+2*j == sum(w for neg,pos,w in projected if x & neg == neg and not x & pos)
                       for x,j in enumerate(scores))
        for cutoff in sorted(set(scores)):
            states = [x for x,score in enumerate(scores) if score <= cutoff]
            for target_id, table in enumerate(distances):
                hist = Counter(table[x] for x in states)
                law = tuple(F(hist[j], len(states)) for j in range(5))
                results[target_id][law] += 1
                examples[target_id].setdefault(law, (tuple(i+1 for i in order), cutoff))
    return tuple((result, example) for result, example in zip(results, examples))


def bernstein_certificate(law):
    """Degree-three Bernstein coefficients of (OPTIMAL(z)-law(z))/(1-z)."""
    difference = [a-b for a,b in zip(OPTIMAL,law,strict=True)]
    assert sum(difference) == 0
    cumulative = [sum(difference[:j+1]) for j in range(4)]
    return tuple(sum(F(comb(j,i), comb(3,i))*cumulative[i] for i in range(j+1))
                 for j in range(4))


def finite_tail(laws, blocks):
    """Sharp adaptive conditional-prefix tail at every integer budget, via backward induction."""
    if type(blocks) is not int or blocks < 0:
        raise ValueError("the number of blocks must be a nonnegative integer")
    # Base V_0(cap)=1 for cap >= 0. V_m(cap)=0 at every negative cap.
    values = (F(1),)
    for m in range(1, blocks+1):
        def continuation(cap):
            return 0 if cap < 0 else values[min(cap,len(values)-1)]

        values = tuple(max(sum(p*continuation(cap-i) for i,p in enumerate(law))
                           for law in laws)
                       for cap in range(4*m+1))
    return values


def coupling_certificate():
    """Uniform exponential-moment certificate for coupling to iid OPTIMAL distances."""
    z = F(15,16)
    # For the other undominated action, take independent distances. For
    # OPTIMAL, copy the same distance. These conditional laws leave the
    # reference sequence iid, even if actions use the entire prior history.
    alternative = sum(a*b*z**(j-i) for j,a in enumerate(TAIL_COMPETITOR)
                      for i,b in enumerate(OPTIMAL))
    assert alternative == F(44157919,44236800) < 1
    return z, alternative


def _checks():
    targets = cutoff_laws()
    crossed = tuple(F(v,36) for v in (2,17,16,1,0))
    for (laws, examples), count in zip(targets, (21,20)):
        assert sum(laws.values()) == 2835 and len(laws) == count and laws[OPTIMAL] == 84
        assert {p for p in laws if sum(i*q for i,q in enumerate(p)) == F(21,16)} == {OPTIMAL}
        assert examples[OPTIMAL] == ((1,2,3,5,4,6,7),4)
        assert examples[crossed] == ((1,2,3,4,5,6,7),4)
        assert examples[TAIL_COMPETITOR] == ((1,2,3,6,7,4,5),5)
        assert OPTIMAL[0] > crossed[0] and sum(OPTIMAL[:3]) == F(31,32) < F(35,36) == sum(crossed[:3])
        def stochastically_better(p, q):
            return p != q and all(sum(p[:j]) >= sum(q[:j]) for j in range(1,5))

        undominated = {q for q in laws if not any(stochastically_better(p,q) for p in laws)}
        assert undominated == {OPTIMAL, TAIL_COMPETITOR}
        # (1-z²)(44-15z)/992. The generating function for the distance to
        # either set is maximized at the same action for every 0<z<1.
        assert tuple(992*(a-b) for a,b in zip(OPTIMAL,TAIL_COMPETITOR)) == (44,-15,-44,15,0)
        certificates = [bernstein_certificate(p) for p in laws if p != OPTIMAL]
        assert tuple(map(min,zip(*certificates))) == (0,F(1,32),F(175,2976),F(29,496))
        for p, coeff in ((p, bernstein_certificate(p)) for p in laws):
            for z in (F(0),F(1,5),F(1,2),F(4,5),F(1)):
                lhs = sum((a-b)*z**i for i,(a,b) in enumerate(zip(OPTIMAL,p)))
                rhs = (1-z)*sum(c*comb(3,j)*z**j*(1-z)**(3-j) for j,c in enumerate(coeff))
                assert lhs == rhs
        winner = finite_tail((OPTIMAL,), 4)
        best = finite_tail(laws, 4)
        assert best == finite_tail(undominated, 4)
        assert all(a >= b for a,b in zip(best,winner)) and any(a > b for a,b in zip(best,winner))
        assert best[0] == winner[0] == F(1,8)**4
        assert all(best[t] <= min(F(1), min(sum(p*z**i for i,p in enumerate(OPTIMAL))**4 / z**t
                                              for z in (F(1,4), F(1,2), F(3,4))))
                   for t in range(len(best)))
        # At the published 83/64 pre-edit threshold, this certifies a
        # one-sided Chernoff exponent above 1/4340 nats per block.
        z = F(97,100)
        pgf = sum(p*z**j for j,p in enumerate(OPTIMAL))
        assert (pgf*F(4340,4339))**64 < z**83
        print(f"{count} distinct distance laws, 84 optimal sublevels; "
              f"four-block adaptive tail at budgets 4,5: {best[4]}, {best[5]}")
    return sum(len(laws)-1 for laws, _ in targets)


if __name__ == "__main__":
    print("Strict Bernstein certificates across seven- and eight-word targets", _checks())
    print("Coupling base and conditional independent-step moment", *coupling_certificate())
