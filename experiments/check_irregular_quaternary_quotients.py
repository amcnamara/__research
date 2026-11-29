"""Verify the degree-dependent hard-core bound and the native irregular quotient route."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_sampling_closed_quaternary_additions import make_rows
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from sampling_closed_quaternary_additions import ClosedQuaternaryLaw, DIGITS


def activity(d):
    return F(1, 1 << ((d+1)//2-1))


def pair_integral(i, j):
    a, b = activity(i), activity(j)
    return a**j*((1+b)**i-b**i)+(1+a)**j*b**i


def cubic_expansion(edges):
    """Use aligned paths for degrees >=3 and K4 minus an edge for a two-port block."""
    n = max(max(e) for e in edges)+1
    incidence = [[] for _ in range(n)]
    for k, (u,v) in enumerate(edges):
        incidence[u].append(k)
        incidence[v].append(k)
    physical = [[] for _ in edges]
    aligned = []
    top = 0
    for local in incidence:
        d = len(local)
        if d == 2:
            aligned.extend((top+i, top+j) for i,j in ((0,2),(0,3),(1,2),(1,3),(2,3)))
            slots = [top,top+1]
            top += 4
        elif d == 3:
            slots = [top]*3
            top += 1
        else:
            assert d >= 4
            aligned.extend((top+i,top+i+1) for i in range(d-3))
            slots = [top]+list(range(top,top+d-2))+[top+d-3]
            top += d-2
        for label, slot in zip(local, slots, strict=True):
            physical[label].append(slot)
    return [tuple(e) for e in physical]+aligned, set(range(len(edges)))


def inequalities():
    assert [pair_integral(i,j) for i,j in ((3,3),(3,4),(4,4))] == [F(53,64), F(107,128), F(161,256)]
    rho7 = F(107,128)
    for i,j in product(range(3,29), repeat=2):
        table = pair_integral(i, j)
        assert table == pair_integral(j, i)
        assert pair_integral(i, j+2) <= F(9,32)*table
        assert table**7 <= rho7**(i+j)
    # Literal independent-set partition on K3,4 attains the mixed-degree bound.
    total = F(0)
    for mask in range(128):
        if mask & 7 and mask >> 3:
            continue
        total += prod(activity(4 if i < 3 else 3) for i in range(7) if not mask >> i & 1)
    assert total == rho7 and 2**7*rho7**32 < 1
    return 26**2, total


def full_checks():
    rng = Random(22814)
    small = [(u, 3+v) for u in range(3) for v in range(4)]
    edges, cross = cubic_expansion(small)
    counts = []
    for general in (False, True):
        law = ClosedQuaternaryLaw(make_rows(edges, cross, rng, general=general))
        assert len(law.roots) == 7 and (7,F(107,128)**7) in law.error_bounds
        count = sum(law.tree_trial(d) is not None for d in product(DIGITS, repeat=len(law.chords)))
        assert count == law.forest_count() and abs(F(count,1 << law.n)-1) <= F(107,128)
        counts.append(count)
    n = 128
    quotient = [(i,(i+j)%n) for i in range(n) for j in (1,2) if j != 1 or i%8 != 4]
    # Subdivide an edge between two degree-four vertices. The new degree-two
    # block peels once, and its original endpoints retain at least three neighbors.
    for peeled in (False, True):
        source = list(quotient)
        if peeled:
            source.remove((0,1))
            source.extend(((0,n), (1,n)))
        edges, cross = cubic_expansion(source)
        law = ClosedQuaternaryLaw(make_rows(edges, cross, rng))
        assert len(law.roots) == n+peeled
        assert law.error_bounds == [(6,32**(6*(len(edges)-len(cross)))*F(53,64)**law.n),
                                    (7,(1 << (7*peeled))*F(107,128)**n)]
        lo, hi = law.count_interval(F(1,2))
        assert 0 < lo < hi <= F(3,2)*lo and law.suffix_counts is None
        assert not loss(literal_masks(law.rows), law.draw(rng))
        counts.append((len(source), law.n, len(law.roots)))
    return counts


if __name__ == "__main__":
    print("degree pairs and exact extremal seven-block mass", inequalities(), flush=True)
    print("exact ten-packet counts and growing irregular source controls", full_checks(), flush=True)
