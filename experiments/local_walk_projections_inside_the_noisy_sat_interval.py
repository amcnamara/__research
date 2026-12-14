"""Certified middle-band prices and actual local quantum phase filters.

No caller of the walk receives the cut, a sector tag, or a SAT answer.
The tests on tiny spin systems verify the walk and cost identities separately
from the estimates for the asymptotic signed expander construction.
"""

from fractions import Fraction as F
from itertools import product
from math import exp, sqrt

from check_genuine_hot_sat_rows_and_one_cold_temperature import ln
from included_rows_at_one_common_sat_temperature import grid_weight


def prices():
    q, c = F(1, 1025), F(26, 25)
    hot, cold = grid_weight(2777), grid_weight(2778)
    small, large = cold * F(999, 1000), hot * F(1001, 1000)
    shift = F(99, 100000)
    assert ln(large / hot)[0] > shift
    assert ln(cold / small)[0] > shift
    assert ln(hot / cold)[0] > F(135, 100000)

    def bounds(w):
        return tuple(ln(2 / (1 + w))[i] + q * ln(w)[i] for i in (0, 1))

    def ratio(w):
        return tuple(bounds(w)[i] - ln(2)[1-i] / c for i in (0, 1))

    assert ratio(hot)[1] < -F(21, 10**6)
    assert ratio(cold)[0] > F(79, 10**7)
    assert ln(F(194, 100))[1] < bounds(large)[0]
    assert ln(F(195, 100))[0] > bounds(small)[1]
    assert F(225, 10000) < small / (1 + small)
    assert large / (1 + large) < F(23, 1000)
    assert F(216, 10000) < small / (1+small) - q
    assert large / (1+large) - q < F(22, 1000)
    assert (1 - (1-q) * large - q / small) * F(194, 100) > 1

    # Cloud entropy at small, middle and large magnetizations.
    low, high = F(1, 10), F(97, 100)
    assert F(1, 2) - c * high**28 > F(1, 20)
    assert 60 * c * F(94, 100) * F(994, 1000)**29 / 2 > 24
    z = F(15, 1000)
    entropy = -z * ln(z)[0] - (1-z) * ln(1-z)[0]
    assert entropy + c * ln((1 + F(94, 100) * F(994, 1000)**30) / F(194, 100))[1] < 0
    assert F(10, 27)**24 < F(5, 10**11)

    # If the two first sites cross a low/high cut, the strict two-factor
    # Holder charge survives the other 58 incident sites.
    pair = (ln(1 + F(94, 100) * high**30)[0] - 2 * low**15) / 60
    assert pair > F(5, 1000)
    assert 6 + 4 * F(1415, 1000) < 15 * F(4, 5)
    assert F(1415, 1000)**2 > 2
    variation = F(1, 10**6)
    assert (F(1, 5) - variation)*(F(4, 5) + variation)/5 - 2*variation - F(1, 100) > F(2, 100)
    assert (F(1, 20)*low**2/c)/100 > F(48, 10**7)
    low_side = shift * (F(225, 10000) - F(22, 1000)/5 - F(14, 1000))
    high_side = shift * (F(8, 1000) + F(4, 5)*F(216, 10000) - F(23, 1000))
    # Rates per raw selected core row, prior to Markov and mesh interpolation.
    overhead = 4*F(1, 10**8) + 10*F(1, 10**9) + F(5, 10**11)
    assert small > F(1, 50) and ln(50)[1] < 4
    assert overhead < F(1, 10**7)
    assert min(low_side, high_side) - overhead > F(2, 10**6)
    print("endpoint offsets", float(ratio(hot)[1]), float(ratio(cold)[0]))
    print("pair price, tilt margins", *map(float, (pair, low_side, high_side)))


def incidence_test():
    # Latin 5x5 base. First-endpoint membership may depend arbitrarily on
    # both the table entry and the sampled index. The finite control
    # averages two independently drawn entries at the prescribed indices.
    triples = tuple((x, y+5, (x+y)%5+10) for x,y in product(range(5), repeat=2))
    a = [[len(set(b) & set(d)) for d in triples] for b in triples]
    assert all(sum(row) == 15 for row in a)
    # A/15 squared = (1/3) A/15 + (2/3) J/25.
    assert all(sum(a[i][k]*a[k][j] for k in range(25)) == 5*a[i][j] + 6
               for i, j in product(range(25), repeat=2))
    for salt in range(120):
        values = [(3*i*i + i*salt + salt//3) % 11 for i in range(25)]
        avg = F(sum(values), 250)
        together = F(sum(a[i][j] * values[i] * values[j]
                         for i, j in product(range(25), repeat=2)), 37500)
        assert avg - together >= F(2,3)*avg*(1-avg)
    print("Latin incidence products", 625, "fractional first-endpoint cuts", 120)


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def path(energy, indicator, beta):
    law = [exp(-beta*(v-min(energy))) for v in energy]
    z = sum(law)
    law = [x/z for x in law]
    return law, dot(indicator, law), dot(energy, law)


def detector(energy, indicator, prev, step, powers):
    # Reversible one-site lazy heat bath. Use the arc basis after the row
    # isometry. A walk step swaps arc ends following row-wise reflection.
    dim = len(energy)
    n = dim.bit_length()-1
    assert 1 << n == dim
    old, x, ex = path(energy, indicator, prev)
    cur, y, ey = path(energy, indicator, prev+step)
    _, mid, _ = path(energy, indicator, prev+step/2)
    assert abs(x - 2*mid + y) <= step*(ex-ey)/2 + 1e-12
    p = {}
    for i, row in enumerate(cur):
        out = 0
        for bit in range(n):
            j = i ^ (1 << bit)
            p[i,j] = cur[j] / (row+cur[j]) / (2*n)
            out += p[i,j]
        p[i,i] = 1-out
    assert all(abs(cur[i]*v - cur[j]*p[j,i]) < 1e-14 for (i,j),v in p.items())
    flow = sum(cur[i]*v for (i,j),v in p.items() if indicator[i] and not indicator[j])
    arcs = list(p)
    back = {ij:r for r,ij in enumerate(arcs)}
    roots = [sqrt(v) for v in p.values()]

    def walk(state):
        proj = [0.0]*dim
        for (i,j),a,val in zip(arcs, roots, state):
            proj[i] += a*val
        out = [0.0]*len(arcs)
        for (i,j),a,val in zip(arcs, roots, state):
            out[back[j,i]] = 2*proj[i]*a-val
        return out

    psi = [sqrt(cur[i]*v) for (i,_),v in p.items()]
    source = [sqrt(old[i]*v) for (i,_),v in p.items()]
    residual = [(indicator[i]-y)*a for (i,_),a in zip(arcs, psi)]
    assert max(abs(i-j) for i,j in zip(psi,walk(psi))) < 2e-14
    assert abs(sum((i-j)**2 for i,j in zip(residual,walk(residual))) - 2*flow) < 1e-13
    a = dot(psi, source)
    assert abs(dot(residual,source) - a*(mid-y)) < 2e-14
    assert a*a >= .5
    phase = source[:]
    for t in range(1, max(powers)+1):
        phase = walk(phase)
        if t not in powers:
            continue
        yes = [(i+j)/2 for i,j in zip(phase,source)]
        mass = dot(yes,yes)
        # Trace norm between two subnormalized rank-one density matrices.
        err = sqrt(max(0, (mass + a*a)**2 - 4*(a*dot(yes,psi))**2))
        cross = dot(residual,yes)*dot(yes,psi)
        h = dot(psi,yes)**2
        hybrid = t*sqrt(2*flow)
        assert abs(cross + (y-mid)*h) <= hybrid + 1e-12
        assert abs(cross + (y-mid)*(h-a*a)) <= err + 1e-7
        assert abs(y-mid)*a*a <= err+hybrid+1e-7
    return y-x, y-mid, err, hybrid, flow


def walk_test():
    cells = 0
    for signs in product((0,1), repeat=5):
        rows = (3,5,6,7,3)
        faults = [[((x&r).bit_count() & 1)^h for r,h in zip(rows,signs)] for x in range(8)]
        scores = list(map(sum, faults))
        for focus in ((0,1,2), (1,2,3), (2,3,4)):
            event = [int(sum(f[i] for i in focus) <= 1) for f in faults]
            cum = 0.0
            for j in range(16):
                change, right, *_ = detector(scores,event,j/5,.2,(1,3,8))
                cum += abs(change-2*right)
                cells += 3
            assert cum < .500000001
    print("actual signed walk power tests", cells)

    # Two wells with a unit field. The one-step destination is slightly
    # colder. The 64-power symmetric detector still preserves both phases.
    scores = [4*x.bit_count()*(6-x.bit_count()) + (x & 1) for x in range(64)]
    event = [int(x.bit_count() < 3) for x in range(64)]
    values = detector(scores,event,1.25,1/61,(1,16,64))
    change, right, err, hybrid, flow = values
    assert 0 < flow < 1e-15 and err > .001 and hybrid < 1e-5
    print("two-well change, half-step, trace price, hybrid, flow", *values)


if __name__ == "__main__":
    prices()
    incidence_test()
    walk_test()
