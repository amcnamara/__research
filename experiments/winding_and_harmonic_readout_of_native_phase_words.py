"""Check local phase minima, gauge covariance, and harmonic word extraction."""
import cmath
from itertools import product
from math import cos, pi, sin, sqrt


def phase(angle):
    return cmath.exp(1j*angle)


def unit(value):
    return value / abs(value)


def cell(h, p, dplus, dminus):
    return abs(h+p+dplus)**2 + abs(h-p+dminus)**2


def reduced(angle):
    return 2*(sqrt(3-2*cos(angle))-1)**2


def check_cell():
    total = 0
    for j in range(1, 24):
        theta = 2*pi*j/24
        h = 1-phase(theta)
        p = 1j*unit(h)
        dplus, dminus = -unit(h+p), -unit(h-p)
        assert abs(cell(h,p,dplus,dminus)-reduced(theta)) < 1e-12
        for a in range(24):
            v = phase(2*pi*a/24)
            value = (abs(h+v)-1)**2 + (abs(h-v)-1)**2
            assert value + 1e-12 >= reduced(theta)
            total += 1
    return total


def layered_fixture(L):
    # A three-cycle is the regular graph within each of the L layers.
    phases = [phase(2*pi*j/L) for j in range(L) for _ in range(3)]
    gauges = [(-1 if (7*i+3) % 5 < 2 else 1) for i in range(len(phases))]
    edges = [(3*j+i, 3*((j+1)%L)+w) for j in range(L)
             for i in range(3) for w in (i,(i+1)%3,(i-1)%3)]
    raw_rows = []
    extra_phases = []
    for i,j in edges:
        p = 1j*unit(phases[i]-phases[j])
        site = len(gauges)
        sign = (-1)**site
        gauges.append(sign)
        extra_phases.append(p)
        for t in (1,-1):
            raw_rows.append(((i,gauges[i]),(j,-gauges[j]),(site,t*sign)))
    all_phases = [g*z for g,z in zip(gauges, phases+extra_phases)]
    loss_by_power = {}
    for k in range(1, 2*L+1, 2):
        losses = []
        for v in range(4*L):
            axis = phase(2*pi*(v+0.137)/(4*L))
            spins = [1 if (axis.conjugate()*z**k).real > 0 else -1 for z in all_phases]
            cost = sum(len({s*spins[i] for i,s in row}) == 1 for row in raw_rows)
            losses.append(cost)
        loss_by_power[k] = min(losses)
        if k == 1:
            assert set(losses) == {len(raw_rows)//L}
    if L % 2:
        assert loss_by_power[L] == 0
    else:
        for half in product((-1,1), repeat=L//2):
            sequence = half + tuple(-a for a in half)
            assert sum(sequence[j] != sequence[(j+1)%L] for j in range(L)) >= 2
        assert min(loss_by_power.values()) == len(raw_rows)//L
    ang = 2*pi/L
    r = sqrt(3-2*cos(ang))
    derivative2 = 4*((1-1/r)*cos(ang)+sin(ang)**2/r**3)
    step = 1e-4
    numeric = (reduced(ang+step)+reduced(ang-step)-2*reduced(ang))/step**2
    assert derivative2 > 0 and abs(numeric-derivative2) < 5e-6
    return len(raw_rows)


def corners():
    # The four patterns on a triple give nontrivial optima and arbitrary gauges.
    rows = [(1,s,t) for s,t in product((-1,1), repeat=2)]
    H = [row + tuple(int(i==j) for i in range(4)) for j,row in enumerate(rows)]
    def energy(word):
        return sum(sum(a*z for a,z in zip(row, word))**2 for row in H)
    comparison = 0
    for s in product((-1,1), repeat=7):
        E = energy(s)
        for h in product((-1,1), repeat=7):
            endpoint = [v*w for v,w in zip(s,h)]
            theta = 0.31
            z = [v*(cos(theta)+1j*w*sin(theta)) for v,w in zip(s,h)]
            full = sum(abs(sum(a*x for a,x in zip(row,z)))**2 for row in H)
            assert abs(full-E*cos(theta)**2-energy(endpoint)*sin(theta)**2) < 1e-10
            comparison += 1
    return comparison


if __name__ == '__main__':
    print(f'{check_cell()} private phase comparisons; {corners()} sign-corner interpolation checks.')
    for size in (7, 8, 9, 12):
        print(f'{size} layers, {layered_fixture(size)} native rows: winding and harmonic controls passed.')
