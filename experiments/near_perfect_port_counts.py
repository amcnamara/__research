"""Native perfect and one-port-defect words, with a bounded-degree routed control."""

from collections import Counter
from fractions import Fraction
from itertools import product


def gate_table():
    # External inputs a,b. New sites (c,p,q,r) include both XNOR c and NOR q.
    table = {}
    for a, b in product(range(2), repeat=2):
        fills = [(c,p,q,r) for c,p,q,r in product(range(2), repeat=4)
                 if q+a+p == q+b+r == c+p+r == 1]
        assert len(fills) == 1
        c,p,q,r = fills[0]
        assert c == int(a == b) and q == int(not (a or b))
        table[a,b] = fills[0]
    return table


TABLE = gate_table()
ZERO_FILL = [(z,p,w,y) for z,p,w,y in product(range(2), repeat=4)
             if p+z+w == p+w+y == p+y+z == 1]
assert ZERO_FILL == [(0,1,0,0)]


class Native:
    def __init__(self, inputs):
        self.inputs = self.n = inputs
        self.rows = []
        self.ops = []

    def new(self, count):
        sites = tuple(range(self.n, self.n + count))
        self.n += count
        return sites

    def gate(self, a, b):
        c,p,q,r = self.new(4)
        self.rows.extend([(q,a,p), (q,b,r), (c,p,r)])
        self.ops.append(('gate', (a,b), (c,p,q,r)))
        return c,q

    def zero(self):
        z,p,w,y = self.new(4)
        self.rows.extend([(p,z,w), (p,w,y), (p,y,z)])
        self.ops.append(('zero', (), (z,p,w,y)))
        return z

    def copy(self, source):
        # Private zeroes keep their physical degrees at most three.
        d,target = self.new(2)
        self.rows.extend([(d, source, self.zero()), (target, d, self.zero())])
        self.ops.append(('copy', (source,), (d,target)))
        return target

    def cross(self, a, b):
        c,_ = self.gate(a,b)
        d,_ = self.gate(b,c)
        e,_ = self.gate(a,c)
        return e,d  # the two tracks have exchanged positions

    def extend(self, inputs):
        assert len(inputs) == self.inputs
        w = list(inputs) + [None] * (self.n-self.inputs)
        for kind, ins, outs in self.ops:
            vals = tuple(w[i] for i in ins)
            if kind == 'gate':
                filling = TABLE[vals]
            elif kind == 'zero':
                filling = ZERO_FILL[0]
            else:
                x, = vals
                filling = (1-x,x)
            for i,b in zip(outs,filling):
                assert w[i] is None
                w[i] = b
        assert all(x in (0,1) for x in w)
        return w


def verifier(j, yes):
    # Raw t,x,y_1,...,y_j,z. YES uses F(x)=x; NO uses F(x)=false.
    z = j+2
    f = Native(z+1)
    agree, neither = f.gate(0,1)
    accepted = agree if yes else neither
    for y in range(2,2+j):
        _, reverse = f.gate(accepted, accepted)
        _, accepted = f.gate(reverse, y)
    _, neither = f.gate(accepted,z)
    _, out = f.gate(neither,neither)
    f.rows.append((out,z,f.zero()))
    assert all(len(set(row)) == 3 for row in f.rows)
    return f


def route(original):
    # Draw grouped variable ports on the left and grouped clause ports on the
    # right. Transpose neighboring tracks; each local disk is the nine-row swap.
    new = Native(original.n)
    positions = [(i,h) for i in range(len(original.rows)) for h in range(3)]
    grouped = sorted(positions, key=lambda p: original.rows[p[0]][p[1]])
    wires = {}
    previous = None
    for p in grouped:
        var = original.rows[p[0]][p[1]]
        spine = var if previous != var else new.copy(spine)
        wires[p] = new.copy(spine)
        previous = var
    swaps = 0
    for dest, pos in enumerate(positions):
        index = grouped.index(pos)
        while index > dest:
            left,right = grouped[index-1:index+1]
            wires[right],wires[left] = new.cross(wires[left],wires[right])
            grouped[index-1:index+1] = [right,left]
            swaps += 1
            index -= 1
    assert grouped == positions and swaps > 0
    for i in range(len(original.rows)):
        new.rows.append(tuple(wires[i,h] for h in range(3)))
    degree = Counter(v for row in new.rows for v in row)
    assert len(degree) == new.n and max(degree.values()) <= 3
    assert all(len(set(row)) == 3 for row in new.rows)
    return new, swaps


def profile(f, w):
    counts = Counter(sum(w[i] for i in row) for row in f.rows)
    assert counts[1] >= len(f.rows)-1
    return counts


def check(j, yes, routed=False):
    f = verifier(j, yes)
    compiled, swaps = route(f) if routed else (None, 0)
    raw_words = 2**(j+2)
    perfect = vacancy = excess = invalid_count = 0
    for t,x,*padding in product(range(2), repeat=j+2):
        valid = not any(padding) and ((not t and not x) or (t and yes and x))
        invalid_count += int(not valid)
        for z in (0,1):
            w = f.extend([t,x,*padding,z])
            counts = profile(f,w)
            final = int(valid or z)+z
            assert counts == Counter([1]*(len(f.rows)-1) + [final])
            assert sum(d*qty for d,qty in counts.items()) == len(f.rows) + final-1
            assert sum((d-1)**2*qty for d,qty in counts.items()) == (final-1)**2
            if compiled:
                cw = compiled.extend(w)
                assert cw[:f.n] == w
                assert profile(compiled,cw) == Counter([1]*(len(compiled.rows)-1) + [final])
            perfect += final == 1
            vacancy += final == 0
            excess += final == 2
    assert perfect == (2 if yes else 1)
    assert invalid_count == vacancy == raw_words - perfect
    assert excess == raw_words  # valid raw words also give an excess at z=1
    for activity in (1, j+1, (j+1)**2):
        # Score by total occupied ports, increasing on packings, decreasing on
        # covers. The defect/perfect weight ratio loses exactly one activity.
        lower = Fraction(2**j-1, activity)
        assert Fraction(vacancy,perfect*activity) >= lower
        assert Fraction(excess,perfect*activity) >= lower
        # These honest states alone give an upper bound on perfect probability
        # in each full one-sided ensemble, irrespective of other physical fills.
        for defects in (vacancy,excess):
            assert Fraction(perfect*activity, perfect*activity+defects) <= 1/(1+lower)
    if compiled:
        print(f'Planar adjacent-swap control: {swaps} swaps, {compiled.n:,} sites, '
              f'{len(compiled.rows):,} proper rows, maximum occurrence three')
    return perfect,vacancy,excess


if __name__ == '__main__':
    for j in range(1,5):
        y = check(j,True,routed=(j==1))
        n = check(j,False)
        print(f'{j} nuisance bits, honest counts (perfect, vacancy, excess): YES {y}, NO {n}')
