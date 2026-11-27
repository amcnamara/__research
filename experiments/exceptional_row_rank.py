"""Exact rank and pin-branch controls on a native planar XNOR and ladder."""

from fractions import Fraction
from itertools import product


def independent(rows):
    """Return original indices of a maximal independent row set over Q."""
    basis = {}
    chosen = []
    for i, row in enumerate(rows):
        row = {j: Fraction(v) for j,v in row.items() if v}
        while row:
            j = min(row)
            if j not in basis:
                a = row[j]
                basis[j] = {h: v/a for h,v in row.items()}
                chosen.append(i)
                break
            a = row[j]
            for h,v in basis[j].items():
                w = row.get(h, 0)-a*v
                if w:
                    row[h] = w
                else:
                    row.pop(h, None)
    return chosen


def bit(word, i):
    return (word >> i) & 1


def residual(test, word):
    kind, sites = test
    if kind == 'equal':
        return bit(word,sites[0])-bit(word,sites[1])
    return sum(bit(word,i) for i in sites)-1


def patterns(test):
    kind, sites = test
    if kind == 'equal':
        return [[(i,b) for i in sites] for b in range(2)]
    return [[(i,int(i==owner)) for i in sites] for owner in sites]


def filtered(words, pins):
    return {word for word in words if all(bit(word,i)==b for i,b in pins)}


def branch(words, tests, dummy):
    assert dummy in words and all(residual(t,dummy) == 0 for t in tests)
    vertices = sorted(words)
    directions = [{j: residual(t,w) for j,w in enumerate(vertices)} for t in tests]
    basis = independent(directions)
    recovered = set()
    branches = 0
    for decisions in product(*(patterns(tests[i]) for i in basis)):
        candidates = filtered(words,[p for row in decisions for p in row])
        assert all(all(residual(t,w) == 0 for t in tests) for w in candidates)
        assert not candidates.intersection(recovered)
        recovered.update(candidates)
        branches += 1
    return recovered, basis, branches


def row_form(sites):
    return {i: 1 for i in sites}


class Ladder:
    def __init__(self, length):
        self.n = 6
        self.x = [0]+self.new(length-1)
        self.b = self.new(length)
        self.retained = []
        self.pins = []
        self.rails = []
        for line in [self.x,self.b]:
            for a,b in zip(line,line[1:]):
                d, = self.new(1)
                self.retained += [(a,d,self.zero()), (b,d,self.zero())]
                self.rails.append((a,b,d))
        self.disk = [(0,3,4),(1,4,5),(2,5,3)]
        self.rungs = [(x,b,self.zero()) for x,b in zip(self.x,self.b)]
        self.tests = [('one',row) for row in self.disk+self.rungs]
        assert all(len(set(row)) == 3 for row in self.retained+self.rungs+self.disk)

    def new(self, n):
        sites = list(range(self.n,self.n+n))
        self.n += n
        return sites

    def zero(self):
        z,p,w,y = self.new(4)
        self.retained.extend([(p,z,w),(p,w,y),(p,y,z)])
        self.pins.append((z,p,w,y))
        return z

    def fill(self, active, flags, rungs):
        assert len(flags) == len(rungs) == len(self.x) and flags[0] == active[0]
        if len(set(flags)) != 1 or len(set(rungs)) != 1:
            return None
        truth = {i for i,b in enumerate(active) if b}
        truth.update(i for i,b in zip(self.x,flags) if b)
        truth.update(i for i,b in zip(self.b,rungs) if b)
        for a,b,d in self.rails:
            assert (a in truth) == (b in truth)
            if a not in truth:
                truth.add(d)
        truth.update(p for z,p,w,y in self.pins)
        return sum(1<<i for i in truth)

    def vertices(self):
        n = len(self.x)
        return {self.fill(a,[a[0]]*n,[b]*n)
                for a in product(range(2), repeat=6) for b in range(2)}

    def independent_answers(self):
        # Direct enumeration of the six disk coordinates and each former
        # source rail separately; no use of the residual basis or its pins.
        n = len(self.x)
        answers = set()
        for a in product(range(2),repeat=6):
            if any(sum(a[i] for i in row) != 1 for row in self.disk):
                continue
            for rest in product(range(2),repeat=(n-1 if n<=4 else 0)):
                xs = (a[0],)+rest if n<=4 else (a[0],)*n
                bs = [1-x for x in xs]
                w = self.fill(a,xs,bs)
                if w is not None:
                    answers.add(w)
        return answers


def check_ladder(n):
    f = Ladder(n)
    vertices = f.vertices()
    assert len(vertices) == 128
    assert all(all(residual(('one',row),w)==0 for row in f.retained) for w in vertices)
    honest = f.independent_answers()
    assert len(honest) == 4
    dummy = next(w for w in honest if bit(w,0)==bit(w,1)==0)
    answers, basis, count = branch(vertices, f.tests, dummy)
    assert answers == honest and basis == [0,1,2,3] and count == 81
    assert {bit(w,0) for w in answers} == {0,1}
    # Raw non-Boolean affine equations have independent directions at each pin:
    # rank difference computes the rank of residuals on that affine space.
    retained_forms = [row_form(row) for row in f.retained]
    full_forms = retained_forms + [row_form(row) for row in f.disk+f.rungs]
    raw = len(independent(full_forms))-len(independent(retained_forms))
    assert raw == n+3
    if n==1:
        raw_candidates = {w for w in range(1<<f.n)
                          if all((sum(bit(w,i) for i in row)==1) for row in f.retained)}
        assert raw_candidates == vertices
        assert {w for w in raw_candidates if all(residual(t,w)==0 for t in f.tests)} == honest
    # Compare actual named pins and a signed linear objective, including empty fibers.
    probes = (0,1,2,f.x[-1],f.b[-1],f.rungs[-1][-1])
    for i in probes:
        for j in probes:
            for u,v in product(range(2),repeat=2):
                pins = [(i,u),(j,v)]
                score = lambda w: sum(((h%5)-2)*bit(w,h) for h in range(f.n))
                a = filtered(answers,pins)
                b = filtered(honest,pins)
                assert a == b
                assert max(map(score,a),default=None) == max(map(score,b),default=None)
    # With exact binary copy equalities as the only exceptional rows their
    # number grows, but the common rail bits have just one glue direction.
    glue = [('equal',(x,b)) for x,b in zip(f.x,f.b)]
    candidates, glue_basis, glue_branches = branch(vertices,glue,min(w for w in vertices if bit(w,0)==bit(w,f.b[0])))
    assert len(glue_basis)==1 and glue_branches==2
    assert candidates == {w for w in vertices if bit(w,0)==bit(w,f.b[0])}
    return raw


def minor():
    # Vary the three XNOR boundary values over R, respecting the whole
    # ladder by extending the X rail constantly and the B rail oppositely.
    # Private coordinates below are derivatives, so B varies by -x.
    def values(x,y,z):
        return [x,y,z,Fraction(-x+y-z,2),Fraction(-x-y+z,2),Fraction(x-y-z,2)]
    columns = [values(1,0,0),values(0,1,0),values(0,0,1)]
    for w in columns:
        assert all(sum(w[i] for i in row)==0 for row in [(0,3,4),(1,4,5),(2,5,3)])
        assert w[0]+(-w[0]) == 0
    # Contract accumulation on z, retain x,y,p,q in the dual representation.
    a,b = columns[:2]
    dirs = [(a[j],b[j]) for j in [0,1,3,4]]
    assert all(u[0]*v[1] != u[1]*v[0] for i,u in enumerate(dirs) for v in dirs[:i])


def omitted_pin_rows():
    # Order is (p,z,u,v); z remains the same as on the unique perfect lift.
    rows = [(0,1,2), (0,2,3), (0,3,1)]
    faults = []
    for omitted in range(3):
        witnesses = [w for w in product(range(2), repeat=4) if w[1]==0
                     and [i for i,row in enumerate(rows) if sum(w[j] for j in row)!=1]
                     == [omitted]]
        assert len(witnesses) == 1
        w, = witnesses
        faults.append((w,sum(w[j] for j in rows[omitted])-1))
    assert [gap for w,gap in faults] == [-1,1,-1]
    return faults


if __name__ == '__main__':
    fills = [(z,p,w,y) for z,p,w,y in product(range(2),repeat=4)
             if p+z+w==p+w+y==p+y+z==1]
    assert fills == [(0,1,0,0)]
    print("Single omitted zero-pin row witnesses (p,z,u,v) and residuals:", omitted_pin_rows())
    minor()
    for n in (1,2,4,16):
        raw = check_ladder(n)
        print(f'{n} rungs: {raw} raw directions, true rank 4, '
              '4 native words, 81 owner branches; glue-only rank 1, 2 branches')
