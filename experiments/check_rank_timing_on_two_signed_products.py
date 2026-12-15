"""Tests of a conditional classical reader. It sees public clauses and seeds only.

Tick counts below are final one-tick differences after a padded circuit
schedule. They are not host CPU timings. The rank test is a real restricted
example. It has no postulated guarantee on arbitrary formulas.
"""
from collections import Counter
from copy import copy
from fractions import Fraction
from itertools import product
from random import Random

from check_a_signed_answer_without_the_selecting_polynomial import words
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity
from reading_a_surviving_bit_by_splitting_public_multiplication_maps import (
    Closure, header, support)
from recovering_a_witness_from_an_unsigned_public_duration import (
    Axis, answer, gl, ok, once, pair_chart, power_chart, scoped, walsh)


def formula(good):
    return [tuple(-(i+1) if (x >> i)&1 else i+1 for i in range(3))
            for x in range(8) if x not in good]


def setup(chart):
    p = HashBody(chart.length, chart.rows)
    u = p.history(1,4,[0]*(p.q-1),0,0)
    reader = Duration(chart.length,public_rows(p,None,u))
    return p, reader


class Duration:
    """The observer receives signed public positions, with shared immutable suffix.

    Read only cumulative dimensions, or whether the source projection of
    the mask is nonconstant. No joint kernel split, root guess or solution.
    """
    def __init__(self,n,arms):
        self.p = p = header(n,arms)[0]
        self.base = base = Closure(n,3)
        for row in p.source:
            base.add(base.failure(row))
        self.cache = {}
        # A small control with all names (and their products) reducible
        # to degree one. Outside this condition the test can decline.
        assert len(set(base.dims()[1:])) == 1
        self.ports = []
        vals = [0]*(p.mark+1)

        def bit(i):
            return vals[abs(i)] ^ int(i < 0)

        def mult(u,v):
            out = 0
            for i in support(u):
                out ^= v if not i else base.mul(v,i-1)
            return base.reduce(out)

        for op in p.ops:
            if op[0] == "true":
                v = base.reduce(1)
                if not v:
                    self.keep = False
                    return
            elif op[0] == "guess":
                v = base.reduce(2 << op[2])
            else:
                kind,a,b = op
                if kind == "and" and p.start < a <= p.start+p.D:
                    self.ports.append(bit(b))
                v = mult(bit(a),bit(b)) if kind == "and" else bit(a) ^ bit(b)
            vals.append(v)
        self.keep = True
        assert len(self.ports)==p.D

    def dimension(self, eq):
        key = self.base.reduce(eq)
        if key not in self.cache:
            c = copy(self.base)
            c.pivots = c.pivots.copy()
            c.add(key)
            self.cache[key] = c.dims()[1]
        return self.cache[key]

    def pulse(self, hist, *, terminal=False):
        if not self.keep:
            return 1
        p = self.p
        def pack(a,b):
            return sum(hist[a+j] << j for j in range(b))
        w = p.width_bits
        if terminal:
            v = 0
            for i in support(pack(p.start,p.D)):
                v ^= self.ports[i]
            return -1 if v > 1 else 1
        if pack(0,w) != 1 or pack(w,w)<4:
            return 1
        return (-1)**self.dimension(pack(2*w,p.names+1))


def all_modes(chart, expected):
    # Check decoder independently on the full span of both charts.
    f, obs = setup(chart)
    ys = words(chart.length,chart.rows)
    assert len(ys) == 2*len(expected)
    d = f.D
    checks = 0
    for terminal in (False,True):
        tags = ([f.field.tag(y,f.t) | (1 << d) for y in ys] if terminal
                else [1+2*y for y in ys])
        for i in range(1,1<<len(ys)):
            mode = 0
            selected = set()
            for j in support(i):
                mode ^= tags[j]
                selected.add(ys[j]&7)
            got = set(chart.decode(mode,mask=terminal))
            assert got and got <= selected
            checks += 1
    print("local modes", f.names, f.n, len(f.base), len(ys), checks)
    return f,obs,ys


def clean_trial(p,ys,history,live):
    bset = set()
    arms = public_rows(p,None,history)
    for y in ys:
        for b in range(2):
            word = p.complete(history,b,[y])
            accepted = verify(p,history,b,arms[b],word)
            if accepted:
                assert y in live
                bset.add(b)
    assert bool(bset)==bool(live)
    return len(bset)


def row_and_mask():
    rng = Random(563)
    chart = pair_chart(3,formula([5]))
    p,obs,ys = all_modes(chart,[5])
    A = [rng.getrandbits(p.names+1) for _ in range(p.q-1)]
    h = rng.getrandbits(p.D)
    # The second control changes just the coefficient of u.
    u = 1 << (1+chart.n)
    first = 0
    tests = Counter()
    for z,flip in product(range(2),repeat=2):
        axis = Axis(chart,p,(1,4,A,h ^ (u if flip else 0),z),first)
        recorded = []
        for c in range(1 << axis.d):
            hist = axis.history(c)
            live = [y for y in ys if parity((1+2*y)&c)==0]
            value = obs.pulse(hist)
            assert value == (-1)**len(live)
            recorded.append(value)
            bset = {z ^ parity(p.field.tag(y,p.t) & (h ^ (u if flip else 0))) for y in live}
            key = 'dead' if not live else 'flex' if len(bset)==2 else str(next(iter(bset)))
            if (len(live),key) not in tests:
                assert clean_trial(p,ys,hist,live)==len(bset)
            tests[len(live),key] += 1
        spectrum = [(i,z) for i,z in enumerate(walsh(recorded)) if z]
        assert spectrum==[((ys[0]^ys[1])<<1,256)]
        assert axis.yield_words(spectrum[0][0])==[5]
    assert sorted(tests.values())==[64,64,128,256,256,256]
    print("all row settings", tests, spectrum)
    # A completely sign-symmetric observation on a fresh terminal mask.
    node = Axis(chart,p,(1,4,A,h,0),p.q-1)
    target = p.field.tag(ys[0],p.t)^p.field.tag(ys[1],p.t)
    stats = Counter()
    def pulse(hist):
        nonlocal stats
        z = hist[-1]
        v = obs.pulse(hist,terminal=True)
        stats[z] += 1
        return v
    modes = gl(node,pulse,1,rng)
    assert target in modes and node.yield_words(target)==[5]
    print("terminal axis",node.d,stats, target)
    # Same witness, delete the products. The sole frequency tells only
    # the already public position of the free bit.
    bare = pair_chart(3,formula([5]),bare=True)
    pb,raw = setup(bare)
    node = Axis(bare,pb,(1,4,[0]*(pb.q-1),0,0),0)
    plain = walsh([raw.pulse(node.history(h)) for h in range(1 << node.d)])
    assert [(j,k) for j,k in enumerate(plain) if k]==[(16,32)]
    print("without products",[(j,k) for j,k in enumerate(plain) if k])


def multiple():
    rng = Random(415)
    good = (0,3)
    c = power_chart(3,formula(good))
    p,obs,ys = all_modes(c,good)
    data = (1,4,[rng.getrandbits(c.length+1) for _ in range(p.q-1)],
            rng.getrandbits(p.D),1)
    node = Axis(c,p,data,0)
    tag = 0
    for y in ys:
        tag ^= 2*y+1
    assert not tag & 1
    def measure(hist):
        a = sum(b << j for j,b in enumerate(hist[2*p.width_bits:][:node.d]))
        t = obs.pulse(hist)
        assert t == (-1)**parity(tag & a)
        return t
    modes = gl(node,measure,Fraction(1,2),rng)
    assert tag in modes
    assert any(x in good for x in c.decode(tag))
    print("four-word pulse",tag,sorted(c.decode(tag)),len(obs.cache))
    # Check all ordinary affine right sides after compiling the outer
    # request into proper clauses without changing its true count.
    for a in range(16):
        n, rows = scoped(3,formula(good),[a])
        assert words(n,rows) == [x for x in good if not parity((1+2*x) & a)]
    # Larger literal inner compiler, before the outer expansion.
    c = power_chart(4,formula([5]))
    p = HashBody(5,c.clauses)
    actual = []
    for i in range(32):
        y = sum(v << j for j,v in enumerate(p.complete((0,)*p.prefix,0,[i])))
        assert c.project(1+2*y)==p.field.tag(i,p.t)
        assert ok(c.rows,y)==(i&7==5)
        if i&7==5:
            actual.append(1+2*y)
    assert sorted(c.decode(actual[0]^actual[3]))==[5,13]
    print("pinned inner chart",c.length,len(c.rows),len(actual))


def restore():
    rng = Random(1011)
    p = HashBody(3,formula((0,5)))
    totals = Counter()
    def by_time(n,cs):
        # Chosen axis for the physical discriminator. The general random
        # axis wrapper is tested separately below.
        chart = pair_chart(n,cs)
        b,obs = setup(chart)
        node = Axis(chart,b,(1,4,[0]*(b.q-1),rng.getrandbits(b.D),0),0)
        modes = gl(node,obs.pulse,1,rng)
        return next((x for j in sorted(modes) for x in node.yield_words(j)),None)

    for a,z in product((2,3,1),range(2)):
        h = 2
        hist = p.history(1,4,[a]+[0]*(p.q-2),h,z)
        b,x = answer(3,public_rows(p,None,hist),by_time,rng)
        if a == 1:
            assert x is None
        else:
            assert x==(0 if a==2 else 5) and b==z^(x & 1)
        totals[x,b]+=1
    print("external outcomes",totals)

    c = pair_chart(3,formula([5]))
    reader,obs = setup(c)
    def simulate(n,arms,cap):
        assert n==reader.names
        hist = tuple(a-1 for _,a,_ in arms[0][:reader.prefix])
        return min(cap+1,2+int(obs.pulse(hist,terminal=True)<0))
    # Fixed tape 10 selected to hit the terminal axis and an odd key.
    # Tape 7 misses. No success-rate estimate from these two tapes.
    ans = [once(c,simulate,3,1,Random(j)) for j in (7,10)]
    print("selected tapes",ans)
    assert ans==[None,5]


if __name__ == "__main__":
    row_and_mask()
    multiple()
    restore()
