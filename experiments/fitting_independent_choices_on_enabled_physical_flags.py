"""Price correlations only when the physical guard permits a decision."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import log2
from random import Random

from fair_selector_mass_on_the_cubic_graph import cubic, linear, run
from one_affine_slice_per_guard_layer import entropy
from one_guard_readouts_by_binary_group_products import bits, truth


def binary(p):
    return entropy({i:x for i,x in enumerate([p,1-p]) if x})


def fit(g, law):
    assert sum(law.values()) == 1
    rates, seen = [], []
    for j, row in enumerate(g):
        assert not any((x >> j & 1) and not truth(row,x) for x in law)
        uses = sum(w for x,w in law.items() if truth(row,x))
        ones = sum(w for x,w in law.items() if x >> j & 1)
        seen.append(uses)
        rates.append(ones/uses if uses else F(0))
    cross = sum(float(e)*binary(r) for e,r in zip(seen,rates))
    return rates, cross-entropy(law)


def unconditioned(rates):
    d = {0:F(1)}
    for j,p in enumerate(rates):
        d = {z | b << j : w*r for z,w in d.items()
             for b,r in enumerate([1-p,p]) if r}
    return d


def transform(g, h, flips):
    def inverse(v):
        x = a = 0
        for j in reversed(range(len(g))):
            a |= truth(g[j],x) << j
            x |= (v ^ (a & flips)) & (1 << j)
        return a, linear(h,x)

    base, offset = inverse(0)
    cols = [inverse(1 << j) for j in range(len(g))]
    rows = [(sum((((a ^ base) >> j) & 1) << k for k,(a,_) in enumerate(cols)),base >> j & 1)
            for j in range(len(g))]
    assert all(not (r & ((2 << j)-1)) for j,(r,_) in enumerate(rows))
    return rows,[u ^ offset for _,u in cols],offset


def divergence(P,Q):
    return sum(float(u)*log2(u/Q[z]) for z,u in P.items())


def fitted_tapes(g, h, law):
    rates,K = fit(g, law)
    flips = sum(1 << j for j,r in enumerate(rates) if r > F(1,2))
    ng,nh,shift = transform(g,h,flips)
    prior = unconditioned(rates)
    phys, word = Counter(), {}
    reoriented = unconditioned([min(r,1-r) for r in rates])
    for z,w in prior.items():
        x,a = run(g,z)
        phys[x] += w
        word[z] = x
        v,active = run(ng,z ^ flips)
        assert active == a and v == x ^ (a & flips)
        assert linear(h,x) == shift ^ linear(nh,v)
        assert w == reoriented[z ^ flips]
    assert abs(divergence(law,phys)-K) < 1e-9
    # Fill disabled control positions from the fitted product conditionals.
    factors = {x:w/phys[x] for x,w in law.items()}
    tape = {z:w*factors[word[z]] for z,w in prior.items() if word[z] in law}
    assert sum(tape.values()) == 1 and abs(divergence(tape,prior)-K) < 1e-9
    marg = [F(0)]*len(g)
    for z,w in tape.items():
        for j in bits(z):
            marg[j] += w
    assert marg == rates
    return rates,K,phys,tape,ng,nh,shift,flips


def rare(b, r):
    # Last physical flag chooses the common mode. Its complement enables the graph arm.
    q = 1 << b
    c = q*q
    g = [(2*c,1)]*(2*b) + [(2*c,0),(0,1)]
    h = [1 << i for i in range(2*b)] + [1+q,0]
    graph = cubic(b)
    assert {x >> b for x in graph} == set(range(q))
    law = {z:r/q for z in graph}
    law.update({2*c:(1-r)/32,3*c:31*(1-r)/32})
    rates,K,phys,tape,ng,nh,offset,flips = fitted_tapes(g,h,law)
    assert rates == [F(1,2)]*(2*b)+[F(31,32),1-r] and flips == 3*c
    assert nh[-1] == nh[-2] == offset == 1+q
    assert abs(K-r*b) < 1e-9 and max(u/phys[x] for x,u in law.items()) == q
    # A fixed zero fill counts fictitious dependencies at disabled slots.
    dummy = sum(binary(sum(w for x,w in law.items() if x >> j & 1))
                for j in range(len(g))) - entropy(law)
    assert dummy > K
    filt = {x:w for x,w in phys.items() if linear(h,x) in graph}
    p = sum(filt.values())
    assert p == 1-r+r/q
    _,kpost = fit(g,{x:w/p for x,w in filt.items()})
    assert abs(kpost-b*r/(p*q)) < 1e-9 and kpost <= -log2(p)+1e-9
    # On adaptive input, retaining only the rare arm costs its actual probability r.
    selected = {x:law[x]/r for x in graph}
    _,krare = fit(g,selected)
    assert abs(krare-b) < 1e-9 and r*krare <= K+binary(r)
    assert sum(w for z,w in tape.items() if not z & (2*c)) == r
    print("b, rare, dependence, zero-filled, max ratio, product hit, refitted cost",
          b,r,round(K,8),round(dummy,6),q,p,round(kpost,8))


def weighted_sweep(law, m):
    blocks = [3,12,((1 << m)-1)^15]
    paired = {(z,z):w for z,w in law.items()}
    info = entropy(law)
    for mask in blocks:
        classes = defaultdict(dict)
        for z,w in law.items():
            classes[z & ~mask][z] = w
        info -= sum(float(sum(c.values()))*entropy(c) for c in classes.values())
        change = defaultdict(F)
        for (a,z),p in paired.items():
            row = classes[z & ~mask]
            tot = sum(row.values())
            for new,w in row.items():
                change[a,new] += p*w/tot
        paired = change
        for i in [0,1]:
            marg = Counter()
            for pair,w in paired.items():
                marg[pair[i]] += w
            assert marg == law
    direct = sum(float(w)*log2(w/(law[a]*law[z])) for (a,z),w in paired.items())
    assert abs(info-direct) < 1e-8
    return info


def cut_test():
    # Both flags free, only the first exposed on the graph through 00 and 01.
    g,h = [(0,1)]*2,[5,0]
    law = {i:F(n,100) for i,n in enumerate([69,11,11,9])}
    rates,K,prior,_,_,_,_,_ = fitted_tapes(g,h,law)
    assert rates == [F(1,5)]*2
    left = {x:u for x,u in law.items() if u <= 2*prior[x]}
    mass = sum(left.values())
    assert mass == F(91,100)
    # Remove ratio 9/4 and renormalize by 91/100.
    # The increase in mass times divergence is equivalent to this integer test.
    assert 100**91*4**9 > 91**91*9**9
    conditional = {x:u/mass for x,u in left.items()}
    assert mass*divergence(conditional,prior) > K
    print("two-bit countercontrol",K,float(mass)*divergence(conditional,prior))


def random_control():
    rng = Random(15703)
    ctr = Counter()
    for _ in range(56):
        g = [(rng.randrange(1 << (6-j)) << (j+1),rng.randrange(2)) for j in range(7)]
        h = [rng.randrange(8) for _ in g]
        table = Counter()
        for z in range(128):
            x = run(g,z)[0]
            if linear(h,x) in cubic(2):
                table[x] += rng.randrange(1,11)
        den = sum(table.values())
        law = {x:F(w,den) for x,w in table.items()}
        rates,K,_,tape,ng,nh,offset,flip = fitted_tapes(g,h,law)
        assert weighted_sweep(tape,7) <= 2*K+1e-9
        prior = unconditioned(rates)
        for t in [1,2]:
            rest = {z:w for z,w in tape.items() if w <= (1 << t)*prior[z]}
            u = sum(rest.values())
            if u:
                trimmed = {z:w/u for z,w in rest.items()}
                pay = float(u)*divergence(trimmed,prior)
                assert pay <= K-float(u)*log2(u)-float(1-u)*t+1e-9
                if pay > K+1e-9:
                    assert t == 1
                    ctr["too early"] += 1
                if t == 2:
                    assert float(u)*weighted_sweep(trimmed,7) <= 2*K+1e-9
            if u < 1:
                ctr["trims at "+str(t)] += 1
        ctr["flipped"] += bool(flip)
        # Condition only on the outside controls of the prefix.
        for k in [1,3,5,7]:
            rows = defaultdict(Counter)
            for z,w in prior.items():
                v = z ^ flip
                x = run(ng,v)[0]
                rows[v >> k][x % (1 << k)] += w
            for row in rows.values():
                den = sum(row.values())
                for x,w in row.items():
                    assert w * (1 << x.bit_count()) <= den
                    ctr["prefixes"] += 1
        assert all(linear(nh,run(ng,z ^ flip)[0]) ^ offset in cubic(2) for z in tape)
    print("seven-bit signed-law checks",ctr)
    assert ctr["flipped"] and ctr["trims at 2"] and ctr["too early"] == 5


if __name__ == "__main__":
    for width in (3,5,7):
        rare(width,F(1,16))
    rare(7,F(1,128))
    cut_test()
    random_control()
