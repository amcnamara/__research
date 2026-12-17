"""A proper paired tag experiment on the genuine measured label.

The public procedure sees the old input and the requested address. The
small old sources here have visible pins. The comparison also includes a
long table lookup with perfect separation and exactly zero signed gain.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random
from functools import reduce
from operator import xor

from charging_an_affine_bucket_on_the_genuine_signed_pair import (
    source_for, answer, parity, H, X, chord, high, rename, relabel, ternary,
)
from choosing_one_masked_site_on_the_genuine_power_address import valid, bit
from checking_one_masked_site_against_all_old_restrictions import affine_hints
from calibrating_the_parity_on_all_balanced_public_masks import calibrated


T, R = 32, 8


def old(q,b):
    """Projected old clauses of the two full f=4 sources at 9a9e5a73d."""
    rng = Random(504)
    rows = [reduce(xor, [rng.randrange(32) for _ in range(5)]) for _ in range(5)]
    rows[0] = q
    clauses = [r for lit in (1,-2,-3,4) for r in ternary((lit,),4)]
    i,j = [v+1 for v in range(4) if q >> (v+1) & 1]
    for u,v in product(range(2), repeat=2):
        if u ^ v != b:
            clauses.extend(ternary((i * (-1)**u, j * (-1)**v),4))
    return clauses, rows


def measured(rows, x):
    return sum(answer(p,x) << i for i,p in enumerate(rows))


def selector(F, rows, U, table):
    """Tags 5..7. All remaining names are functions of the common old bits."""
    C = list(F)
    ops = []
    def wire(kind, i, j=0):
        k = 8+len(ops)
        ops.append((kind,i,j))
        if kind=="constant":
            C.extend(ternary((k if i else -k,),k))
        elif kind=="xor":
            C.extend((a*i,b*j,-a*b*k) for a,b in product((1,-1),repeat=2))
        else:
            assert kind=="and"
            C.append((-i,-j,k))
            C.extend(ternary((-k,i),k))
            C.extend(ternary((-k,j),k))
        return k

    names = []
    for p in rows:
        bits = [i+1 for i in range(4) if p>>(i+1)&1]
        k = reduce(lambda i,j:wire("xor",i,j), bits, wire("constant", p&1))
        names.append(k)
    assert len(set(map(abs,names)))==5
    for e in range(1,T):
        z = e ^ U
        tests = [a if z>>i&1 else -a for i,a in enumerate(names)]
        g = reduce(lambda i,j:wire("and",i,j),tests)
        left,right = table[e]
        first = None
        for v in range(3):
            i = 5+v
            if not (left^right)>>v&1:
                C.extend(ternary((-g,i if left>>v&1 else -i),g))
            elif first is None:
                first = i
            else:
                a = i if (left>>v ^ left>>(first-5))&1==0 else -i
                C.extend(((-g,-first,a),(-g,first,-a)))
    assert all(len(set(map(abs,c)))==3 for c in C)
    return C, ops


def common(ops, x):
    for i,(kind,u,v) in enumerate(ops):
        if kind=="constant":
            x |= u << (7+i)
            continue
        a,b = bit(x,u),bit(x,v)
        x |= (a^b if kind=="xor" else a&b) << (7+i)
    return x


def edges(rng):
    return [(rng.randrange(R),rng.randrange(R)) for _ in range(T)]


def check_print(q,b):
    F, rows = old(q,b)
    true = source_for(q,b,9)[2]
    assert measured(rows,9)==true
    assert [x for x in range(16) if valid(F,x)]==[9]
    rng = Random(1878+q)
    counts = [0]*9
    for U in range(T):
        table = edges(rng)
        C, ops = selector(F,rows,U,table)
        perm, signed = rename(7+len(ops),C,rng)
        admitted = []
        for x in range(16):
            u = common(ops,x)
            for t in range(R):
                if valid(signed,relabel(u | t<<4,perm)):
                    admitted.append((x,t))
        assert admitted == [(9,t) for t in sorted(set(table[true^U]) if U!=true else range(R))]
        if len(admitted)==2:
            # Both endpoint rules separate using the measured register of
            # this word or using only the public forces respectively.
            pins = affine_hints(4,F)
            fixed = sum(pins[i]<<(i-1) for i in pins)
            for mode in ("forced","lookup"):
                kept = 0
                for x,tag in admitted:
                    idx = U ^ measured(rows, fixed if mode=="forced" else x)
                    kept += int(bool(x&1) and tag==table[idx][0])
                assert kept==1
        counts[len(admitted)] += 1
    print("true, names, clauses, one/two/all",true,7+len(ops),len(C),
          counts[1],counts[2],counts[8])


def coefficients(F, rows, Z, batch, mode):
    """No hidden inputs. Exact Walsh coefficients for the one old tap.

    The output cut selects one tag only when the common first bit is one.
    For the pinned control find the index using an explicit public forced bit
    procedure. For the long lookup use the measured register on the word.
    """
    if mode=="forced":
        v = affine_hints(4,F)
        assert set(v)==set(range(1,5))
        state = measured(rows,sum(v[i]<<(i-1) for i in v))
    else:
        assert mode=="lookup"
        state = Z
    acc = 0
    for e,table in batch:
        U = Z ^ e
        chosen = table[U ^ state][0]
        left,right = table[e]
        hit = (chosen==left) ^ (chosen==right)
        acc += R*R*hit - 2*(R-1)
    # p(0)=0, p(1)=acc/(B R^2), normalized Walsh coefficients.
    c = Q(acc,2*len(batch)*R*R)
    return c,-c


def batch_test(q,b):
    F, rows = old(q,b)
    rng = Random(904)
    batch = [(rng.randrange(T),edges(rng)) for _ in range(4096)]
    true = source_for(q,b,9)[2]
    for mode in ("forced","lookup"):
        series = []
        for Z in range(T):
            a,d = coefficients(F,rows,Z,batch,mode)
            # Here the squared L2 charge with D=2 has the same square root.
            assert (abs(a)+abs(d))**2 == 2*(a*a+d*d)
            series.append(min(1,abs(a)+abs(d)))
        # LP variant. One hidden coin mu in [0,1] is shared by every
        # repeated intervention, with edge response mu * hit. The maximum
        # is at mu=1. Charge each actual endpoint pair before centering.
        lp = []
        for Z in range(T):
            c,d = coefficients(F,rows,Z,batch,mode)
            rate = (c-d) + Q(2*(R-1),R*R)
            assert 0 <= rate <= 1
            lp.append(rate)
        print(mode, "LP true, synthetic, gap",lp[true],sum(lp)/T,lp[true]-sum(lp)/T)
        gap = series[true]-sum(series)/T
        if mode=="forced":
            assert gap > Q(3,5) and lp[true]-sum(lp)/T > Q(3,5)
        else:
            assert len(set(series))==len(set(lp))==1 and gap==0
        print(mode, "address, true and synthetic, gain",true,series[true],sum(series)/T,gap)
    # For distinct labels the two independent edge cells have centered mean 0.
    total = 0
    for i,j,k in product(range(R),repeat=3):
        total += R*R*((i==k)^(j==k))-2*(R-1)
    assert total==0
    # Under a uniform candidate, intervention values and candidate are independent.
    seen = {(z,z^e) for e in range(T) for z in range(T)}
    assert len(seen)==T*T


def charge_calibration():
    # The public eight changes serve as tag signatures. The law prices a
    # star at their known gain. Requiring all edges changes the score.
    V = [chord(high(H,x)) for x in X]
    law = calibrated(tuple(1<<i for i in range(8)),V,2)
    m = 1 << law.width
    def rate(v):
        left = 0
        ok = 0
        for a,c in enumerate(law.cdf):
            if parity(a & v):
                ok += c-left
            left = c
        return Q(ok,m) + (Q(m-left,2*m) if v else 0)
    star = set(rate(v) for v in V)
    complete = sum(rate(u^v) for u,v in product(V,repeat=2))/(R*R)
    assert star=={Q(10134233,16777216)}
    assert complete <= Q(1,2)
    print("calibrated star and independent tag pair",star.pop(),complete)


def sharing():
    # Two coordinate cuts on four tags, mixed by a single hidden number.
    # Uniform endpoints give independent fair disagreements of these cuts.
    # One hidden number per intervention can fit every nonloop edge.
    from math import comb
    for b in (1,2,3,4,16,256):
        den = b*4**b
        exact = Q(sum(max(i,j)*comb(b,i)*comb(b,j)
                      for i,j in product(range(b+1),repeat=2)),den)
        assert exact==Q(1,2)+Q(comb(2*b,b),2*4**b)
        if b<=4:
            shared = fresh = 0
            for edges in product(range(16),repeat=b):
                diff = [e//4 ^ e%4 for e in edges]
                shared += max(sum(t&1 for t in diff),sum(t>>1 for t in diff))
                fresh += sum(bool(t) for t in diff)
            assert Q(shared,b*16**b)==exact
            assert Q(fresh,b*16**b)==Q(3,4)
        print("batch, shared LP, independent LP",b,round(float(exact),6),0.75)


if __name__=="__main__":
    for p,b in ((6,1),(12,0)):
        check_print(p,b)
        batch_test(p,b)
    charge_calibration()
    sharing()
