"""An XOR of three private mask pieces, with two named correction bits.

Vary a full product column in the first reserved chain. Source pins vary
independently. All remaining choices are fixed for these finite tests.
--print checks the coupled endpoint score against both full signed words.
"""
from fractions import Fraction
from itertools import product
from random import Random
from sys import argv
from unittest.mock import patch

from paying_for_one_direction_of_a_planted_clause_test import (
    admissible, bit, folded, project, signed_pair, signs, table, tap)


P = D = 3
SIZE = 1 << D
COUNT = SIZE**P
WIDTH = P*(D-1)+1
RANGE = 1 << WIDTH
DATA = list(product(range(SIZE),repeat=P))


def multiply(x,y):
    return table([x << i for i in range(y.bit_length())])[y]


def polynomial(x):
    return multiply(multiply(x[0],x[1]),x[2])


def old(x):
    # Pin every row bit using four proper clauses. Build a binary
    # polynomial product from unique AND and XOR gates.
    n = P*D
    w = sum(v << (D*i) for i,v in enumerate(x))
    rows = []
    for i in range(n):
        a = 1 << i
        b,c = 1 << ((i+1) % n),1 << ((i+2) % n)
        rows.extend((a|b|c,(a & ~w)|f) for f in table([b,c]))

    def gate(a,b,xor):
        nonlocal n,w
        c = 1 << n
        n += 1
        assert a != b

        def value(y):
            u,v = bool(a & y),bool(b & y)
            return u ^ v if xor else u and v
        w |= c*value(w)
        rows.extend((a|b|c,f) for f in table([a,b,c]) if bool(c & f) != value(f))
        return c

    r = [1 << i for i in range(D)]
    for j in range(1,P):
        out = []
        for k in range(len(r)+D-1):
            terms = [gate(b, 1 << (j*D+k-i),False) for i,b in enumerate(r)
                     if 0 <= k-i < D]
            acc = terms[0]
            for v in terms[1:]:
                acc = gate(acc,v,True)
            out.append(acc)
        r = out
    assert project(r,w) == polynomial(x)
    assert all(d.bit_count() == 3 and (w & d) != f for d,f in rows)
    return n,w,rows,r


def cubes():
    # All paired row samples and the Fourier transform of their product.
    polys = {x:polynomial(x) for x in DATA}
    values = [0]*RANGE
    corners = list(product((0,1),repeat=P))
    for a in DATA:
        for b in DATA:
            flip = 0
            pairs = list(zip(a,b))
            for z in corners:
                flip ^= polys[tuple(pair[i] for pair,i in zip(pairs,z))]
            assert flip == polys[tuple(u^v for u,v in pairs)]
            assert (flip == 0) == any(u==v for u,v in pairs)
            values[flip] += 1
    order = COUNT**2
    moment = [sum(c*signs(q & f) for f,c in enumerate(values)) for q in range(RANGE)]
    collision = Fraction(values[0],order)
    assert min(moment) >= 0
    assert Fraction(sum(moment),RANGE*order) == collision == 1-Fraction(SIZE-1,SIZE)**P
    # A stored sign can be requested after seeing the reserved mask.
    # With all addresses free the request h=q cancels the whole phase.
    for count in [1,2,8,RANGE]:
        price = Fraction(sum(max(moment[q ^ h] for h in range(count))
                             for q in range(RANGE)),RANGE*order)
        assert price <= count*collision
        if count==1:
            assert price == collision
        if count==RANGE:
            assert price == 1
        print("cube tests, dictionary, selected moment",order,count,price)
    return moment


def public():
    x = (6,3,5)
    n,w,rows,r = old(x)
    rng = Random(1901)
    layout = [[rng.getrandbits(n+1) for _ in range(5)] for _ in range(5)]
    # Fix a print at which the first late trial is distinct. In the
    # variation below this low map stays fixed even on losing addresses.
    for j, incorrect in enumerate(folded(layout)):
        layout[j][2] ^= bit(incorrect & (2*w+1)) ^ int(j==0)
    assert project(folded(layout),2*w+1)==1
    h = admissible()
    with patch.object(tap,"PAD",16), patch.object(tap,"make_source",
            lambda: ([],tap.X[1],1,8)):
        _,_,fields = tap.build(h,seed=742)
    packed = [fields[tap.X[z&7]][z>>3] for z in range(32)]
    assert packed[1].bit_count()==4
    print("old sites, clauses, product positions, distinct",
          n,len(rows),[v.bit_length() for v in r],sum(t.bit_count()==4 for t in packed))

    # Each party sees two pin rows and the whole challenge. It can
    # vary every mask coefficient with those data.
    local = [[rng.randrange(256) for _ in range(RANGE*SIZE**2)] for _ in range(P)]

    def mask(x,q):
        u = 0
        for j in range(P):
            a,b = x[(j+1)%P],x[(j+2)%P]
            u ^= local[j][(q*SIZE+a)*SIZE+b]
        return u

    # First internal share (not the reserved final share) times one
    # late diagonal. The first bit may depend on all hidden pin rows.
    def score(early,m,z):
        y = packed[z]
        return 0 if y.bit_count()!=4 else signs(y & (m ^ (early << 1)))

    early = bit(layout[0][0] & (2*w+1))
    actual = score(early,mask(x,0),1)
    if "--print" in argv:
        original_build, original_label = tap.build,tap.relabel
        words, last = [], {}

        def observe(h,seed):
            a,b,c = original_build(h,seed)
            assert c==fields
            last["bits"] = [a.tags[i,i] for i in range(8)]
            return a,b,c

        def read_word(y,perm):
            v = original_label(y,perm)
            diagonal = [tap.bit(v,perm[a]) for a in last["bits"]]
            e = tap.bit(v,perm[9+tap.B+2*n+5])
            assert e==early
            words.append(bit(sum(t << i for i,t in enumerate(diagonal)) & mask(x,0))
                         ^ (e & diagonal[1]))
            return v
        with patch.object(tap,"generator",lambda: h),patch.object(tap,"build",observe), \
                patch.object(tap,"relabel",read_word):
            signed_pair(rows,n,w,layout,1)
        assert len(words)==2 and signs(words[0]^words[1])==actual
        print("physical correction, two answers, signed score",early,words,actual)
    return layout,mask,score


def scores(layout,mask,score,moment):
    selected = 0
    profiles = [0,0,0]
    patterns = []
    numerators, starts = [], []
    for x in DATA:
        n,w,rows,r = old(x)
        actual = synthetic = reused = 0
        w = 2*w+1
        early = bit(layout[0][0] & w)
        start = project(folded(layout),w)
        starts.append(start)
        for q,delta in enumerate(table(r)):
            # Only the last share of the first root changes.
            adjust = [layout[0][:-1] + [layout[0][-1] ^ (delta<<1)]] + layout[1:]
            z = project(folded(adjust),w)
            assert z == start ^ bit(q & polynomial(x))
            choice = mask(x,q)
            actual += score(early,choice,z)
            synthetic += sum(score(early,choice,key) for key in (z,z^1))
            reused += score(early,choice,start)
        profiles = [profiles[0]+actual,profiles[1]+synthetic,profiles[2]+reused]
        numerators.append(2*actual - synthetic)
        patterns.append(early)
        selected += 1
    # Average over the one varying reserved row and compare its
    # uniform replacement, with every other measured answer held.
    den = COUNT*RANGE
    assert selected==COUNT and set(patterns)=={0,1}
    print("true, replaced single bit, frozen root, absolute difference",
          Fraction(profiles[0],den),Fraction(profiles[1],2*den),
          Fraction(profiles[2],den),Fraction(sum(map(abs,numerators)),2*den))
    # Resolve the discrepancy per fixed candidate z and reserved row.
    # The other four root/suffix answers may vary with the pin input,
    # so use a separate arbitrary joint weight at every z.
    sums = 0
    maximum = Fraction()
    covered = 0
    blocks = [[] for _ in range(16)]
    for index,S in enumerate(starts):
        if numerators[index]:
            blocks[S//2].append(index)
    for z in range(32):
        weights = {}
        for i in blocks[z//2]:
            orientation = 1 if numerators[i]>0 else -1
            b = orientation*signs((starts[i]^z) & 1)*score(patterns[i],0,z)
            if b:
                weights[DATA[i]] = b
        hist = [0]*RANGE
        for x in weights:
            for y in weights:
                acc = 1
                for corner in product(*zip(x,y)):
                    acc *= weights.get(corner,0)
                hist[polynomial(tuple(a^b for a,b in zip(x,y)))] += acc
        total = 0
        for q in range(RANGE):
            corr = sum(b*signs(q & polynomial(x))*score(0,mask(x,q),z)
                       for x,b in weights.items())
            mom = sum(c*signs(q & f) for f,c in enumerate(hist))
            assert corr**(2**P) <= mom*COUNT**(2**P-2)
            sums += corr
            total += mom
        assert total==RANGE*hist[0] and total<=sum(moment)
        if total:
            covered += 1
            maximum = max(maximum,Fraction(hist[0],COUNT**2))
    assert sums == sum(map(abs,numerators))
    print("nonempty z contributions, largest averaged cube, total",covered,maximum,sums)


if __name__ == "__main__":
    m = cubes()
    scores(*public(),m)
