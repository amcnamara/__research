"""Exact sign law conditional on an actual exterior of the recoded old formula."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import product

from three_adaptive_rounds_of_signed_failure_lists import build, tree
from inactive_literal_stars_on_repeated_address_shifts import pin


def parity(x):
    return x.bit_count()&1


def label(z):
    return sum(parity(i&z)<<i for i in range(8))


def raw_formula(z):
    # Raw sites 1,2 are varied, 3 is pinned to one as a spare.
    # Linear tags on 4..11 evaluate all eight affine rows (1,x_1,x_2).
    assert z&1
    good = (z>>1&1,z>>2&1,1)
    clauses = []
    for a,b,c in product((0,1),repeat=3):
        x,y,h = 1-2*a,2-4*b,1-2*c
        if (a,b,c)!=good:
            clauses.append((x,y,3*h))
        for i in range(8):
            if parity(i&(1+2*a+4*b))!=c:
                clauses.append((x,y,(4+i)*h))
    solutions = [v for v in range(2048)
                 if all(any((v>>(abs(l)-1)&1)==(l>0) for l in row) for row in clauses)]
    assert solutions==[(z>>1)|4|(label(z)<<3)]
    return clauses,solutions[0]


def incident(z):
    raw,values = raw_formula(z)
    slots,rows,leaves,middle = build(raw,11)
    # One designated center in a positive block for each tag.
    index = [next(j for j in range(1,len(slots),4) if slots[j]==(4+i,0))
             for i in range(8)]
    centers = [2*j+1 for j in index]
    tree(rows,leaves,centers)
    truth = {2*j+offset for j,(i,b) in enumerate(slots)
             if ((values>>(i-1))^b)&1 for offset in (1,2)}
    inner = [(c,middle[j][1]-255,middle[j][1]) for c,j in zip(centers,index)]
    assert sum((c in truth)<<i for i,c in enumerate(centers))==label(z)
    def failed(u):
        return tuple(k for k,e in enumerate(rows)
                     if not any(((abs(x) in u)==(x>0)) for x in e))
    assert not failed(truth)
    # All private leaf clauses see their common zero word throughout.
    assert all(any(x<0 for x in row) for row in pin())
    assert set(leaves).isdisjoint(truth)
    shifts = [set() for _ in range(3)]
    for c,p,q in inner:
        # (-Bprev,A,p), (-A,B,q). Each neighbor pair takes the three
        # safe settings in an order that can depend on probe answers.
        assert (-(c-1),c,p) in rows and (-c,c+1,q) in rows
        shifts[0].add(c+1)
        shifts[1].update((p,q))
        shifts[2].update((c-1,p,c+1,q))
    for mask in shifts:
        assert not mask.intersection(leaves)
        baseline = failed(mask)
        assert all(failed(mask|{c})==baseline for c in centers)
        assert all(sum(abs(x) in centers for x in row)<=1 for row in rows)
    # Negative control. Knowing the two neighbors in advance can expose
    # every center by making its outgoing implication a singleton test.
    touched = {c+1 for c in centers} | {q for _,_,q in inner}
    assert touched.isdisjoint(centers)
    used = [middle[j][0] for j in index]
    for pattern in range(256):
        u = {a for i,a in enumerate(centers) if pattern>>i&1}
        bad = set(failed(u))
        assert sum((k in bad)<<i for i,k in enumerate(used))==pattern
    print('signed old',z,512*len(slots),len(rows)+651*len(leaves),
          hex(label(z)),[len(failed(m)) for m in shifts])


def readings(z):
    all_rows = (1<<256)-1
    masks = [sum(parity(a&v)<<v for v in range(256)) for a in range(256)]
    T = label(z)
    assert {label(t).bit_count() for t in range(1,8)}=={4}
    allowed = {label(t) for t in range(1,8,2)}
    def trial(a,zero,one):
        terms = Counter()
        for bit,b in enumerate((zero,one)):
            first = masks[a] if bit else all_rows^masks[a]
            candidates = allowed.intersection((0,a,b,a^b))
            for second in (masks[b],all_rows^masks[b]):
                leaf = first & second
                count = leaf.bit_count()
                if not count:
                    continue
                actual = count - 2*(leaf&masks[T]).bit_count()
                assert abs(actual)==(count if T in candidates else 0)
                terms[len(candidates),int(T in candidates)] += count
        assert sum(terms.values())==256
        return terms
    counts = {}
    def record(key,a,b,c):
        counts.setdefault(key,Counter()).update(trial(a,b,c))
    paired = Counter()
    for a in range(256):
        for b in range(256):
            record('independent',a,b,b)
        record('aligned',a,a^T,a^T)
        paired[a^T] += 1
        record('adaptive',a,a,a^T)
    assert paired==Counter(range(256))
    for key,want in [('independent',F(765,65536)),('aligned',1),('adaptive',F(1,2))]:
        hist = counts[key]
        hit = sum(t for (k,b),t in hist.items() if b)
        value = F(hit,sum(hist.values()))
        assert value==want
        print(key, value, 'covered in singleton and pair', hist[1,1],hist[2,1])
    assert counts['independent'][2,1]==18*256
    assert counts['aligned'][2,1]==6*256


def signed_minimum(complete):
    from four_shifted_failure_lists_on_a_signed_address import (
        CHANGES, ROWS, failed, literal, make_source, score, source, word,
    )
    base = make_source(3)[2]
    visible = [u for u in range(16) if not failed(word(u),ROWS)]
    assert visible==[3]
    target = visible[0]
    proposed = [score(CHANGES[(base^b)&7],base&1) for b in (0,1)]
    fake = sum(proposed)/2
    assert fake==0
    observed = set()
    gains = {}
    for u,v in product(range(12,16),(0,1,2)):
        actual = source(u,v)[2]
        assert actual==base^parity(u&target)
        observed.add(failed(word(u^v),ROWS))
        gains[u&3] = proposed[actual^base]
        if complete:
            got,gain = literal(u,v)
            assert got==failed(word(u^v),ROWS) and gain==gains[u&3]
    assert len(observed)==1
    for key,want in [('independent',F(9,128)),('aligned',F(1,8)),('adaptive',F(1,16))]:
        residual = []
        for a,b,u in product(range(4), repeat=3):
            i = parity(a&u)
            c = b if key=='independent' else a^target if key=='aligned' or i else a
            j = parity(c&u)
            sign = 0  # Independent fair response when absent.
            if a==target:
                sign = (-1)**i
            elif c==target:
                sign = (-1)**j
            elif a^c==target:
                sign = (-1)**(i^j)
            residual.append(sign*(gains[u]-fake))
        value = sum(residual)/len(residual)
        assert value==want
        print('two-site score',key,value,flush=True)


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--literal',action='store_true')
    for which in (3,5):
        incident(which)
        readings(which)
    signed_minimum(parser.parse_args().literal)
