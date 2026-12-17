"""One mixed old bit, two signs, a label-preserving hidden private leaf.
The extended first two measurement shares give physical rows for every
comparison, with their sum and the displacement both left in the print.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from four_shifted_failure_lists_on_a_signed_address import (
    START, PAD, CHANGES, failed, make_source, parity, score, sign,
    circuit, rename, relabel, satisfied, ternary,
)

SITES = (*range(START,START+4), *range(300,305))
ANCHORS = SITES[:3]


def table(x):
    rows = []
    for u in range(8):
        if u != 7*x:
            rows.append(tuple((-1 if u>>j&1 else 1)*k for j,k in enumerate(ANCHORS)))
    for j,(a,b) in enumerate(combinations(ANCHORS,2)):
        c,d = SITES[3+2*j:5+2*j]
        rows.extend(((a,b,c),(-a,-b,-c),(a,b,-d),(-a,-b,d)))
    truth = 7*x | sum(1<<(3+2*j+x) for j in range(3))
    return rows,truth


def word(y):
    return {v:y>>i&1 for i,v in enumerate(SITES)}


def next_mask(report,rows):
    # Anchor ties and the pin give the first shifted anchor tuple.
    mask = 0
    for pos in report:
        if pos<7:
            mask = sum((v<0)<<i for i,v in enumerate(rows[pos]))
    # Send the relative pattern. All-equal can use any mixed pattern.
    return (mask^(7*(mask&1))) or 4


def present(u,v):
    # Two masks, first zero. Every pair whose first bits differ must
    # also differ in the second mask, to agree after its application.
    return all((u>>i&1)==(u>>j&1) or (v>>i&1)!=(v>>j&1)
               for i,j in combinations(range(3),2))


def small(x):
    rows,truth = table(x)
    reports = [failed(word(u),rows) for u in range(512)]
    assert [u for u,r in enumerate(reports) if not r]==[truth]
    assert len(rows)==19 and all(len(set(map(abs,row)))==3 for row in rows)
    control = Counter()
    for v in range(8):
        grouped = defaultdict(list)
        for u in range(512):
            grouped[reports[u],reports[u^v]].append(u)
        for words in grouped.values():
            assert (len(words)==1)==present(words[0],v)
            if len(words)>1:
                assert sum(sign(u&truth) for u in words)==0
        mass = sum(abs(sum(sign(u&truth) for u in words)) for words in grouped.values())
        assert mass==(128 if v in (0,7) else 256)
        control[v] = mass
    for bits,best in ((0,256),(1,384),(2,512)):
        val = max(sum(any(present(u,v) for v in vs) for u in range(8))*64
                  for vs in combinations(range(8),1<<bits))
        assert val==best
    observed = set()
    for u in range(512):
        v = next_mask(reports[u],rows)
        assert present(u,v)
        observed.add((reports[u],v,reports[u^v]))
    assert len(observed)==512
    print('sign,truth,fixed,feedback',x,truth,control,len(observed),flush=True)


def change_source(x,u,v):
    rows,truth = table(x)
    old = truth&15
    shifts = u^v,v
    flip = [parity(d&truth) for d in shifts]
    clauses,w,z,last = make_source(old,first_row_delta=flip[0],second_row_delta=flip[1])
    assert last < 300 and z==make_source(old)[2]^parity(truth&u)
    for j,k in enumerate(SITES):
        if j<4:
            for c in ternary(((1 if old>>j&1 else -1)*k,), PAD):
                clauses.remove(c)
        else:
            for c in ternary((-k,),PAD):
                clauses.remove(c)
            w |= (truth>>j&1)<<(k-1)
    clauses.extend(rows)
    # Replace the two effective constants by chains with the original
    # constants. The unshifted four old coefficients stay downstream.
    cursor = 310
    for i,(coeff,t) in enumerate(zip(shifts,(START+9,START+14),strict=True)):
        endpoint = w>>(t-1)&1
        for c in ternary((t if endpoint else -t,),PAD):
            clauses.remove(c)
        level = endpoint^flip[i]
        prev = 0
        for j in range(10):
            if j==9:
                k = t
                assert level^(coeff>>8&truth>>8&1)==endpoint
            else:
                k = cursor
                cursor += 1
                for c in ternary((-k,),PAD):
                    clauses.remove(c)
            if not j:
                clauses.extend(ternary((k if level else -k,),PAD))
            elif coeff>>(j-1)&1:
                site = SITES[j-1]
                for a,b in product((1,-1),repeat=2):
                    clauses.append((a*prev,b*site,-a*b*k))
                level ^= truth>>(j-1)&1
            else:
                clauses.extend(ternary((-k,prev),PAD))
                clauses.extend(ternary((k,-prev),PAD))
            w |= level<<(k-1)
            assert w>>(k-1)&1==level
            prev = k
    assert satisfied(clauses,w,w)
    return clauses,w,z,cursor-1


def physical(x,u,v):
    rows,truth = table(x)
    source = lambda: change_source(x,u,v)
    _,_,z,_ = source()
    f,y = circuit(400,source=source)
    n,plain = f.full()
    col,numbered = rename(n,plain,Random(847))
    del plain
    wa,wb = (relabel(w,col) for w in f.pair(y))
    assert wa!=wb and satisfied(numbered,wa,wb)

    def signed(c):
        return tuple(sorted(col[abs(l)]*(1 if l>0 else -1) for l in c))
    want = set(map(signed,rows))
    sites = {abs(col[i]) for i in SITES}
    sub = {}
    for i,c in enumerate(numbered):
        if abs(c[0]) in sites and (key:=tuple(sorted(c))) in want:
            sub.setdefault(key,i)
    assert set(sub)==want
    indices = [sub[signed(c)] for c in rows]
    mapped = [numbered[i] for i in indices]
    order = sorted(range(len(indices)),key=indices.__getitem__)
    report = None
    for r in range(512):
        bits = {abs(col[k]):b^(col[k]<0) for k,b in word(r).items()}
        observed = failed(bits,mapped)
        assert observed==failed(word(r),rows)
        if r==u^v:
            report = tuple(i in observed for i in order)
    assert report is not None
    diagonal = sum(((wa^wb)>>(abs(col[f.tags[i,i]])-1)&1)<<i for i in range(8))
    assert diagonal == CHANGES[z&7]
    gain = score(diagonal,make_source(truth&15)[2]&1)
    assert 8*gain==sign(truth&u)
    print('x,u,v,z,diagonal,gain,n,m',x,u,v,z,diagonal,gain,n,len(numbered),flush=True)
    # The oracle returns the ordered named list, not any changed gate truth.
    return tuple(col[k] for k in SITES),tuple(indices[i] for i in order),report


def literal():
    for x in (0,1):
        rows,truth = table(x)
        p = 1
        q = p^(1<<(3+x))
        assert sign(p&truth)==-sign(q&truth)
        ad = next_mask(failed(word(p),rows),rows)
        assert ad==6 and next_mask(failed(word(q),rows),rows)==ad
        for v in (0,4,ad):
            left = physical(x,p,v)
            right = physical(x,q,v)
            assert left[:2]==right[:2] and (left==right)==(v!=ad)


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--literal',action='store_true')
    for x in (0,1):
        small(x)
    if parser.parse_args().literal:
        literal()
