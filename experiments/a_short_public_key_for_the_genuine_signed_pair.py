"""One common projection of all the signed stars onto five address bits.

Inputs to read() are the arity and signed clauses only. The checker
generates the promised finite instance and verifies the two physical words.
An integer bit in a truth mask represents one proposed projection key.
"""

from collections import Counter, defaultdict
from itertools import product
from random import Random
from unittest.mock import patch

import a_full_old_cube_before_the_genuine_quadratic_score as old
from a_full_old_cube_before_the_genuine_quadratic_score import early,late
from reading_the_branch_of_two_punctured_pin_lists import short_answer

U,W = 4,3


def bits(x):
    while x:
        i = x & -x
        yield i.bit_length()-1
        x -= i


def form(v,w):
    return (v&w).bit_count()%2


def prepare():
    sign = [3,24,32,7]  # the middle two stars force a one
    n = 3+U*(2*W+1)
    x = 0
    rows = []
    for i in range(1,4):
        rows.extend(early.ternary((-i,),n))
    for j,s in enumerate(sign):
        i = 4+j*(2*W+1)
        x |= int(s>>W!=0)<<(i-1)
        for k in range(2*W):
            t = i+1+k
            b = s>>k&1
            x |= b<<(t-1)
            rows.extend(early.ternary(((t if b else -t),),n))
            rows.extend(early.ternary((-t,i if k>=W else -i),n))
    assert all(any(early.bit(x,i) for i in c) for c in rows)
    with patch.object(old,"N",n):
        return old.source(rows,x,713)


def info(mask):
    points = tuple(bits(mask))
    if not points:
        return
    essential = [i for i in range(3)
                 if any(not (mask>>(z^(1<<i))&1) for z in points)]
    lin = []
    for b in range(1,8):
        if all(not form(z^points[0],b) for z in points):
            lin.append(b)
    affine = (len(lin)+1)*len(points)==8
    if affine:
        if len(lin)==1:
            return "lin",tuple(bits(lin[0])),form(lin[0],points[0])
        return "all",tuple(essential),lin
    if len(points)==6 and len(essential)==2:
        j = next(bits(255^mask))
        return "edge",tuple(essential),tuple(j>>i&1 for i in essential)
    return "other",tuple(essential),None


INFO = [info(m) for m in range(256)]


def stars(T):
    units = {}
    edges = defaultdict(list)
    bad = set()
    for r,m in T.items():
        tag,v,z = INFO[m]
        if tag=="lin":
            if len(v)==1:
                t = r[v[0]]
                if t in units:
                    bad.add(t)
                units[t] = z,r
        elif tag=="edge":
            a,b = (r[j] for j in v)
            x,y = z
            edges[a].append((b,x,y,r))
            edges[b].append((a,y,x,r))
        else:
            bad.update(r[j] for j in v)
    P = {}
    triggers = []
    removed = set()
    for t,E in sorted(edges.items()):
        if t in bad or t in units or len(E)!=2*W:
            continue
        if any(a in bad or a not in units or len(edges[a])!=1
               for a,_,_,_ in E) or sum(x for _,x,_,_ in E)!=W:
            continue
        # The forbidden pair (x,y) forces the center to 1-x when a=y.
        forced = {1-x for a,x,y,_ in E if units[a][0]==y}
        assert len(forced)==1
        P[t], = forced
        triggers.append((t,tuple(sorted((1-x,a,y) for a,x,y,_ in E))))
        for a,_,_,r in E:
            P[a],p = units[a]
            removed.update((r,p))
    assert len(triggers)==U and len(P)==U*(2*W+1)
    for r in removed:
        del T[r]
    print("stars",len(triggers),"printed names",len(P),
          "removed scopes",len(removed),flush=True)
    return P,triggers,removed


def guard(T):
    # Use only the small contradiction's public signature here.
    incoming = Counter()
    for r,m in T.items():
        if m.bit_count()==7:
            j = (255^m).bit_length()-1
            for h,t in enumerate(r):
                incoming[t if not (j>>h&1) else -t] += 1
    return [t for t,n in incoming.items() if n==20]


def projection(T,P):
    # Kill all displacements on nonlinear scopes. For this implementation
    # we may also freeze the rare fully affine tables of rank >1.
    fixed = set()
    eq = []
    for r,m in T.items():
        tag,v,z = INFO[m]
        if tag=="lin" and len(v)>1:
            eq.append(tuple(r[j] for j in v))
        else:
            fixed.update(r[j] for j in v)
    assert not set(P)&fixed
    pivots = {}
    bank = {}
    names = sorted(P)
    number = {t:i for i,t in enumerate(names)}
    for row in eq:
        f = set(row)-fixed
        while f:
            h = max(f-P.keys(),default=0)
            if not h:
                u = sum(1<<number[i] for i in f)
                while u:
                    a = u.bit_length()-1
                    if a not in bank:
                        bank[a] = u
                        break
                    u ^= bank[a]
                break
            if h not in pivots:
                pivots[h] = f
                break
            f ^= pivots[h]
    B = list(sorted(bank.values()))
    print("affine pivots",len(pivots),"bank rank",len(B),flush=True)
    assert len(B)==5
    return names,B,pivots


def right_inverse(names,B):
    # B is triangular on ascending leading bits. Pack the complete key list.
    values = {v:0 for v in names}
    for k in range(1<<len(B)):
        c = 0
        for i,b in enumerate(B):
            a = b.bit_length()-1
            c |= (form(b,c)^(k>>i&1))<<a
        for i,b in enumerate(B):
            assert form(b,c)==(k>>i&1)
        for a in bits(c):
            values[names[a]] |= 1<<k
    return values


def table_index(T,n):
    entries = list(T.items())
    incident = [[] for _ in range(n+1)]
    for i,(r,m) in enumerate(entries):
        for t in r:
            incident[t].append(i)
    return entries,incident


def close(dom,entries,incident,seed,initial=False):
    todo = list(range(len(entries))) if initial else []
    pending = bytearray([int(initial)])*len(entries)
    def intersect(i,z,o):
        p,q = dom[i]
        if p&z!=p or q&o!=q:
            a,b = p&z,q&o
            assert (a|b)==(p|q)
            dom[i] = a,b
            for u in incident[i]:
                if not pending[u]:
                    todo.append(u)
                    pending[u] = 1
    for t,(z,o) in seed.items():
        intersect(t,z,o)
    patterns = [tuple(bits(m)) for m in range(256)]
    while todo:
        i = todo.pop()
        pending[i] = 0
        (x,y,z),m = entries[i]
        a,b,c = dom[x],dom[y],dom[z]
        if not (a[0]&a[1] or b[0]&b[1] or c[0]&c[1]):
            continue
        u,v,w = [0,0],[0,0],[0,0]
        for j in patterns[m]:
            l,h,t = j&1,j>>1&1,j>>2
            f = a[l]&b[h]&c[t]
            u[l] |= f
            v[h] |= f
            w[t] |= f
        intersect(x,*u)
        intersect(y,*v)
        intersect(z,*w)

def representatives(n,T,g,names,B,clauses,removed):
    entries,incident = table_index(T,n)
    fixed = right_inverse(names,B)
    allbits = (1<<(1<<len(B)))-1
    fixed[abs(g)] = allbits if g>0 else 0
    dom = [(allbits,allbits)]*(n+1)
    close(dom,entries,incident,{t:(allbits^v,v) for t,v in fixed.items()},True)
    split,covered = {},0
    for t,(z,o) in enumerate(dom[1:],1):
        overlap = z&o&~covered
        if overlap:
            split[t] = overlap
            covered |= overlap
    print("pivot slots",len(split),"pairs",covered.bit_count(),flush=True)
    assert covered==allbits
    final = []
    for b in (0,1):
        d = dom.copy()
        pins = {t:(allbits^s,allbits) if b else (allbits,allbits^s)
                for t,s in split.items()}
        close(d,entries,incident,pins)
        assert all(z^o==allbits for z,o in d[1:])
        # Recheck every unaltered signed clause at every key.
        for row in clauses:
            x,y,z = row
            v = d[abs(x)][int(x>0)]|d[abs(y)][int(y>0)]|d[abs(z)][int(z>0)]
            assert v==allbits or tuple(sorted(map(abs,row))) in removed
        for t,v in fixed.items():
            assert d[t][1]==v
        final.append([v for _,v in d])
    return final


def key(word,B):
    return sum(form(word,row)<<j for j,row in enumerate(B))


def envelope(triggers,names,B):
    """All allowed settings with this signed numbering. No true old word."""
    def all_words(rule):
        center,edges = rule
        seq = []
        for b,j in product(range(2),range(1,1<<W)):
            w = b<<names.index(center)
            for r,(v,t,h) in enumerate(edges):
                a = int(v==b and (j>>(r%W)&1)!=0)
                w |= ((1-h)^a)<<names.index(t)
            seq.append(w)
        return seq
    counts = Counter(key(sum(words),B) for words in product(*map(all_words,triggers)))
    assert len(counts)==1<<len(B)
    print("admissible pin vectors",sum(counts.values()),
          "min/max per key",min(counts.values()),max(counts.values()),flush=True)


def read(n,clauses):
    T = old.tables(clauses)
    P,triggers,removed = stars(T)
    gs = guard(T)
    print("guard candidates",gs[:6],len(gs),flush=True)
    g, = gs
    names,B,pivots = projection(T,P)
    envelope(triggers,names,B)
    # Table of physical difference vectors built before the actual key.
    reps = representatives(n,T,g,names,B,clauses,removed)
    table = {i:a^b for i,(a,b) in enumerate(zip(*reps)) if i and a^b}
    v = sum(P[t]<<i for i,t in enumerate(names))
    z = key(v,B)
    # Verification of the true full words. This restoration is not needed
    # for the proposed-key parity, which uses only the difference table.
    delta = bytearray(n+1)
    for t in names:
        delta[t] = P[t]^(reps[0][t]>>z&1)
    for i,row in sorted(pivots.items()):
        delta[i] = sum(delta[t] for t in row)&1
    total = sum(delta)
    final = []
    for rep in reps:
        v = bytearray((n+7)//8)
        for i in range(1,n+1):
            v[(i-1)//8] |= ((rep[i]>>z&1)^delta[i])<<((i-1)%8)
        final.append(int.from_bytes(v,"little"))
    assert late.satisfied(clauses,*final)
    print("restored by changing",total,"positions in each word",flush=True)
    return table,z,len(B),final


def signed():
    data = prepare()
    with patch.object(late,"PAD",old.PAD):
        f,x = late.circuit(400,source=lambda:data)
    n,rows = f.full()
    truth = f.pair(x)
    del f
    perm,clauses = late.rename(n,rows,Random(847))
    del rows
    a,b = [late.relabel(u,perm) for u in truth]
    assert late.satisfied(clauses,a,b)
    print("physical",n,len(clauses),"address",data[2],flush=True)
    T,z,t,final = read(n,clauses)
    assert set(final)=={a,b}
    vectors = [tuple(j for j,p in T.items() if p>>k&1) for k in range(1<<t)]
    assert len(set(vectors))==1<<t and all(vectors)
    delta = sum(1<<(j-1) for j in vectors[z])
    assert a^b==delta
    short_answer(n,clauses,T,z,t)
    # With the proposed key correct the parity is forced, otherwise
    # the chosen parity is fair, including when the linear question ties.
    totals = Counter()
    for target,mask,actual in product(range(1<<t),repeat=3):
        live = vectors[target]==vectors[actual]
        signed_gain = (1-2*form(mask,target^z))*int(live)
        totals[actual] += signed_gain
    assert totals[z]==1<<t and all(r==z or count==0 for r,count in totals.items())
    print("actual key",z,"physical change",len(vectors[z]),
          "twice excess times",1<<(2*t),totals[z],sum(totals.values())/(1<<t),
          flush=True)


if __name__=="__main__":
    signed()
