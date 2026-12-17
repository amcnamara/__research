"""A unique signed old input with no quadratic lines through degree four.

The old-only checker is exact. The separate large-input argument uses
small-set expansion. This finite print has a cyclic triple system.
"""
from collections import Counter
from itertools import combinations, product
from random import Random
from unittest.mock import patch

import checking_eight_equal_gains_on_the_signed_public_diagonal as late
import reading_a_free_suffix_after_the_hidden_odd_powers as early


N = 37


def design(n=N):
    choices = {}
    def gap(a,b):
        return min(b-a,n+a-b)
    for a,b in combinations(range(1,n),2):
        d = frozenset([gap(0,a),gap(0,b),gap(a,b)])
        if len(d)==3:
            choices.setdefault(d,(0,a,b))

    def partition(left):
        if not left:
            return []
        for d,t in choices.items():
            if min(left) in d and d<=left:
                rest = partition(left-d)
                if rest is not None:
                    return [t]+rest
    base = partition(set(range(1,(n+1)//2)))
    out = [tuple(1+(x+i)%n for x in row) for row in base for i in range(n)]
    pairs = Counter(tuple(sorted(p)) for r in out for p in combinations(r,2))
    assert set(pairs.values())=={1} and len(pairs)==n*(n-1)//2
    return out


def restore(rows,n=N):
    columns = [sum(1<<j for j,c in enumerate(rows) if x in map(abs,c))
               for x in range(1,n+1)]
    right = sum((1^(sum(x<0 for x in c)&1))<<j for j,c in enumerate(rows))
    basis = {}
    for i,w in enumerate(columns):
        v = 1<<i
        while w:
            h = w.bit_length()
            if h not in basis:
                basis[h] = w,v
                break
            b,c = basis[h]
            w ^= b
            v ^= c
    assert len(basis)==n
    answer = 0
    while right:
        b,c = basis[right.bit_length()]
        answer ^= c
        right ^= b
    return answer


def search(rows):
    """All models via binary branching, independently of parity tests."""
    def visit(values):
        while True:
            pick = []
            for c in rows:
                remaining = []
                for t in c:
                    if abs(t) not in values:
                        remaining.append(t)
                    elif values[abs(t)]==(t>0):
                        break
                else:
                    if not remaining:
                        return
                    if len(remaining)==1:
                        t, = remaining
                        values[abs(t)] = t>0
                        break
                    if not pick or len(remaining)<len(pick):
                        pick = remaining
            else:
                if not pick:
                    for x in range(1,N+1):
                        if x not in values:
                            pick = [x]
                            break
                    if not pick:
                        yield sum(1<<(x-1) for x,b in values.items() if b)
                        return
                x = abs(pick[0])
                for b in (False,True):
                    yield from visit(values | {x:b})
                return
    return list(visit({}))


def plant(seed):
    rng = Random(seed)
    secret = rng.getrandbits(N)
    rows = []
    for c in design():
        i = rng.randrange(4)
        rows.append(tuple(v if (secret>>(v-1)&1)==int(i==3 or i==a) else -v
                          for a,v in enumerate(c)))
    assert restore(rows)==secret
    return rows,secret


def leading(rows):
    """Products on previously missing variables give disjoint quartic tops."""
    top = set()
    for c in rows:
        v = frozenset(map(abs,c))
        for t in [v]+[v|{j} for j in range(1,N+1) if j not in v]:
            assert t not in top
            top.add(t)
    return Counter(map(len,top))


def parity_score(rows,answer):
    """Eliminate formal old bits in the deficit-one score at all 31 masks."""
    eq = [(sum(1<<(abs(t)-1) for t in row),
           1^(sum(t<0 for t in row)&1)) for row in rows]
    chart = {}
    for j,(v,b) in enumerate(eq):
        e = 1<<j
        while v:
            a = v.bit_length()
            if a not in chart:
                chart[a] = v,b,e
                break
            w,c,f = chart[a]
            v,b,e = v^w,b^c,e^f
        if not v:
            assert not b
    assert len(chart)==N
    rng = Random(713)
    masks = []
    for j in range(5):
        v = 0
        for i in range(5):
            v ^= rng.getrandbits(N+1)
        masks.append(v>>1)
    signs = Counter()
    for a in range(1,32):
        p = 0
        for j,v in enumerate(masks):
            if a>>j&1:
                p ^= v
        assert p  # the maximal version instead demands p=0
        v,b,e = p,0,0
        while v:
            w,c,f = chart[v.bit_length()]
            v,b,e = v^w,b^c,e^f
        assert b==late.parity(p&answer)
        assert b==sum(c for j,(_,c) in enumerate(eq) if e>>j&1)%2
        signs[b] += 1
    print("maximal misses",sum(signs.values()),"deficit one",signs,flush=True)


def check(seed):
    rows,answer = plant(seed)
    solutions = search(rows)
    assert answer in solutions
    print("test",seed,answer,len(solutions),leading(rows),flush=True)
    parity_score(rows,answer)
    return len(solutions)==1


PAD = 2048


def source(old_rows,x,seed):
    """Reduced signed compiler with all independent old coefficients."""
    rng = Random(seed)
    guard = 9
    start = guard+early.B
    stop = start+N-1
    k = stop+5
    word = x<<(start-1)
    rows = list(early.group(guard))
    rows += [tuple(t+start-1 if t>0 else t-start+1 for t in c) for c in old_rows]

    def gate(op,a,b=0):
        nonlocal k,word
        k += 1
        if op=="constant":
            z = a
            rows.extend(early.ternary((k if a else -k,),PAD))
        elif op=="copy":
            z = early.bit(word,a)
            for s in (1,-1):
                rows.extend(early.ternary((s*a,-s*k),PAD))
        elif op=="xor":
            z = early.bit(word,a)^early.bit(word,b)
            rows.extend((s*a,t*b,-s*t*k) for s,t in product([1,-1],repeat=2))
        else:
            assert op=="and"
            z = early.bit(word,a)&early.bit(word,b)
            rows.extend(early.product_gate(k,a,b,PAD))
        word |= z<<(k-1)
        return k

    def total(ids):
        a,*rest = ids
        for i in rest:
            a = gate("xor",a,i)
        return a

    masks = []
    for j,h in enumerate(early.TAPS):
        f = stop+1+j
        rows.extend(early.ternary((-f,guard),PAD))
        layer = [f]
        mask = 0
        for _ in range(5):
            r = rng.getrandbits(N+1)
            mask ^= r
            a = gate("constant",r&1)
            for i in range(N):
                a = gate("xor",a,start+i) if r>>(i+1)&1 else gate("copy",a)
            layer.append(a)
        t = total(layer)
        masks.append(mask)
        for s in (1,-1):
            rows.extend(early.ternary((s*h,-s*t),PAD))
        word |= early.bit(word,t)<<(h-1)
    z = sum(early.bit(word,h)<<i for i,h in enumerate(early.TAPS))
    word |= early.X[z&7]
    edges = {(i,j):gate("and",i,j) for i,j in combinations(range(1,7),2)}
    for rel in early.constraints(6,early.X):
        t = total([j if not i else edges[i,j] for i,j in rel])
        rows.extend(early.ternary((-t,),PAD))
    assert k<=PAD
    for v in range(k+1,PAD+1):
        rows.extend(early.ternary((-v,),PAD))
    assert all(any(early.bit(word,i) for i in c) for c in rows)
    assert all(mask>>1 for mask in masks)
    assert z==sum(late.parity((2*x+1)&r)<<j for j,r in enumerate(masks))
    return rows,word,z,k


def tables(clauses):
    out = {}
    for row in clauses:
        c = sorted(row,key=abs)
        key = tuple(map(abs,c))
        bad = (c[0]<0)+2*(c[1]<0)+4*(c[2]<0)
        out[key] = out.get(key,255)&~(1<<bad)
    return out


def seeds(T):
    """Use the components attached only by singly falsified scopes."""
    around = {}
    for key,mask in T.items():
        if mask.bit_count()==7:
            bad = (255^mask).bit_length()-1
            c = tuple(-v if bad>>i&1 else v for i,v in enumerate(key))
            for v in key:
                around.setdefault(v,[]).append(c)
    blocks = []
    while around:
        todo = {next(iter(around))}
        group,triples = set(),set()
        while todo:
            i = todo.pop()
            if i in group:
                continue
            group.add(i)
            for c in around.pop(i):
                if c not in triples:
                    triples.add(c)
                    todo.update(map(abs,c))
        if len(group) in (27,N):
            blocks.append((group,triples))
    gvars,guard = next((a,b) for a,b in blocks if len(a)==27 and len(b)==40)
    fixed, = [i for i,count in Counter(t for c in guard for t in c).items() if count==20]
    ids,old = next((a,b) for a,b in blocks if len(a)==N and len(b)==222)
    key = sorted(ids)
    index = {v:i+1 for i,v in enumerate(key)}
    tr = [tuple(index[abs(t)]*(1 if t>0 else -1) for t in c) for c in old]
    assert len(leading(tr))==2
    w = restore(tr)
    return {abs(fixed):int(fixed>0)}|{v:(w>>i)&1 for i,v in enumerate(key)}


def recover(n,clauses):
    T = tables(clauses)
    fixed = seeds(T)
    print("input-only",len(T),len(fixed),flush=True)
    incident = [[] for _ in range(n+1)]
    shifts = (170,204,240)
    todo = []
    for row,m in T.items():
        for j,name in enumerate(row):
            incident[name].append((j,row))
        for j,name in enumerate(row):
            if not m&shifts[j]:
                todo.append((name,0))
            if not m&~shifts[j]:
                todo.append((name,1))
    assigned = dict()
    todo.extend(fixed.items())
    while todo:
        i,b = todo.pop()
        if i in assigned:
            assert assigned[i]==b
            continue
        assigned[i] = b
        for j,key in incident[i]:
            m = T[key]
            v = m&shifts[j] if b else m&~shifts[j]
            assert v
            if m==v:
                continue
            T[key] = v
            for l,other in enumerate(key):
                if other in assigned:
                    continue
                if not v&shifts[l]:
                    todo.append((other,0))
                if not v&~shifts[l]:
                    todo.append((other,1))
    rest = set(range(1,n+1))-assigned.keys()
    print("after projection",len(assigned),len(rest),flush=True)
    assert rest and len(rest)<=36

    def complete(i,b):
        known = {i:b}
        stack = [i]
        while stack:
            pos = stack.pop()
            for j,row in incident[pos]:
                mask = T[row]
                v = mask&shifts[j] if known[pos] else mask&~shifts[j]
                if not v:
                    return
                for l,a in enumerate(row):
                    if a not in rest:
                        continue
                    if v&shifts[l] and v&~shifts[l]:
                        continue
                    z = int(bool(v&shifts[l]))
                    if a in known and known[a]!=z:
                        return
                    if a not in known:
                        known[a] = z
                        stack.append(a)
        if len(known)==len(rest):
            bits = bytearray((n+7)//8)
            for k,v in (assigned|known).items():
                bits[(k-1)//8] |= v<<((k-1)%8)
            return int.from_bytes(bits,"little")

    for i in sorted(rest):
        a,b = complete(i,0),complete(i,1)
        if a is not None and b is not None and late.satisfied(clauses,a,b):
            return i,a,b
    raise AssertionError("no verified split")


def signed():
    old,x = plant(0)
    data = source(old,x,713)
    with patch.object(late,"PAD",PAD):
        f,truth = late.circuit(400,source=lambda:data)
    n,rows = f.full()
    answer = set(f.pair(truth))
    changes = []
    for h in range(32):
        bits = early.X[h&7]|((h>>3)<<6)
        u,v = f.pair((truth&~255)|bits)
        changes.append(u^v)
    assert all(changes)
    aa,bb = answer
    assert changes[data[2]]==aa^bb
    del f
    perm,clauses = late.rename(n,rows,Random(847))
    del rows
    expected = {late.relabel(a,perm) for a in answer}
    print("physical",n,len(clauses),data[2],flush=True)
    i,a,b = recover(n,clauses)
    assert {a,b}==expected
    assert early.bit(a,i)!=early.bit(b,i)
    print("first separating physical bit",i,flush=True)
    old_i = next(j for j,b in enumerate(perm) if j and abs(b)==i)
    at_bit = sum((v>>(old_i-1))&1 for v in changes)
    same = [j for j,v in enumerate(changes) if v==aa^bb]
    assert all((h&7)==(data[2]&7) for h in same)
    print("bit hits of 32",at_bit,"identical",same,
          "conditioned-mask excess /64",32-len(same),flush=True)


if __name__=='__main__':
    import sys
    assert check(0)
    if "--signed" in sys.argv:
        signed()
