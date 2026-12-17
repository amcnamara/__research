"""A short physical table from affine-chain incidences, before choosing a row."""

from collections import Counter,defaultdict
from random import Random
from unittest.mock import patch

from reading_the_branch_of_two_punctured_pin_lists import parity,rank
from short_changes_on_all_signed_rows_of_the_public_walk import incidence
from signed_parity_weights_after_one_bit_of_the_old_rows import check_projection

import a_short_public_key_for_the_genuine_signed_pair as key

old = key.old
late = old.late


def owners(T,threshold=12):
    usage = Counter()
    equations = []
    for scope,mask in T.items():
        kind,ids,_ = key.INFO[mask]
        if kind=="lin" and len(ids)>=2:
            row = tuple(scope[j] for j in ids)
            if len(row)==3:
                usage.update(row)
            equations.append(row)
    high = {a for a,c in usage.items() if c>=3}
    parent = {}
    def root(a):
        while parent.get(a,a)!=a:
            parent[a] = parent.get(parent[a],parent[a])
            a = parent[a]
        return a
    labeled = []
    for row in equations:
        rest = [t for t in row if t not in high]
        if len(rest)==2:
            a,b = rest
            u,v = root(a),root(b)
            if u!=v:
                parent[u] = v
            if len(row)==3:
                t, = [c for c in row if c in high]
                labeled.append((a,t))
    sets = defaultdict(set)
    for a,t in labeled:
        sets[root(a)].add(t)
    large = [s for s in sets.values() if len(s)>=threshold]
    print("top sizes",sorted((len(s) for s in sets.values()),reverse=True)[:26],flush=True)
    freq = Counter(a for s in large for a in s)
    ans = {a for a,c in freq.items() if c>=3}
    print("degree",len(ans),"components",len(large),"usage",sorted(Counter(freq.values()).items()),
          flush=True)
    assert len(ans)==37 and sum(1 for x in freq.values() if x==2)==1176
    return ans


def read(n,rows):
    T = old.tables(rows)
    names = owners(T)
    off = sorted(names)
    pos = {v:i+1 for i,v in enumerate(off)}
    def remap(row):
        return tuple((1 if v>0 else -1)*pos[abs(v)] for v in row)
    constraints = [remap(c) for c in rows if all(abs(v) in names for v in c)]
    removed = {tuple(sorted(map(abs,c))) for c in rows if all(abs(v) in names for v in c)}
    for scope in removed:
        del T[scope]
    print("extracted rows",len(constraints),len(removed),flush=True)
    g, = key.guard(T)
    variables,B,_ = key.projection(T,dict.fromkeys(names))
    assert variables==off
    final = key.representatives(n,T,g,variables,B,rows,removed)
    diff = {i:a^b for i,(a,b) in enumerate(zip(*final)) if i and a^b}
    return off,B,constraints,diff


def old_bit(clauses,B,q):
    """This part sees only the old rows and one linear query.

    The finite old instance has an odd number of true literals in each
    clause. This is additional structure and is not inferred from uniqueness.
    """
    pivots = {}
    for c in clauses:
        row = sum(1<<(abs(x)-1) for x in c)
        bit = 1^parity(sum((x<0)<<j for j,x in enumerate(c)))
        while row:
            i = row.bit_length()
            if i not in pivots:
                pivots[i] = row,bit
                break
            v,b = pivots[i]
            row ^= v
            bit ^= b
        assert row or not bit
    wanted = 0
    for i in key.bits(q):
        wanted ^= B[i]
    answer = 0
    while wanted:
        r,b = pivots[wanted.bit_length()]
        wanted ^= r
        answer ^= b
    return answer


def choose(n,R,B,clauses,diff):
    loops = incidence(n,R)
    assert len(loops)==8
    v = [sum(((diff.get(t,0)>>i)&1)<<j for j,t in enumerate(loops))
         for i in range(32)]
    assert len(set(v))==8 and 0 not in v
    best = max(sum(parity(u&y) for y in v) for u in range(256))
    periods = [p for p in range(32) if all(v[i]==v[i^p] for i in range(32))]
    questions = [p for p in range(1,32) if not any(parity(p&i) for i in periods)]
    assert len(questions)==7 and best==28
    print("periods",periods,"questions",questions,"best",best,"of 32",flush=True)
    trial = []
    for q in questions:
        b = old_bit(clauses,B,q)
        u = next(a for a in range(256)
                 if all(parity(a&y) for i,y in enumerate(v) if parity(i&q)==b))
        trial.append((q,b,u))
    return trial,v


def check():
    C,x = old.plant(0)
    data = old.source(C,x,713)
    with patch.object(late,"PAD",old.PAD):
        F,w = late.circuit(400,source=lambda:data)
    n,rows = F.full()
    expected = F.pair(w)
    del F
    perm,R = late.rename(n,rows,Random(847))
    del rows
    print("signed",n,len(R),flush=True)
    ids,B,clauses,diff = read(n,R)
    trial,values = choose(n,R,B,clauses,diff)
    a,b = [late.relabel(i,perm) for i in expected]
    assert late.satisfied(R,a,b)
    v = sum(((a>>(t-1))&1)<<j for j,t in enumerate(ids))
    assert all(any(old.early.bit(v,l) for l in c) for c in clauses)
    assert len(ids)==37 and len(clauses)==222 and len(B)==5
    k = key.key(v,B)
    delta = sum(1<<(i-1) for i,t in diff.items() if t>>k&1)
    assert a^b==delta
    print("checked",k,len(diff),delta.bit_count(),"all rank",rank(diff.values()),flush=True)
    true = fake = 0
    for q,b,u in trial:
        assert b==parity(q&k)
        true += parity(u&values[k])
        fake += sum(parity(u&y) for y in values)
    print("one bit",true,"of 7 vs",fake,"of 224",flush=True)
    assert true==7 and fake==152
    check_projection(values,k)


if __name__=="__main__":
    check()
