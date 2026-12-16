"""Use the upper bound of two words to erase conditional branches.

A certification takes place on the real formula before setting a literal.
The actual pair is never supplied to the constructors.
"""
from collections import Counter, deque
from itertools import combinations
from random import Random

from a_common_parity_for_public_clause_resets import Indexed
from adding_binary_indicators_before_choosing_the_public_bit import shorten, simplify
from paired_markers_protecting_an_affine_projection import Layout, Signed


def majority(clauses):
    """Select common values. Any tie breaking is acceptable."""
    freq=Counter(v for c in clauses for v in c)
    return {j if freq[j]>freq[-j] else -j for j in set(map(abs,freq))}


def peel(idx, context, default):
    """Greatest conditional autarky inside given values.

    context contains coexisting signed constants obtained from a trigger.
    An assigned position is free if every row it touches still has an
    assigned true literal after that position is erased.
    """
    used=set(map(abs,context))
    fixed={v for v in default if abs(v) not in used}
    keep=set(map(abs,fixed))
    truth=context|fixed
    todo=deque(c for c in idx.clauses if truth.isdisjoint(c))
    while todo:
        c=todo.popleft()
        for v in c:
            j=abs(v)
            if j not in keep:
                continue
            keep.remove(j)
            t=j if j in fixed else -j
            fixed.remove(t)
            truth.remove(t)
            for d in idx.at[t]:
                if truth.isdisjoint(d):
                    todo.append(d)
    free=set()
    for t in fixed:
        if all(any(u!=t and u in truth for u in c) for c in idx.at[t]):
            free.add(t)
    return fixed,free


def safe_clear(idx,context,assignment):
    assert not set(map(abs,context)) & set(map(abs,assignment))
    truth=context|assignment
    assert len(truth)==len(set(map(abs,truth)))
    return all(not truth.isdisjoint(c) for t in assignment for v in (t,-t)
               for c in idx.at[v])


def agree(index, direct, values):
    """Outside variables forced by the trial may protect touched rows."""
    outside={t for t in direct if t not in values and -t not in values}
    return safe_clear(index,outside,values)


def reaches(idx):
    """Both orientations of a binary with a conditional converse."""
    graph={}
    for c in idx.clauses:
        if len(c)==3:
            for a,b in combinations(c,2):
                if (-a,-b) in idx.clauses:
                    graph.setdefault(a,set()).add(-b)
                    graph.setdefault(b,set()).add(-a)
    patterns=[]
    for v in sorted(graph.keys()|set().union(*graph.values()),key=lambda t:(abs(t),t)):
        moved=set()
        todo=[v]
        while todo:
            u=todo.pop()
            if u in moved:
                continue
            moved.add(u)
            todo.extend(graph.get(u,()))
        other={-z for z in moved}
        if not (other & moved):
            patterns.append((v,moved,other))
    return patterns


def together(patterns):
    """Allow one more whole support with the same setting in both images."""
    expanded=list(patterns)
    for t,A,B in patterns:
        for _,U,V in patterns:
            if A.isdisjoint(U|V):
                for C in (U,V):
                    expanded.append((t,A|C,B|C))
    return expanded


def background(idx, patterns):
    """Read a whole set of default literals from the remaining binaries.
    A hypothesis is still checked on all affected rows before use.
    """
    arrows={t:A for t,A,B in patterns}
    names=set(map(abs,arrows))
    default=set()
    for c in idx.clauses:
        if len(c)!=2:
            continue
        for a,b in (c,c[::-1]):
            if -a in arrows and abs(b) not in names:
                default.update(-v for v in arrows[-a])
    if any(-v in default for v in default):
        return []
    out=[]
    for t,A,B in patterns:
        C=default-(A|B)
        if C:
            out.append((t,A|C,B|C))
    return out


def close(idx, patterns, initial=frozenset()):
    """Assume for now that the two words still agree with every pin.
    Record differences for the first possible exceptions. Restore a
    separating coefficient for each such case in reverse order.
    """
    common=idx.closure(initial)
    evidence=[]
    while common is not None:
        for t,A,B in patterns:
            assert t in A and -t in B and set(map(abs,A))==set(map(abs,B))
            if t in common or -t in common:
                continue
            trial=idx.closure(common|{t})
            if trial is not None:
                if not agree(idx,trial,A) or not agree(idx,trial,B):
                    continue
                diff=set(map(abs,A-B))
                if diff.isdisjoint(map(abs,common)):
                    evidence.append((abs(t), diff))
            common=idx.closure(common|{-t})
            break
        else:
            break
    return common,evidence


def solve(n,evidence,bits):
    """Uniform among solutions of the triangular odd equations."""
    mask=bits(n)
    seen=set()
    for j,d in evidence:
        assert j in d and seen.isdisjoint(d)
        seen.add(j)
    for j,d in reversed(evidence):
        if not sum(mask>>(v-1)&1 for v in d)&1:
            mask^=1<<(j-1)
    assert all(sum(mask>>(v-1)&1 for v in d)&1 for _,d in evidence)
    return mask


def guess(n,patterns,bits):
    """One unchecked full-direction proposal, or a fair parity."""
    directions=sorted({sum(1<<(v-1) for v in set(map(abs,A-B))) for _,A,B in patterns})
    mask=bits(n)
    if directions:
        i=bits((len(directions)-1).bit_length())
        if i<len(directions):
            d=directions[i]
            if not (mask&d).bit_count()%2:
                mask ^= d & -d
    return mask


def small(n,F,known,bits,patterns=()):
    """Enumerate only after reaching at most a logarithmic residue."""
    live=sorted(set(range(1,n+1))-set(map(abs,known)))
    if len(live)>n.bit_length():
        return guess(n,patterns,bits)
    words=[]
    for pattern in range(1<<len(live)):
        values=known|{v if pattern>>i&1 else -v for i,v in enumerate(live)}
        if all(not values.isdisjoint(c) for c in F):
            words.append(pattern)
    if len(words)==2:
        return 1<<(live[(words[0]^words[1]).bit_length()-1]-1)
    return bits(n)


def read(n,rows,bits,combine=True,propose=True):
    F=set.union(*shorten(rows))
    idx=Indexed(F)
    ruled=many(idx,max(2,n.bit_length()))
    patterns=reaches(idx)
    if combine:
        patterns=patterns+background(idx,patterns)+together(patterns)[len(patterns):]
    known,evidence=close(idx,patterns,frozenset(-t for t in ruled))
    if known is not None:
        mask=small(n,F,known,bits,patterns if propose else ())
        return solve(n,evidence,lambda width: mask)
    return solve(n,evidence,bits)


def many(idx, cutoff=2):
    """Find literals whose truth implies at least three completions."""
    counts=Counter(t for c in idx.clauses if len(c)==2 for t in c)
    default=majority(idx.clauses)
    out={}
    for g,n in counts.most_common():
        if n<cutoff:
            break
        # Condition only on g so the count has a short verifier.
        fixed,free=peel(idx,{g},default)
        if len(free)<2:
            continue
        u,v=sorted(free,key=abs)[:2]
        for change in (None,u,v):
            assignment=fixed if change is None else fixed^{change,-change}
            assert safe_clear(idx,{g},assignment)
        out[g]=(len(fixed),len(free))
    return out


def layers(other,seed):
    p=Layout(other)
    signed=Signed(p,Random(seed))
    F=set.union(*shorten(signed.rows))
    ruled=many(Indexed(F),p.p//2)
    gset={signed.col[g] for g in p.g}
    assert ruled.keys()==gset
    assert all(f>=p.r*p.p and b>=p.p for f,b in ruled.values())
    # No assertion about words used in discovering these consequences.
    fixed,rest=simplify(F,tuple(-g for g in ruled))
    assert set(map(abs,fixed))==set(map(abs,signed.col[4:]))
    assert set(abs(v) for c in rest for v in c)==set(map(abs,signed.col[1:4]))
    rng=Random(seed)
    result=read(p.n,signed.rows,rng.getrandbits)
    scores=[sum((result>>(j-1)&1) and bool(b) for j,b in enumerate(
            signed.public(p.lift(x))) if j)%2 for x in (0,other)]
    assert scores[0]!=scores[1]
    print("conditioned",other,len(F),len(ruled),Counter(ruled.values()),
          len(fixed),len(rest),"parity",result.bit_count(),scores,flush=True)
    return p,signed,F


if __name__=="__main__":
    layers(7,641006)
    layers(6,641007)
