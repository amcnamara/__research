"""Split a hidden polar space before enumerating local orders of guards."""
from itertools import combinations

from acquiring_an_order_before_mixed_affine_readouts import (
    acquire,add,apply,basis,bits,fill,insert,multiply,plane,polar,sample,
    simple,solver,thin,values)
from certifying_the_original_guard_order_before_witness_search import data
from minimizing_affine_tests_on_lifted_polar_families import best


def split(n,F):
    """Return bases for the finest independent normal supports, or None."""
    S=simple(n,thin(n,[polar(f) for f in F]))
    if S is None:
        return
    C=[a for f in S for a in plane(f)]
    root=list(range(len(S)))
    def rep(i):
        while root[i]!=i:
            root[i]=root[root[i]]
            i=root[i]
        return i
    B=[]
    indices=[]
    piv={}
    for j,x in enumerate(C):
        if insert(piv,x) is not None:
            B.append(x)
            indices.append(j//2)
    express=solver(B)[0]
    for j,x in enumerate(C):
        for t in bits(express(x)):
            root[rep(j//2)]=rep(indices[t.bit_length()-1])
    blocks={}
    for i,x in zip(indices,B):
        blocks.setdefault(rep(i),[]).append(x)
    return list(blocks.values())


def local_rows(n,rows,U):
    """All members of the public row span involving only normals from U."""
    F,word,cols=data(n,rows)
    forms=[set(bits(a)) for a in U]
    pool=[{0}]+forms+[multiply(a,b) for a,b in combinations(forms,2)]
    W=[word(p) for p in pool]
    rel=solver(cols+W)[1]
    return thin(n,[add(pool,r>>len(F)) for r in rel])



def group(n,F,components,bound,log):
    """Join supports of small affine relations not generated on proper subsets."""
    F,word,_=data(n,F)
    A=basis(sum(add(F,z)) for z in solver([word(polar(f)) for f in F])[1])
    cost=[len(U)-len(thin(n,[polar(f) for f in local_rows(n,F,U)]))
          for U in components]
    return join_relations(components,A,cost,bound,log)


def join_relations(components,A,cost,bound,log):
    """Group short affine supports using supplied positive component weights."""
    log.append(("excess",tuple(cost)))
    if any(not 1<=d<=bound for d in cost):
        return
    H={():[]}
    parent=list(range(len(cost)))

    def root(i):
        while i!=parent[i]:
            parent[i]=parent[parent[i]]
            i=parent[i]
        return i

    for j in range(1,min(len(cost),bound)+1):
        for I in combinations(range(len(cost)),j):
            if sum(cost[i] for i in I)>bound:
                continue
            U=[a for i in I for a in components[i]]
            H[I]=[apply(A,z>>len(U)) for z in solver(U+A)[1]]
            if j==1:
                continue
            prior=basis(a for J in combinations(I,j-1) for a in H[J])
            if len(prior)<len(H[I]):
                for i in I[1:]:
                    parent[root(i)]=root(I[0])
    classes={}
    for i in range(len(cost)):
        classes.setdefault(root(i),[]).append(i)
    kept=[]
    for I in classes.values():
        if sum(cost[i] for i in I)>bound:
            log.append(("split again",tuple(I)))
            kept.extend(components[i] for i in I)
        else:
            kept.append([a for i in I for a in components[i]])
    return kept


def recover(n,F,max_jumps=2,log=None,*,join=True):
    """Obtain the global lift after optimizing local orders independently."""
    if log is None:
        log=[]
    components=split(n,F)
    if components is None:
        return
    if join:
        components=group(n,F,components,max_jumps,log)
        if components is None:
            return
    P=[]
    for U in components:
        R=local_rows(n,F,U)
        m=len(thin(n,[polar(f) for f in R]))
        w=best(n,R,max_jumps)
        log.append((len(U),m,len(R)-m,None if w is None else len(w.tests)))
        if w is None:
            return
        for mask in reversed(w.chart.selectors):
            p=polar(add(R,mask))
            if p:
                P.append(p)
    return fill(n,F,P)


def solve(n,F,*,max_jumps=2,scale=1,draw=None,join=True):
    """One trial. Fixed max_jumps and scale guarantee both polynomial clocks.

    Allow scale times ceil(log2(n+1)) each for hidden extra tests and
    crossing rank at the promised grouping. The join=False control orders
    each finest component separately. Supply draw for replay only.
    """
    if min(n,max_jumps,scale)<0:
        raise ValueError("negative dimension or bound")
    F=tuple(map(frozenset,F))
    if any(t<0 or t>>n or t.bit_count()>2 for f in F for t in f):
        raise ValueError("quadratic primary rows expected")
    log=[]
    cert=recover(n,F,max_jumps,log,join=join)
    if cert is None:
        return "outside",None,log
    log.append(("tests",len(cert.tests)))
    if len(cert.tests)>(3+max_jumps**2)*scale*n.bit_length():
        return "outside",None,log
    x=sample(n,F,cert,draw)
    if x is None:
        return "miss",None,log
    assert not values(F,x)
    return "verified",x,log


def read(rows,**options):
    rows=tuple(map(tuple,rows))
    if any(len(c)!=3 or 0 in c or len(set(map(abs,c)))!=3 for c in rows):
        return "outside",None,[]
    parsed=acquire(rows)
    if parsed is None:
        return "outside",None,[]
    n,F,expand,_,_=parsed
    status,x,log=solve(n,F,**options)
    if x is None:
        return status,None,log
    word=expand(x)
    assert set(word)=={abs(l) for c in rows for l in c}
    assert all(any(word[abs(l)]==int(l>0) for l in c) for c in rows)
    return status,word,log
