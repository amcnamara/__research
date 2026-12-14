"""Find a word after independent local affine restrictions and row mixing."""
from functools import lru_cache
from itertools import combinations
from secrets import randbits

from selecting_an_affine_product_with_cubic_coefficient_equations import factors
from types import SimpleNamespace

from acquiring_an_order_before_mixed_affine_readouts import (
    acquire,add,apply,basis,bits,insert,kernel,polar,solver,thin,units,values)
from certifying_the_original_guard_order_before_witness_search import (
    check,data,recognize,write)
from recognizing_a_mixed_guard_span_with_one_extra_quadratic import (
    recognize as one_extra)
from filtering_a_hidden_binary_system_by_one_more_quadratic import pullback
from keeping_quadratic_tests_out_of_the_recovered_guard_order import ordered
from recovering_independent_polar_components_from_mixed_rows import local_rows


def images(n,P):
    """Full polar basis P. Matrices are stored by columns."""
    return [[sum(t^e for t in f if t&e) for e in units(n)] for f in P]


def finest(n,P):
    """All normal-space actions taking every polar back into the same span."""
    if not P:
        return []
    m=len(P)
    M=images(n,P)
    rels=solver([a for C in M for a in C])[1]
    # For each relation on contraction columns enforce the same relation
    # on their images. The m rows of unknown coefficients use m bits each.
    patterns=[[sum(((C[j]>>x)&1)<<k for k,C in enumerate(M))
               for j in range(n)] for x in range(n)]
    def constraints():
        for rel in rels:
            terms=[divmod(i.bit_length()-1,n) for i in bits(rel)]
            for row in patterns:
                r=0
                for k,j in terms:
                    r^=row[j]<<(k*m)
                if r:
                    yield r
    groups=[units(m)]
    for op in kernel(m*m,constraints()):
        cols=[op>>(m*j)&((1<<m)-1) for j in range(m)]
        out=[]
        for B in groups:
            C=[apply(cols,a) for a in B]
            count=0
            for S in (C,[a^b for a,b in zip(B,C)]):
                K=[apply(B,u) for u in solver(S)[1]]
                if K:
                    out.append(K)
                    count+=len(K)
            if count!=len(B):
                return
        groups=out
    parts=[basis(x for C in images(n,[add(P,z) for z in G]) for x in C)
           for G in groups]
    if len(basis(x for U in parts for x in U))==sum(map(len,parts)):
        return parts


def right_inverse(n,B):
    columns=[sum(((a>>i)&1)<<j for j,a in enumerate(B)) for i in range(n)]
    pre=solver(columns)[0]
    assert all(pre(x) is not None for x in units(len(B)))
    return pre


def supports(parts,A,bound):
    """List new dimensions on bounded supports in decreasing order."""
    H={():[]}
    tests=[]
    for j in range(1,min(len(parts),bound)+1):
        for I in combinations(range(len(parts)),j):
            V=[v for i in I for v in parts[i]]
            H[I]=[apply(A,z>>len(V)) for z in solver(V+A)[1]]
            prev=basis(a for J in combinations(I,j-1) for a in H[J])
            gain=len(H[I])-len(prev)
            if gain and j>1:
                tests.append((-gain,I))
    return sorted(tests)


def blocks(parts,edges):
    groups=[(j,) for j in range(len(parts))]
    for I in edges:
        if len(I)>1:
            merged=[G for G in groups if set(G).intersection(I)]
            groups=[G for G in groups if G not in merged]
            groups.append(tuple(sorted(j for G in merged for j in G)))
    return groups


def affine_blocks(parts,A):
    # Row reduce inside the polar support so that a pre-existing direct
    # decomposition is respected even if the affine input rows were mixed.
    U=[a for V in parts for a in V]
    labels=[i for i,V in enumerate(parts) for _ in V]
    piv={}
    for v in solver(U+A)[1]:
        insert(piv,v&((1<<len(U))-1))
    for i in sorted(piv):
        for j in piv:
            if i!=j and piv[j]>>i&1:
                piv[j]^=piv[i]
    return blocks(parts,({labels[t.bit_length()-1] for t in bits(r)}
                         for r in piv.values()))


def clusters(parts,A,bound,valid,trace):
    groups=[(i,) for i in range(len(parts))]
    if not all(valid(I) for I in groups):
        return
    if len(groups)<=1:
        return groups
    full=affine_blocks(parts,A)
    if all(valid(I) for I in full):
        trace.append(("complete",len(full)))
        return full
    tests=supports(parts,A,bound)
    short=blocks(parts,(I for _,I in tests))
    if all(valid(I) for I in short):
        trace.append(("short",len(short)))
        return short
    for neg,I in tests:
        touched=[G for G in groups if set(I).intersection(G)]
        if len(touched)==1:
            continue
        J=tuple(sorted(j for G in touched for j in G))
        accept=len(J)<=bound and valid(J)
        trace.append(("join",-neg,I,J,accept))
        if accept:
            groups=[G for G in groups if G not in touched]+[J]
    return groups


def short_basis(n,J):
    # At most 4095 combinations. A larger piece goes through the ordinary
    # certificate test, which performs polynomial selector elimination.
    if len(J)>12 or all(factors(p) is not None for p in J):
        return J
    piv={}
    chosen=[]
    for z in range(1,1<<len(J)):
        p=add(J,z)
        if factors(p) is not None and insert(piv,z) is not None:
            chosen.append(p)
            if len(chosen)==len(J):
                return chosen
    return J


def decompose(n,rows,*,bound=2,extras=1,log=None):
    if log is None:
        log=[]
    if bound<1 or extras<0:
        raise ValueError("invalid component budget")
    F,word,cols=data(n,rows)
    if solver(cols)[0](word({0})) is not None:
        log.append(("contradiction",))
        return
    P=thin(n,[polar(f) for f in F])
    parts=finest(n,P)
    if parts is None:
        return
    log.append(("pieces",tuple(map(len,parts))))
    R=[add(F,z) for z in solver([word(polar(f)) for f in F])[1]]
    A=basis(sum(f) for f in R)
    pre=solver([sum(f) for f in R])[0]

    @lru_cache(None)
    def local(I):
        # Ordered nonlinear rows are local. A unary can span pieces, so
        # subtract the full local affine rank before adding lower bounds.
        if len(I)>1:
            singles=[local((i,)) for i in I]
            lost=sum(max(0,len(cert.extra)-len(basis(C))) for _,_,cert,C in singles)
            if lost>extras:
                return
        U=[a for i in I for a in parts[i]]
        back=right_inverse(n,U)
        H=local_rows(n,F,U)
        J=[pullback(len(U),f,back) for f in H]
        if len(I)==1:
            J=short_basis(len(U),J)
        else:
            prior=[]
            shift=0
            for i in I:
                V,K,_,_=local((i,))
                prior.extend({x<<shift for x in p} for p in K)
                shift+=len(V)
            J=thin(len(U),prior+J)
        if extras==1:
            path=one_extra(len(U),J)
            if path is None:
                return
            _,encode,C=data(len(U),J)
            cert=write(len(U),encode,C,path)
            assert check(len(U),J,extras,cert)
        else:
            cert=recognize(len(U),J,extras)
        if cert is not None:
            internal=[sum(add(H,z)) for z in solver([word(polar(f)) for f in H])[1]]
            return U,J,cert,internal

    groups=clusters(parts,A,bound,lambda I:local(I) is not None,log)
    if groups is None:
        return
    cells=[local(I) for I in groups]
    if sum(len(thin(len(V),[polar(f) for f in H])) for V,H,_,_ in cells)!=len(P):
        log.append(("missing lifts",))
        return
    U=[u for V,_,_,_ in cells for u in V]
    piv={}
    for _,_,_,C in cells:
        for a in C:
            insert(piv,a)
    B=solver(U)[0]
    tests=[]
    for z in solver(U+A)[1]:
        a=apply(A,z>>len(U))
        if insert(piv,a) is not None:
            tests.append((B(a),int(0 in add(R,pre(a)))))
    known={}
    for a in U:
        insert(known,a)
    fixed=[a for a in A if insert(known,a) is not None]
    b=sum(int(0 in add(R,pre(a)))<<i for i,a in enumerate(fixed))
    aff=right_inverse(n,U+fixed)
    log.append(("clusters",tuple((len(V),len(cert.extra)) for V,_,cert,_ in cells)))
    log.append(("links",len(tests),len(fixed)))
    return cells,tests,lambda x:aff(x|(b<<len(U)))


def local_words(cell,tests,offset,repeats,draw):
    U,F,cert,_=cell
    d=len(U)
    flags=tuple((m>>1,1^(m&1)) for m in cert.activations)
    names=solver([v>>1 for v in cert.flags])[0]
    masks=[a>>offset&((1<<d)-1) for a,_ in tests]
    labels=[names(a) for a in masks]
    shifts=[apply(cert.flags,a)&1 for a in labels]
    Q=[F[i] for i in cert.extra]
    for z in range(1<<len(tests)):
        out=[(a,1^b^(z>>j&1)) for j,(a,b) in enumerate(zip(labels,shifts))]
        if any(not a and not b for a,b in out):
            continue
        w=SimpleNamespace(flags=flags,chart=cert,tests=out)
        for _ in range(repeats):
            x=ordered(d,w,Q,draw)
            if x is not None:
                assert not values(F,x)
                assert z==sum(((a&x).bit_count()%2)<<i for i,a in enumerate(masks))
                yield z,x
                break


def solve(n,F,*,bound=2,extras=1,scale=1,draw=randbits):
    log=[]
    if scale<0:
        raise ValueError("negative scale")
    F=list(map(set,F))
    result=decompose(n,F,bound=bound,extras=extras,log=log)
    if result is None:
        return ("empty" if ("contradiction",) in log else "outside"),None,log
    cells,tests,lift=result
    if len(tests)>(1+bound*(1<<bound))*scale*n.bit_length():
        return "outside",None,log
    target=sum(b<<j for j,(_,b) in enumerate(tests))
    table={0:0}
    offset=0
    for cell in cells:
        words=list(local_words(cell,tests,offset,len(cells).bit_length()+1,draw))
        table={a^b:x|(y<<offset) for a,x in table.items() for b,y in words}
        log.append(("step",len(words),len(table)))
        if not table:
            break
        offset+=len(cell[0])
    if target not in table:
        return "miss",None,log
    x=lift(table[target])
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
    w=expand(x)
    assert set(w)=={abs(l) for c in rows for l in c}
    assert all(any(w[abs(l)]==int(l>0) for l in c) for c in rows)
    return status,w,log
