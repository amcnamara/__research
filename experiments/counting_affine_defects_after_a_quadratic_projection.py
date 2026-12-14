"""Exact live-row budget on any specified polar cut, in the original variables."""
from itertools import combinations
from random import Random
from typing import NamedTuple

from acquiring_an_order_before_mixed_affine_readouts import (
    add, apply, basis, bits, insert, kernel, multiply, plane, polar, solver, thin,
    units, values)
from certifying_the_original_guard_order_before_witness_search import (
    check, data, recognize)
from cutting_several_global_quadratics_out_of_hidden_components import (
    ordered, proposals, recover, simple_span)
from recovering_independent_polar_components_from_mixed_rows import local_rows
from recovering_locally_restricted_guard_spaces_from_public_rows import (
    finest, images)
from trying_both_quadratic_connections_before_the_guard_chart import (
    coupled, cuts, mixed)


def components(n,K):
    """Use the archived centroid with the idempotence restriction reinstated.

    K is an independent list of pure polar rows. Only actual contraction
    columns are used, so no action on complementary normals is requested.
    """
    if not K:
        return []
    m=len(K)
    M=images(n,K)
    rels=solver([a for C in M for a in C])[1]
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
    ops=kernel(m*m,constraints())

    def columns(op):
        return [(op>>(m*j))&((1<<m)-1) for j in range(m)]
    def discrepancy(op):
        C=columns(op)
        return sum((apply(C,b)^b)<<(m*j) for j,b in enumerate(C))
    groups=[units(m)]
    for u in solver([discrepancy(op) for op in ops])[1]:
        proj=apply(ops,u)
        assert discrepancy(proj)==0
        C=columns(proj)
        out=[]
        for G in groups:
            H=[apply(C,x) for x in G]
            for J in (H,[x^y for x,y in zip(G,H)]):
                W=basis(J)
                if W:
                    out.append(W)
        groups=out
    result=[]
    for G in groups:
        B=[add(K,v) for v in G]
        U=basis(x for C in images(n,B) for x in C)
        result.append((U,B))
    assert sum(len(B) for _,B in result)==m
    assert len(basis(x for U,_ in result for x in U))==sum(len(U) for U,_ in result)
    return result


class Audit(NamedTuple):
    omitted: int
    off_diagonal: int
    radical: int
    blocks: list
    affine: list
    keep: list
    live: list

    @property
    def defect(self):
        return len(self.live)-self.omitted


def profile(n,rows,K):
    """Return the exact cost after retaining every affine and full local row."""
    _,word,_=data(n,rows)
    F=thin(n,rows)
    S=thin(n,[polar(f) for f in F])
    K=thin(n,K)
    assert all(polar(g)==g for g in K)
    lift,relations=solver([word(polar(f)) for f in F])
    A=[add(F,z) for z in relations]
    R=A+[add(F,lift(word(g))) for g in K]
    keep=A.copy()
    stats=[]
    blocks=[]
    for U,G in components(n,K):
        H=local_rows(n,R,U)
        kept=len(thin(n,[polar(f) for f in H]))
        assert kept<=len(G)
        stats.append((len(U),len(G),kept))
        keep.extend(H)
        blocks.append(U)
    used={}
    for U in blocks:
        for a in U:
            insert(used,a)
    free=[a for a in units(n) if insert(used,a) is not None]
    diagonal=[word(polar(multiply(set(bits(a)),set(bits(b)))))
              for U in blocks+[free] for a,b in combinations(U,2)]
    d=len(basis(diagonal+[word(f) for f in S]))-len(diagonal)
    keep=thin(n,keep)
    piv={}
    for f in keep:
        insert(piv,word(f))
    live=[f for f in F if insert(piv,word(f)) is not None]
    assert len(piv)==len(F)
    assert all(solver([word(f) for f in keep+live])[0](word(g)) is not None
               for g in F)
    result=Audit(len(S)-len(K),d,len(free),sorted(stats),A,keep,live)
    assert result.defect==sum(b-c for _,b,c in stats)
    assert 0<=d<=result.omitted
    return result


def sharp():
    a,b,c,d,x,u,v,y,z,l,m,r,s=units(13)
    F=[{a|b,r},{c|d,s},{a|x,r},{a|c,b,x,c},{c|u,s},{c|v,v,d,s},
       {b|y,r},{b|z,z,a,r},{d|l,s},{d|m,c,m,s},{b|d,r,s,x,c,b},{r|s}]
    T=[F[2]^F[0],F[2]^F[3]^F[0],F[10]^F[3]^F[0]^F[1]]
    T.extend(F[i]^F[j] for i,j in [(4,1),(5,1),(6,0),(7,0),(8,1),(9,1)])
    T.append(F[-1])
    assert check(13,T,0,recognize(13,T,0))
    assert len(thin(13,F+T))==len(F)
    return F


def score(n,R):
    table=[int(not values(R,x)) for x in range(1<<n)]
    count=sum(table)
    for u in units(n):
        for x in range(1<<n):
            if x&u:
                table[x]^=table[x^u]
    return count,max((x.bit_count() for x,v in enumerate(table) if v),default=-1)

def independent_score(n,F,K):
    """Compare the charge with the truth tables constant on each fiber."""
    def truth(f):
        return sum(int(bool(values([f],v)))<<v for v in range(1<<n))
    def fixed(U,g):
        return all(values([g],t)==values([g],0)
                   for t in kernel(n,U)) and all(
            values([g],v^t)==values([g],v)
            for t in kernel(n,U) for v in units(n))
    B=[U for U,_ in components(n,K)]
    count=0
    tables=[truth(f) for f in F]
    for U in B:
        valid=[]
        for z in range(1<<len(F)):
            f=add(F,z)
            if fixed(U,f):
                valid.append(apply(tables,z))
        count+=len(basis(valid))
    return count


def stress():
    F=sharp()
    P=[polar(f) for f in F]
    assert ((1,2),"omit",()) in proposals(13,P,2,quick=True)
    K=P[2:]
    q=profile(13,F,K)
    assert (q.omitted,q.off_diagonal,q.radical,q.defect)==(2,2,0,9)
    assert q.blocks==[(2,1,1),(5,4,0),(6,5,0)] and not q.affine
    assert independent_score(13,F[2:],K)==1
    assert score(13,q.live)==(96,10) and score(13,F)==(88,10)
    # Append a duplicate, a zero, two affine equations with one pivot,
    # and three polar-radical directions. Restore the pivot explicitly.
    a,b,c=units(16)[-3:]
    G=F+[F[0],set(),{a,b,0},{a,b,0}^F[1]]
    w=profile(16,G,K)
    assert w.blocks==q.blocks and w.defect==9 and w.radical==3
    assert len(w.affine)==1 and len(w.keep)==2 and len(w.live)==11
    for v in range(1<<13):
        for t in range(8):
            x=v|(t<<13)
            assert (not values(G,x))==(
                (not values(F,v)) and ((t&1)^((t>>1)&1))==1)
    print("sharp",q.blocks,"live",len(q.live),"degree",score(13,q.live),
          "all",score(13,F),"restored",score(16,G),flush=True)


def non_simple():
    # The actual emitted alternative cut, augmented by an affine tail on
    # the missing nonsimple member. The external factor is retained too.
    P=[{17,5},{18,10},{17,18},{17},{48}]
    assert ((3,5),((0,3),)) in cuts(6,list(map(plane,P)),(),(0,1,2),6)
    K=[add(P,z) for z in kernel(len(P),(3,5))]
    assert K==[{5,10},{17},{48}]
    assert simple_span(6,K,3,[])==K[1:]
    for attach in (False,True):
        F=[p.copy() for p in P]+[{192}]
        if attach:
            F[0]^={64}
        q=profile(8,F,K+[{192}])
        assert q.blocks==[(2,1,1),(6,3,3-int(attach))]
        assert q.defect==int(attach)
        print("nonsimple",attach,q.blocks,score(8,F),flush=True)

    # On a second supplied cut every nonzero remaining polar is rank four.
    # The full endomorphism space contains operators that are not projections.
    P=[{5},{10},{9},{6}]
    K=[add(P,z) for z in kernel(4,(7,12))]
    assert finest(4,K) is None and components(4,K)[0][0]
    assert profile(4,P,K).blocks==[(4,2,2)]
    assert simple_span(4,K,3,[])==[]
    print("idempotent",K,flush=True)

    for t in (2,4,8,16):
        n=2*t
        F=[{3<<(2*i)} for i in range(t)]
        K=[F[0]^f for f in F[1:]]
        q=profile(n,F,K)
        assert q.blocks==[(n,t-1,t-1)] and q.off_diagonal==0
        assert not any(plane(add(K,z)) for z in range(1,1<<(t-1)))
        U=components(n,K)[0][0]
        whole=local_rows(n,F,U)
        assert len(whole)==t and len(finest(n,[polar(f) for f in whole]))==t
        print("even",t,"simple 0","restored",len(whole),flush=True)


def anchors():
    for separate in (False,True):
        for tails in (False,True):
            n,F=coupled(4,separate,tails)
            G=mixed(n,F,37)
            path=[]
            H,charts,Q,W=recover(n,G,bound=2,log=path)
            masks=next(t[3] for t in path if t[0]=="cut")
            S=thin(n,[polar(f) for f in G])
            P=simple_span(n,S,2,[])
            K=[add(P,z) for z in kernel(len(P),masks)]
            q=profile(n,G,K)
            assert q.radical==0 and not q.affine
            assert q.omitted==2 and q.defect==(0 if separate else 1+int(tails))
            assert len(q.live)==len(Q) and len(q.keep)==len(H)
            x=ordered(n,W,Q,Random(7).getrandbits)
            assert x is not None and not values(G,x)
            print("anchor",separate,tails,masks,q.blocks,
                  "cross",q.off_diagonal,"live",len(Q),"word",x,flush=True)

def signed():
    from checking_the_readout_after_recovering_mixed_polar_families import (
        Field, Selector, acquire, calls, controls, encode, packet, probe)
    from cutting_several_global_quadratics_out_of_hidden_components import solve
    controls()
    forced=[]
    for bad in (False,True):
        for sign in (0,1):
            F=sharp()+([{1},{0,2048}] if bad else [])
            rows,mark=encode(13,mixed(13,F,37),sign,14)
            n,G,expand,gates,free=acquire(rows)
            assert n==13 and not free
            count,degree=score(n,G)
            status,x,log=solve(n,G,bound=2,draw=Random(7).getrandbits)
            print("signed",bad,sign,len(rows),count,degree,status,x,log[:1],flush=True)
            if bad:
                assert not count and x is None
                continue
            assert count==88 and degree==10 and status=="verified"
            witness=expand(x)
            assert all(any(witness[abs(u)]==int(u>0) for u in row) for row in rows)
            sel=Selector(witness,rows,sign)
            probe(Field(sel.Q),sel)
            assert sel.variables[2*len(witness)+1]==sign
            forced.append(sign)
    calls(packet(),forced)

if __name__=="__main__":
    stress()
    non_simple()
    anchors()
    signed()
