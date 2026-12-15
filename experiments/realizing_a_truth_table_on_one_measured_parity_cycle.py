"""Build a single parity circuit with a prescribed answer at one conflict.

A truth table is a Python integer. Bit y means the value at assignment y.
Charges are one-hot site masks just as in the older mixed-input controls.
"""
from dataclasses import dataclass
from collections import Counter
from itertools import combinations

from check_bisections_of_path_products_on_mixed_equations import (
    pair, columns, closure, projection, rank,
)
from bisecting_the_residual_implications_of_hidden_parity_gates import up
from charging_a_conflict_through_hidden_high_products import Conflict
from recovering_the_activated_cubic_system_from_one_hidden_map import Span


@dataclass
class Circuit:
    k: int
    names: dict
    gates: list
    pins: tuple
    paid: tuple
    sides: tuple
    steps: int

    @property
    def n(self):
        return len(self.names)+2  # two idle old names precede all items

    def lists(self):
        H=[t for g in self.gates for t in pair(*g)]
        a,b=self.sides
        i,s=self.pins
        F=[t for t in H if t!=(i|a|b,i)]
        return H,F

    def words(self):
        for y in range(1<<self.k):
            yield sum(j for j,t in self.names.items() if t>>y&1)


def trail(edges,start):
    """Hierholzer with edge IDs, including parallel transitions."""
    adj={}
    for j,(a,b,w,p) in enumerate(edges):
        adj.setdefault(a,[]).append((b,j))
        adj.setdefault(b,[]).append((a,j))
    used=set()
    path=[]
    stack=[(start,None)]
    while stack:
        a,_=stack[-1]
        if adj[a]:
            b,j=adj[a].pop()
            if j not in used:
                used.add(j)
                stack.append((b,j))
        else:
            b,j=stack.pop()
            if j is not None:
                w,p=edges[j][2:]
                path.append((stack[-1][0],b,w,p))
    assert len(path)==len(edges)
    return list(reversed(path))


class Build:
    def name(self,table):
        j=4<<len(self.truth)
        self.truth[j]=table
        return j

    def __init__(self,k,answer):
        self.k=k
        self.whole=(1<<(1<<k))-1
        assert k>=1 and 0<answer<self.whole
        self.truth={}
        self.i=self.name(self.whole)
        self.a=self.name(answer)
        self.b=self.name(self.whole^answer)
        self.paid=tuple(self.name(sum(1<<y for y in range(1<<k) if y>>j&1))
                        for j in range(k))
        self.s=self.name(self.whole)

    def switches(self):
        edges=[(0,self.whole,self.i,self.s)]
        stack=[self.whole,self.truth[self.a],self.truth[self.b]]
        while stack:
            U=stack.pop()
            if U.bit_count()==1:
                continue
            p=next(p for p in self.paid if 0<U&self.truth[p]<U)
            high=U&self.truth[p]
            low=U^high
            w=self.name(U)
            edges.extend(((0,U,w,self.s),(low,high,w,p)))
            stack.extend((low,high))
        for j in range(1<<self.k):
            U=1<<j
            w=self.name(U)
            edges.extend(((0,U,w,self.s),(0,U,w,self.paid[0])))
        assert len(edges)==6*(1<<self.k)-5
        return trail(edges,self.truth[self.a])

    def join(self,path,compact=False):
        i,a,b=self.i,self.a,self.b
        gates=[(i,1,a,b,1)]
        # Each join connects an old ordered name (v,r) to (l,w).
        # The general version gives it a fresh middle bit, even at a return.
        def homogeneous(chain):
            gates.extend((m,1,j,k,0) for j,m,k in zip(chain,chain[1:],chain[2:]))

        v,r,state=i,a,self.truth[a]
        for index,(before,after,w,p) in enumerate(path):
            assert state==before
            assert before&after==0 and self.truth[w]==before|after
            high=self.truth[w]&self.truth[p]
            assert high in (before,after)
            sign=int(high!=before)
            l,z=self.name(before),self.name(after)
            if compact:
                if index:
                    homogeneous([v,r,l,w])
                else:
                    assert r==w
                    homogeneous([v,r,l])
            else:
                homogeneous([v,r,self.name(before),l,w])
            gates.extend(((w,1,l,p,sign),(w,1,z,p,sign^1)))
            v,r,state=w,z,after
        assert state==self.truth[b]
        if compact:
            assert v==b
            homogeneous([r,v,i])
        else:
            homogeneous([v,r,self.name(state),b,i])
        return Circuit(self.k,self.truth,gates,(i,self.s),self.paid,(a,b),len(path))


def realize(k,answer):
    plan=Build(k,answer)
    out=plan.join(plan.switches())
    assert out.n==k+21*(1<<k)-11 and len(out.gates)==30*(1<<k)-21
    return out


def compact_majority():
    """A shorter trail for the physical test. Use 17 switches and 69 gates."""
    T=Build(3,232)
    # Give physical positions 5..10 to these six truth tables, then the paid bits.
    T.truth={T.i:255,T.a:232,T.b:23}
    names={255:T.i,232:T.a,23:T.b}
    for w in (21,34,68,85,168,170):
        names[w]=T.name(w)
    p,q,r,s=[T.name(t) for t in (170,204,240,255)]
    T.paid=(p,q,r)
    T.s=s
    states=[232,0,21,2,32,136,34,0,68,17,4,64,168,0,85,170,0,23]
    switches=[s,p,p,r,q,q,p,p,q,q,r,p,p,p,p,p,s]
    path=[(a,b,names[a|b],c) for a,b,c in zip(states,states[1:],switches)]
    return T.join(path,compact=True)


def cycle(C):
    """Check all incidences sparsely. No full coefficient matrix required."""
    Q=set()
    edges=[]
    scopes=set()
    affine=0
    for i,b,u,v,e in C.gates:
        assert b==1 and len({i,u,v})==3
        assert (i|u|v) not in scopes
        scopes.add(i|u|v)
        edges.append((i|u,i|v))
        Q.update(edges[-1])
        if e:
            affine^=i
    assert len(Q)==len(scopes)==len(edges)
    assert not affine
    assert all(u|v not in Q for i,b,u,v,e in C.gates)
    seen=set()
    graph={x:set() for x in Q}
    for x,y in edges:
        graph[x].add(y)
        graph[y].add(x)
    assert all(len(S)==2 for S in graph.values())
    stack=[edges[0][0]]
    while stack:
        i=stack.pop()
        if i not in seen:
            seen.add(i)
            stack.extend(graph[i]-seen)
    assert seen==Q


def check(C,full=True,force=True):
    H,F=C.lists()
    a,b=C.sides
    i,s=C.pins
    free=sum(C.paid)
    deleted=free|s
    assert len(H)==len(F)+1 and len(set(H))==len(H)
    assert all((m&deleted).bit_count()<=1 for m,v in H)
    assert all((m&~v&~deleted).bit_count()<=1 for m,v in F)
    cycle(C)
    if full:
        assert closure(C.n,F)[0]==set(H)
        V,L=columns(C.n,H)
        assert rank(V)==rank(projection(L))==len(C.gates)-1
        assert Span(V).null==[(1<<len(V))-1]
    state=up(H,i|s,i|s)
    assert state and not state[0]&(a|b|free)
    job=Conflict(C.n,H)
    action,block,_,_=job.node(i|s,i|s)
    assert action=='SPLIT' and block==a|b
    for j,x in enumerate(C.words()):
        assert x&i and x&s and bool(x&a)!=bool(x&b)
        assert j==sum(1<<q for q,p in enumerate(C.paid) if x&p)
        assert bool(x&a)==bool(C.names[a]>>j&1)
        assert all(m&x!=v for m,v in H)
        if force:
            pins=deleted|i
            state=up(H,pins,x&pins)
            assert state and state[0]&a and not (state[1]^x)&a


def majority(k):
    assert k%2==1
    return sum(1<<j for j in range(1<<k) if 2*j.bit_count()>k)


def immunity(C):
    """Evaluation rank from the deletion coordinates actually selected."""
    k=C.k
    assert C.names[C.sides[0]]==majority(k)
    for side in (0,1):
        points=[x for x in C.words() if bool(x&C.sides[0])==side]
        for d in ((k-1)//2,(k+1)//2):
            terms=[sum(T) for j in range(d+1) for T in combinations(C.paid,j)]
            rows=[sum(1<<j for j,t in enumerate(terms) if x&t==t) for x in points]
            assert rank(rows)==len(points)==1<<(k-1)
            assert (len(terms)==len(points))==(2*d<k)


def main():
    counts=Counter()
    for k in (1,2,3):
        for a in range(1,(1<<(1<<k))-1):
            C=realize(k,a)
            check(C,full=k<=2 or a==majority(3))
            counts[k]+=1
    print('nonconstant functions',dict(counts))
    for k in (3,5,7):
        C=realize(k,majority(k))
        check(C,full=k<=3)
        immunity(C)
        print('majority',k,C.n,len(C.gates),1<<(k-1))
    C=compact_majority()
    check(C)
    immunity(C)
    print('compact majority',C.n,len(C.gates),C.steps)


if __name__=='__main__':
    main()
