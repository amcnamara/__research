"""Count a common odd pool and six odd rectangle tests from public triples."""
from collections import Counter
from itertools import combinations,product
from functools import reduce
from operator import xor

from finding_a_common_capacity_from_sparse_odd_probes import restrictions
from proving_the_slot_count_from_local_signed_indicators import (
    Logged,indicators,count,eliminate,verify,remap,acquire,choices)
from proving_the_slot_count_from_local_signed_indicators import (
    DirectSpan,ONE,ZERO,total,times,bit)
from proving_the_tutte_deficit_on_the_original_even_edge_bits import (
    known_count,constant,pad,envelope)


class ChainSpan(DirectSpan):
    """Eliminate a private XOR path in one formal sum before the dense span."""
    def __init__(self,P,keys):
        super().__init__(P,keys)
        self.xors = []
        self.defs = {}
        self.squares = []

    def reduce(self,p,want=False):
        if want:
            if self.xors:
                self.close()
            return super().reduce(p,True)
        if all(len(u)<2 for u in p):
            self.xors.append(p)
        else:
            private = [u[0] for u in p if len(u)==1 and u[0] not in self.order]
            if private:
                i, = private
                assert i not in self.defs
                self.defs[i] = p
            else:
                self.squares.append(p)

    def close(self):
        remaining = set(range(len(self.xors)))
        seen = {}
        for i,row in enumerate(self.xors):
            for term in row:
                if term and term[0] not in self.order and term[0] not in self.defs:
                    seen.setdefault(term,[]).append(i)
        assert all(len(v)==2 for v in seen.values())
        while remaining:
            bundle = []
            stack = [remaining.pop()]
            while stack:
                i = stack.pop()
                row = self.xors[i]
                bundle.append(row)
                for term in row:
                    for k in seen.get(term,()):
                        if k in remaining:
                            remaining.remove(k)
                            stack.append(k)
            raw = total(bundle)
            bundle.extend(self.defs[u[0]] for u in raw if u and u[0] in self.defs)
            super().reduce(self.proof.prove(total(bundle),*bundle))
        for row in self.squares:
            super().reduce(row)
        self.xors = []


def reverse_zero(P,leaves):
    """Force each leaf when all count columns vanish, including the top."""
    assert all(u in P.known for u in P.count(leaves))
    if len(leaves)==1:
        return
    h = len(leaves)//2
    U,V = leaves[:h],leaves[h:]
    ledgers = []
    carry = ZERO
    for a,b in zip(P.count(U),P.count(V),strict=True):
        s,c = P.col(a,b,carry)
        ledgers.append((a,b,carry,s,c))
        carry = c
    assert carry in P.known
    for a,b,p,s,c in reversed(ledgers):
        # s=x+y+z, c=xy+xz+yz. On Boolean inputs x=(x+xy)s+xc.
        S = s^a^b^p
        H = c^times(a,b)^times(a^b,p)
        for x,y,z in ((a,b,p),(b,p,a),(p,a,b)):
            if x in P.known:
                continue
            q = x^times(x,y)
            P.show(x,(S,q),(s,q),(H,x),(c,x),
                   (x^times(x,x),ONE^z),(y^times(y,y),x))
    reverse_zero(P,U)
    reverse_zero(P,V)


def tight(P,demands,places,extra):
    """The two known totals agree. Every vacant place must have value zero."""
    assert len(demands)==len(places)==len(extra)
    L = envelope(max(sum(map(len,demands)),sum(map(len,places)),len(extra)))
    raw,a = known_count(P,demands,L)
    target,b = known_count(P,places,2*L)
    remaining = pad(extra,L)
    w = P.count(remaining)
    P.compare(raw+remaining,target)
    A = constant(len(demands),len(b))
    carry = ZERO
    for i,(x,y) in enumerate(zip(a,w,strict=True)):
        z,h = P.col(x,y,carry)
        P.show(z^A[i],z^b[i],b[i]^A[i])
        P.show(y,z^x^y^carry,z^A[i],x^A[i],carry)
        P.show(h,h^times(x,y)^times(x^y,carry),(y,x),(carry,x^y))
        carry = h
    reverse_zero(P,remaining)
    return L


def vanish(P,named,expanded,T,neutral,details):
    """Derive neutral exclusion in the original primary bits, unconditionally."""
    lists = [[] for _ in neutral]
    for test,marks in zip(T,details['events'],strict=True):
        for event,x in zip(test,marks):
            lists[event[0]].append((bit(named[event]),x))
    goals = []
    for v,key,marked in zip(details['extra'],neutral,lists,strict=True):
        x = bit(named[key])
        for y,u in marked:
            P.prove(times(x,u),(u^times(u,y),x),(times(x,y),u))
        eq = v^ONE^total(u for y,u in marked)
        P.prove(x,(eq,x),(v,x),*(times(x,u) for y,u in marked))
        g = expanded[key]
        goals.append(P.prove(g,g^x,x))
    return goals


def screen(M,y):
    m = len(M)
    s = m-5
    if s<3 or any(len(row)!=s+5 for row in M):
        return
    rectangles,pool = [],[]
    for row in M:
        q, = (U for U in combinations(sorted(row),4) if not reduce(xor,U))
        rectangles.append(q)
        pool.append(set(row)-set(q))
    base = min(pool[0])
    origin = sorted(v^base for v in pool[0])
    atlas = []
    for S in pool:
        a, = (x for x in S if sorted(v^x for v in S)==origin)
        atlas.append([a^i for i in origin])

    sign = restrictions(M,y)
    fixed = []
    neutral = []
    for group in zip(*atlas):
        T = tuple(enumerate(group))
        test = sign(T)
        if not test:
            return
        (fixed if test[-1] else neutral).append(T)
    assert len(fixed)==s and len(neutral)==1
    sparse = []
    for i,j in combinations(range(m),2):
        for a,b in product(combinations(rectangles[i],2),combinations(rectangles[j],2)):
            T = ((i,a[0]),(i,a[1]),(j,b[0]),(j,b[1]))
            test = sign(T)
            if test and test[-1]:
                sparse.append(T)
    return fixed,sparse,neutral[0]


def disjoint(sparse,n=6):
    """At three special labels per bank only six supports are required."""
    for tests in combinations(sparse,n):
        if len(set().union(*tests))==4*n:
            return list(tests)



def signed(C,*,check_shortcut=False):
    _,rows = remap(C)
    n,F,*_ = acquire(rows)
    M,y,_ = choices(n,F)
    fixed,sparse,neutral = screen(M,y)
    picked = disjoint(sparse)
    reject = picked is not None
    if not reject:
        picked = disjoint(sparse,5)
        if not picked:
            return
    T = fixed+picked
    stats,expanded = Counter(),{}
    P = Logged(rows)
    named = indicators(rows,n,F,M,y,fixed+sparse,P,stats,
                       expanded=expanded,span=ChainSpan)
    stats.update(base=len(P.gates),points=sum(map(len,M)),sparse=len(sparse))
    if check_shortcut:
        assert not eliminate(P,named,fixed+sparse,stats)
    detail = dict(tests=T,neutral=neutral,labels=named)
    if reject:
        count(P,named,T,1,len(M),stats,detail)
        goals = None
    else:
        count(P,named,T,1,len(M),stats,detail,combine=tight)
        goals = vanish(P,named,expanded,T,neutral,detail)
    stats.update(P.kind)
    return P.certificate(rows,goals),goals,stats,detail
