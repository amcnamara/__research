"""Use the existing pair and triple names for arbitrary binary PC lines.

The proof checker operates on the measured names over the formal ring.
Only source bookkeeping takes place in the Boolean quotient.
"""

from itertools import combinations_with_replacement, product
from functools import reduce
from operator import or_

from proving_the_midpoint_rejections_on_the_measured_rows import (
    Check, Proof, ONE, decode, emit, monomial, raw, set_parity, times, total, var, value,
)
from recovering_the_activated_cubic_system_from_one_hidden_map import recover


def blocks(m):
    bits = [1 << i for i in raw.bits(m)]
    return [sum(bits[j:j+3]) for j in range(0,len(bits),3)]


def mask(B):
    return reduce(or_, B, 0)


class Pack(Proof):
    def expansion(self,m):
        return reduce(times, map(self.Q,blocks(m)), ONE)

    def checked(self,F,u):
        assert self.lines[u] == total(self.expansion(m) for m in F)
        return F,u

    def plus(self,*L):
        return self.checked(total(p for p,_ in L),self.add(*(u for _,u in L)))

    def link(self,A,i):
        if not i:
            return self.add(0,0)
        return self.step(tuple(2*j+1 for j in raw.bits(A)),2*i.bit_length()-1)

    def exchange(self,A,i,B,j):
        # Q(A+i) Q(B+j) + Q(A+j) Q(B+i), with zero as a blank slot.
        L = self.mul(self.link(A,i),self.Q(B|j))
        R = self.mul(self.link(A,j),self.Q(B|i))
        middle = self.add(self.mul(self.link(B,j),self.Q(i)),
                          self.mul(self.link(B,i),self.Q(j)))
        u = self.add(L,R,self.mul(middle,self.Q(A)))
        assert self.lines[u] == (times(self.Q(A|i),self.Q(B|j)) ^
                                 times(self.Q(A|j),self.Q(B|i)))
        return u

    def reorder(self,F):
        # Flatten into bins of three slots. Blanks and local repetitions
        # already have their correct representative Q; no Boolean step on a Q.
        slots = []
        for m in F:
            part = [1<<i for i in raw.bits(m)]
            assert len(part) <= 3
            slots.extend(part + [0]*(3-len(part)))
        original = reduce(times,map(self.Q,F),ONE)
        corrections = []

        def swap(x,y):
            if x//3 != y//3:
                a,b = x-x%3,y-y%3
                A = mask(slots[z] for z in range(a,a+3) if z!=x)
                B = mask(slots[z] for z in range(b,b+3) if z!=y)
                u = self.exchange(A,slots[x],B,slots[y])
                for t in range(0,len(slots),3):
                    if t not in (a,b):
                        u = self.mul(u,self.Q(mask(slots[t:t+3])))
                corrections.append(u)
            slots[x], slots[y] = slots[y], slots[x]

        while True:
            first = {}
            for x,i in enumerate(slots):
                if not i:
                    continue
                if i in first:
                    y = first[i]
                    z = y-y%3+(y+1)%3
                    swap(x,z)
                    assert slots[y]==slots[z]
                    slots[z] = 0
                    break
                first[i] = x
            else:
                break
        want = sorted(set(slots)-{0})
        for x,i in enumerate(want):
            y = slots.index(i)
            if x!=y:
                swap(x,y)
        assert total(self.lines[u] for u in corrections) == original ^ self.expansion(mask(F))
        return corrections

    def multiply(self,line,m):
        F,u = line
        assert m.bit_count() <= 3
        L = [self.mul(u,self.Q(m))]
        for t in sorted(F):
            L.extend(self.reorder(blocks(t)+[m]))
        return self.checked(set_parity(t|m for t in F), self.add(*L))

    def activate(self,m,b):
        scope = tuple(2*j+((b>>j)&1) for j in raw.bits(m))
        F = {b}
        for j in raw.bits(m^b):
            F |= {t | (1<<j) for t in F}
        return self.checked(F,self.corner(scope))


def replay(k,cap):
    V = Check(k.N,k.rows,k.pins)
    for op in k.ops:
        V.op(*op)
    assert V.lines==k.lines and V.cost==k.cost and V.cost['degree']<=cap
    return dict(V.cost)


def swaps():
    N,rows,_,_ = emit(6,[],2,165)
    p = Pack(N,rows)
    triples = list(combinations_with_replacement([1<<i for i in range(6)],3))
    for (a,b,i),(c,d,j) in product(triples,repeat=2):
        p.exchange(a|b,i,c|d,j)
    print('overlap',N,len(rows),len(triples)**2,replay(p,3))
    N,rows,_,_ = emit(12,[],2,165)
    p = Pack(N,rows)
    # Insertion at the first position of three full groups.
    for A in ([14,112,896,1], [14,112,896,3], [14,112,896,7],
              [14,112,896,2|16|128], [14,14,14,14], [7,56,448,3584]):
        p.reorder(A)
    print('four blocks',N,len(rows),replay(p,4))


def pyramid(h):
    pre = [0]*(h+1)
    V = list(range(h+1))
    while len(V)>1:
        layer = []
        for x,y in zip(V,V[1:]):
            layer.append(len(pre))
            pre.append((1<<x)|(1<<y))
        V = layer
    return pre


def static(pre,cap):
    # After setting both padding bits to zero, monomial multiples of a
    # propagation axiom identify supports differing by the child bit.
    target = 1<<(len(pre)-1)
    todo,seen = [0],{0}
    while todo:
        w = todo.pop()
        assert not w&target
        for i,p in enumerate(pre):
            b = 1<<i
            if w&p==p and (w&~b&~p).bit_count()<=cap:
                u = w^b
                if u not in seen:
                    seen.add(u)
                    todo.append(u)
    return len(seen)


def clauses(pre):
    z = 1<<len(pre)
    F = {(v|3*z,b) for v,p in ((1<<i,p) for i,p in enumerate(pre))
         if not p for b in (0,z,2*z,3*z)}
    F.update((p|1<<i,p) for i,p in enumerate(pre) if p)
    sink = z>>1
    F.update((sink|3*z,sink|b) for b in (0,z,2*z,3*z))
    return sorted(F)


def build(h):
    pre = pyramid(h)
    H = clauses(pre)
    n = len(pre)+2
    N,rows,labels,_ = emit(n,H,2,165)
    P = Pack(N,rows)
    order = [1<<P.obs.variables.index(x) for x in labels]
    def old(m):
        return sum(order[i] for i in raw.bits(m))
    D = {m:P.activate(old(m),old(b)) for m,b in H if m.bit_count()==3 and
         m < (1<<len(pre))}
    lines = []
    for i,p in enumerate(pre):
        if not p:
            F = P.plus(*(P.activate(old(m),old(b)) for m,b in H if m&1<<i and
                         m >= 1<<len(pre)))
        else:
            x,y = raw.bits(p)
            R = P.plus(lines[x],P.multiply(lines[y],order[x]))
            F = P.plus(R,P.multiply(R,order[i]),D[p|1<<i])
        assert F[0]=={0,order[i]}
        lines.append(F)
    sink = P.plus(*(P.activate(old(m),old(b)) for m,b in H if b&(1<<(len(pre)-1))))
    final = P.plus(lines[-1],sink)
    assert final[0]=={0}
    print('pyramid',h,n,N,len(rows),len(H),P.replay(3))
    # Switch off the single activated sink corner with both pads zero.
    high = 1<<(len(pre)-1)
    H.remove((7*high,high))
    K,new,ids,_ = emit(n,H,2,165)
    assert K==N and ids==labels and sum(a!=b for a,b in zip(rows,new))==1
    word = P.obs.lift(old((1<<len(pre))-1))
    assert not any(value(K,word,t) for t in new)
    assert sum(value(K,word,t) for t in rows)==1
    counter = Check(N,new,[])
    for op in P.ops:
        counter.op(*op)
    assert counter.lines[-1]!=ONE
    print("positive sibling",h,len(counter.lines[-1]))
    return P


def dimensions():
    """Independent cap-three elimination on all eighteen measured names.
    Work modulo explicit physical Boolean squares, which are available
    at this cap together with every needed multiple.
    """
    from itertools import combinations
    from math import comb
    from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden

    n = 18
    supports = [sum(1<<i for i in T) for j in range(4)
                for T in combinations(range(n), j)]
    atom = {m: 1<<i for i,m in enumerate(supports)}
    low = sum(comb(n,i) for i in range(3))
    table = [[atom[s | (1<<j)] for j in range(n)] for s in supports[:low]]

    def unpack(f):
        p = f & ((1<<(n+1))-1)
        for i in range(n):
            a = (f>>(n+1+i*n)) & ((1<<i)-1)
            for j in raw.bits(a):
                p ^= atom[(1<<i) | (1<<j)]
        return p

    def dimension(rows):
        B,parents = {},[]
        def put(p):
            while p:
                j = p.bit_length()
                if j not in B:
                    B[j] = p
                    if j<=low:
                        parents.append(p)
                    return
                p ^= B[j]

        for f in rows:
            put(unpack(f))
        assert len(B)==len(rows)
        for p in parents:
            products = [0]*n
            for s in raw.bits(p):
                products = [i^j for i,j in zip(products,table[s])]
            for q in products:
                put(q)
        return len(supports)-len(B)

    seen = {}
    for z in range(256):
        m,rows,_ = hidden(3,set(raw.bits(z)),1782+z)
        assert m==n
        k = z.bit_count()
        r = dimension(rows)
        assert r==37*(8-k) + 56*int(k<8)
        seen[k] = r
    print('mixed dimensions', [seen[i] for i in range(9)])


def dense(P):
    """An affine involution on every input. Mix the rows by another
    involution. Extra coefficients of squares must be restored explicitly.
    The compiler can see the map; the checker and the cubic recovery cannot.
    """
    N, rows = P.N, P.rows
    assert N%2==0
    # Input xi -> xi + 1 + sum_j xj uses N-1 variables per form.
    shared = ONE | frozenset((j,) for j in range(1,N+1))

    def subst(m):
        # All products here are of at most two factors.
        return reduce(times,(shared ^ var(j) for j in m), ONE)

    def translate(f):
        return total(subst(t) for t in f)

    def encode(f):
        return tuple(sorted(monomial(N,t[0],t[1]) if len(t)==2 else t[0] if t else 0
                            for t in f))

    def packed(row):
        a = 0
        for m in row:
            if m<=N:
                a ^= 1<<m
            else:
                i,j = divmod(m,N+1)
                a ^= (1<<(N+1+N*(i-1)+(j-1))) ^ (1<<(N+1+N*(j-1)+(i-1)))
        return a

    Y,changes = [],[]
    for row in rows:
        line = translate(decode(N,row))
        corr = [i for i in range(1,N+1) if (i,i) in line]
        for i in corr:
            line ^= {(i,i),(i,)}
        Y.append(line)
        changes.append(corr)
    v = list(range(len(rows)//2*2))
    common = total(Y[i] for i in v)
    mixed = [encode(f^common) for f in Y]
    chart = recover(N,[packed(row) for row in mixed])
    assert chart.n==5
    masks,source = chart.cubics()
    # A dense rank check is only diagnostic. The proof below is the NO.
    assert all(not chart.verify(chart.complete(i)) for i in range(1<<chart.n))
    W = Check(N,mixed,[])
    R = [W.op('row',i) for i in range(len(rows))]
    common_line = W.op('add',*(R[i] for i in v))
    booleans = {j:W.op('square',j) for j in range(1,N+1)}
    ids = []
    for tag,*args in P.ops:
        if tag=='row':
            j, = args
            u = W.op('add',R[j],common_line,*(booleans[t] for t in changes[j]))
        elif tag=='square':
            i, = args
            u = W.op('add',*(line for j,line in booleans.items() if j!=i))
        elif tag=='mul':
            k,A = args
            u = W.op('mul',ids[k],translate(A))
        else:
            assert tag=='add'
            u = W.op('add',*(ids[k] for k in args))
        ids.append(u)
    print('dense',N,len(mixed),min(map(len,mixed)),max(map(len,mixed)),len(masks),
          len(source),W.replay(3))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("run with assertions")
    swaps()
    dimensions()
    dense(build(1))
    build(6)
    print('static',static(pyramid(6),6))
