"""Compile a negative implication trace to formal binary polynomial calculus.

Run without -O. The checker has only physical rows, optional physical pins
and the operations. No free reduction of a square or multiplication of a
previously derived line by an unnamed polynomial is allowed.
"""
from collections import Counter, deque
from itertools import combinations, product
from random import Random

from reading_triangle_components_before_a_physical_pin import (
    observe, emit, size, monomial, value)
from check_parity_parts_on_a_ring_of_triangles import locks, ordering, closure, Recovered
from shortcuts_inside_a_long_hidden_implication_chain import long, pair, ChainReader, Direct
from bisecting_the_residual_implications_of_hidden_parity_gates import (
    raw, up, forced, closure as paths)

ZERO = frozenset()
ONE = frozenset([()])


def var(i):
    return frozenset([(i,)])


def total(terms):
    result = set()
    for t in terms:
        result.symmetric_difference_update(t)
    return frozenset(result)


def times(p, q):
    return total([{tuple(sorted(a+b))} for a in p for b in q])


def decode(N, row):
    return frozenset(() if not a else (a,) if a <= N else divmod(a, N+1)
                     for a in row)


def degree(p):
    return max(map(len, p), default=0)


class Check:
    def __init__(self, N, rows, pins):
        self.N, self.rows, self.pins = N, rows, pins
        self.lines, self.ops = [], []
        self.cost = Counter()

    def op(self, tag, *args):
        def charge(p):
            self.cost['steps'] += 1
            self.cost['terms'] += len(p)
            self.cost['degree'] = max(self.cost['degree'], degree(p))
            return p

        if tag == 'row' or tag == 'pin':
            i, = args
            p = charge(decode(self.N, self.rows[i]) if tag == 'row' else self.pins[i])
        elif tag == 'square':
            i, = args
            assert 0 < i <= self.N
            p = charge(var(i) ^ {(i,i)})
        else:
            p = ZERO
            if tag == 'mul':
                i, A = args
                assert len(A) and degree(A) <= 1
                assert all(0 < j <= self.N for m in A for j in m)
                # Every nonconstant term costs a separate multiplication.
                parts = [charge(times(self.lines[i], {m})) if m else self.lines[i]
                         for m in sorted(A)]
            else:
                assert tag == 'add' and args
                parts = [self.lines[i] for i in args]
            p = parts[0]
            for t in parts[1:]:
                p = charge(p ^ t)
        self.ops.append((tag, *args))
        self.lines.append(p)
        return len(self.ops)-1

    def replay(self, cap):
        fresh = Check(self.N, self.rows, self.pins)
        for op in self.ops:
            fresh.op(*op)
        assert fresh.lines[-1] == ONE and fresh.cost['degree'] <= cap
        assert fresh.cost == self.cost
        return dict(fresh.cost)


def expand(A):
    # l = 2i+b names the indicator of x_i=b.
    parts = {0}
    for l in A:
        p = 1 << (l//2)
        parts = (set() if l&1 else parts) ^ set_parity(m | p for m in parts)
    return parts


def set_parity(items):
    out = set()
    for j in items:
        out ^= {j}
    return out


class Proof(Check):
    def __init__(self, N, rows, fixed=0, val=0):
        self.obs = o = observe(N, rows)
        self.name = {v:u for u,v in o.masks.items()}
        a,b = o.a,o.b
        self.row = {row:i for i,row in enumerate(rows)}
        def ends(m):
            return divmod(m, N+1)
        (r,) = (sum(ends(row[0]))-a for row in rows
                if len(row)==1 and row[0]>N and a in ends(row[0]))
        star = Counter(j for row in rows for j in row
                       if j>N and r in ends(j)).most_common(1)[0][0]
        self.t = sum(ends(star))-r
        self.units = {}
        pins = []
        for i in raw.bits(fixed):
            v = val>>i&1
            pins.append(self.Q(1<<i) ^ (ONE if v else ZERO))
            self.units[i] = (v, len(pins)-1)
        super().__init__(N, rows, pins)
        for j in range(len(pins)):
            self.op('pin', j)
        anchor = self.op('row', self.row[0,monomial(N,a,b)])
        ra = self.op('row', self.row[monomial(N,a,r),])
        R = self.add(self.mul(anchor,var(r)), self.mul(ra,var(b)))
        A = self.add(self.mul(anchor,var(a)), self.mul(self.op('square',a),var(b)), anchor)
        assert self.lines[R] == var(r) and self.lines[A] == var(a)^ONE
        # Span of the activated affine tails, with proofs at every pivot.
        self.span = {}
        for j,row in enumerate(rows):
            if not 0 < row[0] <= N or r not in ends(row[-1]):
                continue
            active = [self.op('row', j)] + ([A] if a in row else [])
            for f in row:
                if f>N:
                    assert r in ends(f)
                    active.append(self.mul(R,var(sum(ends(f))-r)))
            u = self.add(*active)
            while self.lines[u]:
                p = max(self.lines[u])
                if p not in self.span:
                    self.span[p] = u
                    break
                u = self.add(u, self.span[p])
        self.monomials, self.steps, self.corners = {}, {}, {}
        self.maxpaid = 0
        self.retained = []
        self.trace = []
        self.offered = []

    def polar_pivots(self):
        # The common masking name is eliminated last. All other cross terms
        # use one private pivot per equation or one of the lower star terms.
        pivots = {}
        for row in self.rows:
            P = {m for m in row if m>self.N}
            while P:
                t = max(P,key=lambda x: (self.t not in divmod(x,self.N+1),x))
                if t not in pivots:
                    pivots[t] = P
                    break
                P ^= pivots[t]
            else:
                raise AssertionError("polar dependence")
        return len(pivots)

    def add(self,*L):
        return self.op('add', *L)

    def mul(self,k,l):
        return self.op('mul', k,l)

    def Q(self,m):
        if not m:
            return ONE
        j = self.name[m]
        return var(j) ^ (ZERO if j==self.obs.marker else var(self.t))

    def q(self,A):
        return total(self.Q(m) for m in expand(A))

    def lit(self,l):
        return self.q((l,))

    def corner(self,C):
        if C not in self.corners:
            p = self.q(C)
            L = []
            while p:
                u = self.span[max(p)]
                L.append(u)
                p ^= self.lines[u]
            self.corners[C] = self.add(*L)
        return self.corners[C]

    def identity(self,m):
        # Q_m plus the formal product of old bits. Test every possible last factor.
        if m not in self.monomials:
            assert 2 <= m.bit_count() <= 3
            for i in raw.bits(m):
                j = 1<<i
                h = m^j
                p = self.Q(m) ^ times(self.Q(h), self.Q(j))
                corrections = []
                for term in sorted(p):
                    if len(term)==2 and term[0]==term[1]:
                        p ^= {term,term[:1]}
                        corrections.append(term[0])
                code = tuple(sorted(t[0] if len(t)==1 else monomial(self.N,*t)
                                    for t in p))
                if code in self.row:
                    L = [self.op('row',self.row[code])]
                    L.extend(self.op('square',b) for b in corrections)
                    if h.bit_count()==2:
                        L.append(self.mul(self.identity(h),self.Q(j)))
                    self.monomials[m] = self.add(*L)
                    break
        return self.monomials[m]

    def step(self,A,l):
        # Weighted only AFTER deriving the quadratic q(A) l + q(A,l).
        assert len(A)<=2
        key = (tuple(A),l//2)
        if key not in self.steps:
            j = 1<<(l//2)
            L = []
            for m in expand(A):
                if not m:
                    continue
                if m.bit_count()==2:
                    L.append(self.mul(self.identity(m),self.Q(j)))
                if (m|j).bit_count()>=2:
                    L.append(self.identity(m|j))
                if m&j:
                    b = self.add(*(self.op('square',i) for (i,) in self.Q(j)))
                    L.append(self.mul(b,self.Q(m^j)) if m!=j else b)
            if not L:
                L = [0,0]
            u = self.add(*L)
            assert self.lines[u] == times(self.q(A),self.lit(l)) ^ self.q((*A,l))
            self.steps[key] = u
        return self.steps[key]

    def weight(self,k,G):
        for i in range(0,len(G),3):
            k = self.mul(k,self.q(G[i:i+3]))
        return k

    def extend(self,G,U,l):
        # Transfer every true unit. No assertion about any unpaid default.
        i = len(G)-len(G)%3
        A = G[i:]
        S = self.weight(self.step(A,l),G[:i])
        new = {}
        for j,(b,u) in U.items():
            new[j] = (b,self.add(self.mul(u,self.lit(l)),self.mul(S,self.lit(2*j+1-b))))
        assert l//2 not in U
        pin = self.add(self.mul(self.step(A,l),self.lit(l^1)),
                       self.mul(self.step((l,),l^1),self.q(A)))
        new[l//2] = (l&1,self.weight(pin,G[:i]))
        return G+(l,),new

    def residual(self,H,G,U):
        # Recheck the terminal from genuine activated rows only.
        def reduce(C):
            u = self.weight(self.corner(C),G)
            R = list(C)
            for l in C:
                if l//2 in U:
                    b,v = U[l//2]
                    R.remove(l)
                    assert b==l&1
                    u = self.add(u,self.mul(v,self.q(R)),self.weight(self.step(R,l),G))
            return u

        while True:
            edge = {}
            for m,b in H:
                C = tuple(2*i+(b>>i&1) for i in raw.bits(m))
                if any(i//2 in U and U[i//2][0]!=i&1 for i in C):
                    continue
                R = [i for i in C if i//2 not in U]
                if not R:
                    return reduce(C)
                if len(R)==1:
                    l, = R
                    U[l//2] = (1-(l&1),reduce(C))
                    break
                if len(R)==2:
                    i,j = R
                    edge[i,j^1] = edge[j,i^1] = C
            else:
                break
        reach = paths(set(edge))
        def path(u):
            todo, prev = deque([u]), {u:None}
            while u^1 not in prev:
                p = todo.popleft()
                for i,j in edge:
                    if i==p and j not in prev:
                        prev[j] = i
                        todo.append(j)
            q = u^1
            steps = []
            while q!=u:
                steps.append((prev[q],q))
                q = prev[q]
            a = None
            for p,q in reversed(steps):
                t = reduce(edge[p,q])
                if a is None:
                    a = t
                else:
                    a = self.add(self.mul(a,self.lit(q^1)),self.mul(t,self.lit(u)),
                                 self.weight(self.step((u,p^1),q^1),G),
                                 self.weight(self.step((p,q^1),u),G))
            return a
        for u in reach:
            if (reach[u]>>(u^1))&1 and (reach[u^1]>>u)&1:
                return self.add(path(u),path(u^1))
        return None

    def visit(self,job,k,G,U):
        self.maxpaid = max(self.maxpaid,len(G))
        f = sum(1<<j for j in U)
        v = sum(b<<j for j,(b,_) in U.items())
        s = job.node(f,v)
        U = U.copy()
        u = self.residual(job.H,G,U)
        if u is not None:
            return u
        assert s.answer in ('CHAIN','BLOCK') and k>0
        f,v = s.fixed,s.value
        assert f==sum(1<<j for j in U) and v==sum(b<<j for j,(b,_) in U.items())
        start = U.copy()
        path = s.path
        while path:
            mid = len(path)//2
            l = path[mid]
            i = 1<<(l//2)
            assert not f&i
            status = [job.trial(k-1,fixed=f|i,value=v|b*i)[0] for b in (0,1)]
            self.trace.append((G,l//2,*status))
            assert 'YES' not in status
            if 'NO' not in status:
                break
            def child(b):
                return self.visit(job,k-1,*self.extend(G,U,(l&~1)|b))
            if status==['NO','NO']:
                return self.add(child(0),child(1))
            bad = status.index('NO')
            rejected = child(bad)
            cut = len(G)-len(G)%3
            correction = self.weight(self.step(G[cut:],(l&~1)|bad),G[:cut])
            keep = 1-bad
            U[l//2] = (keep,self.add(rejected,correction))
            self.retained.append((G,l//2,keep))
            f,v = f|i,v|keep*i
            path = path[:mid] if keep==(l&1) else path[mid+1:]
        for mask in job.offers(s):
            I = list(raw.bits(mask))
            words = list(product((0,1),repeat=len(I)))
            if all(job.trial(k-1,fixed=s.fixed|mask,
                             value=s.value|sum(b<<j for b,j in zip(w,I)))[0]=='NO'
                   for w in words):
                self.offered.append((G,I))
                children = []
                for w in words:
                    gg,uu = G,start
                    for j,b in zip(I,w):
                        gg,uu = self.extend(gg,uu,2*j+b)
                    children.append(self.visit(job,k-1,gg,uu))
                return self.add(*children)
        raise AssertionError("no negative split")

    def conclude(self,u):
        self.add(u)
        assert self.lines[-1]==ONE
        return self.replay(max(3,2+(self.maxpaid+2)//3))

    def compile(self,job,k):
        log = {}
        f = sum(1<<j for j in self.units)
        v = sum(b<<j for j,(b,_) in self.units.items())
        ans,w = job.trial(k,log,fixed=f,value=v)
        if ans!='NO':
            if ans=='YES':
                x = self.obs.lift(w)
                assert not any(value(self.N,x,row) for row in self.rows)
                assert w&f==v
            return ans
        u = self.visit(job,k,(),self.units)
        cost = self.conclude(u)
        return log['steps'], self.maxpaid, len(self.retained), cost

    def direct(self,H,I):
        children = []
        for w in product((0,1),repeat=len(I)):
            G,U = (),self.units
            for j,b in zip(I,w):
                G,U = self.extend(G,U,2*j+b)
            self.maxpaid = len(G)
            u = self.residual(H,G,U)
            assert u is not None
            children.append(u)
        return self.conclude(self.add(*children))


def simple(H,f,v):
    seed = up(H,f,v)
    if not seed:
        return True
    f,v = seed
    arcs = set()
    for m,b in H:
        if (v^b)&m&f or (m&~f).bit_count()!=2:
            continue
        x,y = [2*i+((b>>i)&1) for i in raw.bits(m&~f)]
        arcs.update(((x,y^1),(y,x^1)))
    return forced(paths(arcs),0) is None


def first(H,n,limit=2):
    for d in range(limit+1):
        for k,I in enumerate(combinations(range(n),d),1):
            f = sum(1<<i for i in I)
            if all(simple(H,f,sum(v<<i for v,i in zip(word,I)))
                   for word in product((0,1),repeat=d)):
                return I,k
    return None


def ring(m,good):
    base,_,_,F = locks(m,good,r=3)
    n = base.n
    N,rows,labels,_ = emit(n,F,2,165)
    p = Proof(N,rows)
    G = ordering(closure(n,p.obs.H)[0])
    J = Recovered(n,G,4,1)
    out = p.compile(J,6+J.deficit)
    print('lock',m,good,N,len(rows),len(p.obs.H),len(G),out)
    if good:
        assert out=='YES' and first(G,n) is None
        return
    assert p.polar_pivots()==len(rows)
    print('trace',[(j,a,b) for g,j,a,b in p.trace if not g])
    I,index = first(G,n)
    assert len(I)==2
    print('public',I,index,Proof(N,rows).direct(G,I))
    controls = tuple(p.obs.variables.index(labels[j]) for j in (10+4*m,11+4*m,4))
    # The constructor's a,b,c are at offsets 10+4m,11+4m,4.
    print('private',controls,Proof(N,rows).direct(G,controls))


def twin(m=20,q=5):
    left,X,h,_ = long(m,3,True)
    right,Y,hh,_ = long(q,3,False)
    def add(base,seq,zero):
        return base.H+pair(seq[3],0,zero,seq[0],0)+pair(seq[3],1,zero,seq[-1],1)
    H = add(left,X,h)+[(s<<left.n,b<<left.n) for s,b in add(right,Y,hh)]
    mark = h | (hh<<left.n)
    # Construct a print with unchanged observed order and two idle inputs.
    n = left.n+right.n+2
    order = list(range(1,size(n)+1))
    Random(165).shuffle(order)
    old = order[3:3+n]
    positions = [old.index(i) for i in sorted(old) if i not in old[:2]]
    def perm(m,P):
        return sum(1<<P[i] for i in raw.bits(m))
    F = [(perm(m,positions),perm(b,positions)) for m,b in H]
    N,rows,_,_ = emit(n,F,2,165)
    o = observe(N,rows)
    mark = perm(mark,[o.variables.index(old[j]) for j in positions])
    print('twins',n,N,len(rows),'marks',mark)
    for reader in (ChainReader,Direct):
        p = Proof(N,rows,mark)
        J = reader(n,sorted(p.obs.H))
        result = p.compile(J,2)
        trace = [(j,a,b) for g,j,a,b in p.trace if not g]
        print(reader.__name__,p.pins,result,trace)
        if reader is ChainReader:
            assert [(a,b) for j,a,b in trace]==[('NO','OPEN')]*2+[('NO','NO')]
            assert [(j,b) for g,j,b in p.retained if not g]==[(j,1) for j,a,b in trace[:2]]
            assert J.trial(1,fixed=mark)[0]=='OPEN'
            # Flip the second supplied affine equation. An actual witness
            # now refutes the use of the earlier trace without that pin.
            mask = mark ^ (mark&-mark)
            ans,w = J.trial(2,fixed=mark,value=mask)
            assert ans=='YES' and w&mark==mask
            physical = o.lift(w)
            assert not any(value(N,physical,row) for row in rows)
            print('changed mark true',w)
            changed = Check(N,rows,[p.pins[0],p.pins[1]^ONE])
            for op in p.ops:
                changed.op(*op)
            assert changed.lines[-1]!=ONE
            print('changed trace residual',len(changed.lines[-1]))
        del p


def supplemented(good):
    from check_one_internal_affine_loss_on_a_parity_chain import source, Supplemented
    old,_,F,*_ = source(5,2,good)
    n = old.n+2
    N,rows,_,_ = emit(n,[(4*m,4*b) for m,b in F],2,165)
    p = Proof(N,rows)
    G = sorted(closure(n,p.obs.H)[0])
    J = Supplemented(n,G)
    out = p.compile(J,2)
    print('supplemented',good,N,len(rows),len(F),len(G),p.offered,out)
    if good:
        assert out=='YES'
    else:
        assert any(len(I)==2 for _,I in p.offered)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    for good in (False,True):
        supplemented(good)
    for m in (0,3):
        for good in (False,True):
            ring(m,good)
    twin()
