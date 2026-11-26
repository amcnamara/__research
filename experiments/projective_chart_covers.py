"""Finite semilinear descent, subspace arrangements, and native AND/XOR pole modules."""
from itertools import combinations, product
from math import gcd
from random import Random

from semilinear_shift_grouping import (Field, Formula, bits, compose, independent, inverse,
                                       kernel, linear, parse, polynomial_field, solver)


def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return p


def polyadd(p, q):
    n = max(len(p),len(q))
    return trim([(p[i] if i<len(p) else 0) ^ (q[i] if i<len(q) else 0) for i in range(n)])


def remainder(K, f, g):
    a = trim(f)
    u = K.power(g[-1],K.q-2)
    while len(a)>=len(g):
        x = K.mul(a[-1],u)
        a = polyadd(a, [0]*(len(a)-len(g)) + [K.mul(x,t) for t in g])
    return a


def polygcd(K, f, g):
    while g:
        f,g = g,remainder(K,f,g)
    u = K.power(f[-1],K.q-2)
    return [K.mul(u,t) for t in f]


def squaremod(K, f, m):
    out = [0]*(2*len(f))
    for j,x in enumerate(f):
        out[2*j] = K.mul(x,x)
    return remainder(K,out,m)


def root(K, f):
    x = [0,1]
    power = x
    for _ in range(K.d):
        power = squaremod(K,power,f)
    r = polygcd(K,f,polyadd(power,x))
    assert len(r)>1
    for j in range(K.d):
        if len(r)==2:
            break
        t = remainder(K,[0,1<<j],r)
        trace = []
        for _ in range(K.d):
            trace = polyadd(trace,t)
            t = squaremod(K,t,r)
        div = polygcd(K,r,trace)
        if 1<len(div)<len(r):
            r = div
    assert len(r)==2
    return r[0]


def norm_preimage(K, t, c):
    q = 1<<t
    if c==1:
        return 1
    M = (K.q-1)//(q-1)
    m = M
    while (g := gcd(m,q-1))>1:
        m //= g
    h = M//m
    assert (K.d//t) % h == 0
    b = K.power(c,pow(m,-1,q-1))
    a = root(K,[b]+[0]*(h-1)+[1])
    assert K.power(a,M)==c
    return a


def plus(x,y):
    return tuple(a^b for a,b in zip(x,y))


def scale(K, a, v):
    return tuple(K.mul(a,b) for b in v)


def dot(K,v,w):
    a = 0
    for x,y in zip(v,w):
        a ^= K.mul(x,y)
    return a


def eye(n):
    return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))


def mv(K,M,v):
    return tuple(dot(K,row,v) for row in M)


def mm(K,M,N):
    return tuple(tuple(dot(K,row,col) for col in zip(*N)) for row in M)


def reduced(K, rows):
    piv = {}
    for v in rows:
        v = tuple(v)
        for j in sorted(piv):
            if v[j]:
                v = plus(v,scale(K,v[j],piv[j]))
        if any(v):
            j = next(i for i,x in enumerate(v) if x)
            v = scale(K,K.power(v[j],K.q-2),v)
            for k,u in list(piv.items()):
                if u[j]:
                    piv[k] = plus(u,scale(K,u[j],v))
            piv[j] = v
    return tuple(piv[j] for j in sorted(piv))


def mi(K,M):
    n = len(M)
    arr = reduced(K,[row+one for row,one in zip(M,eye(n))])
    assert tuple(v[:n] for v in arr)==eye(n)
    return tuple(v[n:] for v in arr)


def project(K,v):
    a = next((a for a in v if a),None)
    return None if a is None else scale(K,K.power(a,K.q-2),v)


def pn(K,M):
    a = next(x for row in M for x in row if x)
    return tuple(scale(K,K.power(a,K.q-2),row) for row in M)


def state(K,g,v):
    M,s = g
    return mv(K,M,tuple(K.twist(x,s) for x in v))


def mul(K,g,h):
    M,s = g
    N,t = h
    return pn(K,mm(K,M,tuple(tuple(K.twist(x,s) for x in row) for row in N))), (s+t)%K.d


def inv(K,g):
    M,s = g
    return pn(K,tuple(tuple(K.twist(x,-s) for x in row) for row in mi(K,M))), -s%K.d


def vector_comb(K, rows, coeff):
    return tuple(dot(K,coeff,col) for col in zip(*rows))


def packed(K,v):
    return sum(x<<(K.d*j) for j,x in enumerate(v))


def equations_kernel(K, cols):
    """A K-linear kernel basis, with binary elimination providing actual preimages."""
    if not cols:
        return ()
    expanded = [packed(K,scale(K,1<<j,c)) for c in cols for j in range(K.d)]
    return reduced(K,[tuple((z>>(j*K.d))&(K.q-1) for j in range(len(cols)))
                      for z in solver(expanded)[1]])


def eigenspace(K, W, M, e):
    cols = [plus(mv(K,M,v),scale(K,e,v)) for v in W]
    return reduced(K,[vector_comb(K,W,z) for z in equations_kernel(K,cols)])


def arrangement(bin_rows, e, q):
    # Each key is the row space of excluded linear equations, in fixed binary coordinates.
    def canonical(rows):
        basis = sorted(independent(rows),key=int.bit_length)
        for i,u in enumerate(basis):
            pivot = 1<<(u.bit_length()-1)
            for j in range(i+1,len(basis)):
                if basis[j]&pivot:
                    basis[j] ^= u
        return tuple(basis)
    table = {():1}
    for rows in bin_rows:
        prev = table
        table = dict(prev)
        for u,w in prev.items():
            z = canonical(u+tuple(rows))
            table[z] = table.get(z,0)-w
        table = {u:w for u,w in table.items() if w}
    return sum(w*((1<<(e-len(u)))-1)//(q-1) for u,w in table.items())


def solve(K, D, generators, hypers):
    identity = (eye(D),0)
    gens = generators+[inv(K,g) for g in generators]
    reps, queue, ordinary = {0:identity}, [0], set()
    for s in queue:
        for g in gens:
            z = mul(K,g,reps[s])
            t = z[1]
            if t not in reps:
                reps[t] = z
                queue.append(t)
            else:
                h = mul(K,inv(K,reps[t]),z)
                if h != identity:
                    ordinary.add(h[0])
    Wlist = [eye(D)]
    for M in ordinary:
        nextw = []
        for W in Wlist:
            # Independent exhaustive spectra on tiny K, so this checker does not depend on characteristic polynomial code.
            nextw.extend(U for a in range(K.q) if (U:=eigenspace(K,W,M,a)))
        Wlist = nextw
        assert sum(map(len,Wlist))<=D
    t = gcd(K.d,*(g[1] for g in gens))
    q = 1<<t
    T = reps[t % K.d]
    answer = 0
    repstats = []
    for W in Wlist:
        if any(reduced(K,[state(K,g,v) for v in W])!=W for g in gens):
            continue
        v = W[0]
        tn = v
        for _ in range(K.d//t):
            tn = state(K,T,tn)
        k = next(i for i,x in enumerate(v) if x)
        beta = K.mul(tn[k],K.power(v[k],K.q-2))
        a = norm_preimage(K,t,K.power(beta,K.q-2))
        expanded = [scale(K,1<<j,w) for w in W for j in range(K.d)]
        columns = [packed(K,plus(v,scale(K,a,state(K,T,v)))) for v in expanded]
        fixed = [tuple(linear([v[i] for v in expanded],c) for i in range(D))
                 for c in solver(columns)[1]]
        assert len(fixed) == t*len(W)
        equations = []
        for ell in hypers:
            vals = [dot(K,ell,v) for v in fixed]
            rows = [sum(((x>>j)&1)<<i for i,x in enumerate(vals)) for j in range(K.d)]
            equations.append(independent(rows))
        answer += arrangement(equations,len(fixed),q)
        repstats.append((len(W),t))
    return answer,repstats


def all_points(K,D):
    return [v for v in product(range(K.q),repeat=D) if next((x for x in v if x),0)==1]


def random_invertible(K,D,rng):
    while True:
        M = tuple(tuple(rng.randrange(K.q) for j in range(D)) for i in range(D))
        if len(reduced(K,M))==D:
            return M


def checked_groups():
    rng = Random(14089)
    calls=points=states=0
    for d,D,reps in ((2,3,8),(3,3,6),(2,4,6),(6,2,4)):
        K = polynomial_field(d)
        universe = all_points(K,D)
        for r in range(reps):
            H = random_invertible(K,D,rng)
            s = rng.randrange(d)
            A = (H,0)
            g = mul(K,A,mul(K,(eye(D),s),inv(K,A)))
            gs = [g]
            if r%3 == 1:
                diagonal = tuple(tuple((1+(i%2) if i==j else 0) for j in range(D)) for i in range(D))
                gs.append(mul(K,A,mul(K,(diagonal,0),inv(K,A))))
            if r%3 == 2:
                gs.append((random_invertible(K,D,rng),rng.randrange(d)))
            normals = [tuple(rng.randrange(K.q) for j in range(D)) for _ in range(r%4)]
            true = sum(all(project(K,state(K,k,v))==v for k in gs)
                       and all(dot(K,l,v)!=0 for l in normals) for v in universe)
            got,stats = solve(K,D,gs,normals)
            assert got==true
            calls+=1
            points+=len(universe)
            states+=len(stats)
    return calls,points,states


def unit_bits(n):
    return tuple(1<<i for i in range(n))


def packed_matrix(cols, h):
    return sum(c<<(h*j) for j,c in enumerate(cols))


def unpack_matrix(M,h):
    return tuple((M>>(h*j))&((1<<h)-1) for j in range(h))


class ScalarAction:
    def __init__(self, S, h):
        ident = packed_matrix(unit_bits(h),h)
        self.basis = []
        for a in [ident]+list(S):
            if solver(self.basis)[0](a) is None:
                self.basis.append(a)
        span = solver(S)[0]
        assert span(ident) is not None
        self.coords = solver(self.basis)[0]
        self.cols = [unpack_matrix(m,h) for m in self.basis]
        table = tuple(tuple(self.coords(packed_matrix(compose(A,B),h)) for B in self.cols) for A in self.cols)
        self.K = Field(table)
        self.K.verify()
        self.h = h

    def operate(self,a,v):
        return linear([linear(M,v) for M in self.cols],a)

    def module(self, using):
        cols = []
        for v in unit_bits(self.h):
            if solver(cols)[0](v) is None:
                cols.extend(self.operate(a,v) for a in using)
        assert len(cols)==self.h and not solver(cols)[1]
        return tuple(cols)


def native_recover(sites,h,tensors):
    actions, records = {},{}
    for (i,j),(T,P,Q,C) in tensors.items():
        leftnull = solver([packed_matrix(v,h) for v in T])[1]
        if not leftnull:
            T = list(zip(*T))
            P,Q = Q,P
            i,j = j,i
        assert solver([packed_matrix(v,h) for v in T])[1]
        assert not solver([packed_matrix(v,h) for v in zip(*T)])[1]
        anchor = next(k for k,A in enumerate(T) if not solver(A)[1])
        out = inverse(T[anchor])
        S = [packed_matrix(compose(out,A),h) for A in T]
        if j not in actions:
            actions[j] = ScalarAction(S,h)
        tgt = actions[j]
        assert len(independent(S))==tgt.K.d and all(tgt.coords(v) is not None for v in S)
        records[i,j] = (anchor,tuple(tgt.coords(v) for v in S), compose(out,P),compose(out,Q),linear(out,C))
    assert len(actions)==sites
    transport={}
    for (i,j),(a,S,P,Q,C) in records.items():
        left,right = actions[i],actions[j]
        phi = tuple(linear(S,left.operate(z,1<<a)) for z in unit_bits(left.K.d))
        assert phi[0]==1
        for z in unit_bits(left.K.d):
            for w in unit_bits(left.K.d):
                assert linear(phi,left.K.mul(z,w)) == right.K.mul(linear(phi,z),linear(phi,w))
            for x in unit_bits(h):
                assert linear(S,left.operate(z,x))==right.K.mul(linear(phi,z),linear(S,x))
        transport[i,j] = phi
        transport[j,i] = inverse(phi)
    K = actions[0].K
    d = K.d
    using = {0:unit_bits(d)}
    queue = [0]
    for i in queue:
        for (a,j),f in transport.items():
            if a==i and j not in using:
                using[j] = compose(f,using[i])
                queue.append(j)
    native={i:actions[i].module(v) for i,v in using.items()}
    arrows = {}
    for (i,j),(a,S,P,Q,C) in records.items():
        D = h//d+1
        phi = compose(inverse(using[j]),compose(transport[i,j],using[i]))
        t = next(s for s in range(d) if tuple(K.twist(v,s) for v in unit_bits(d))==phi)
        ell = compose(inverse(using[j]),compose(S,native[i]))
        num = compose(inverse(native[j]),compose(P,native[i]))
        hyp = tuple(ell[k*d] for k in range(D-1))
        for k in range(D-1):
            for v in range(d):
                assert ell[k*d+v] == K.mul(hyp[k],K.twist(1<<v,t))
                val = tuple((num[k*d]>>(z*d))&((1<<d)-1) for z in range(D-1))
                assert num[k*d+v]==packed(K,scale(K,K.twist(1<<v,t),val))
        den = actions[j].coords(packed_matrix(Q,h))
        assert den is not None
        den = linear(inverse(using[j]),den)
        b = linear(inverse(native[j]),C)
        rows = [tuple((num[k*d]>>(r*d))&(K.q-1) for k in range(D-1))+((b>>(r*d))&(K.q-1),)
                for r in range(D-1)]
        mat = tuple(rows+[hyp+(den,)])
        assert len(reduced(K,mat))==D
        arrows[i,j] = pn(K,mat),t
    return K,arrows


def network(K,D,arrows):
    arcs = dict(arrows)
    arcs.update({(j,i):inv(K,g) for (i,j),g in arrows.items()})
    frames={0:(eye(D),0)}
    queue=[0]
    for a in queue:
        for (i,j),g in arcs.items():
            if i==a and j not in frames:
                frames[j] = mul(K,g,frames[i])
                queue.append(j)
    loops = [mul(K,inv(K,frames[j]),mul(K,g,frames[i])) for (i,j),g in arrows.items()]
    normals = [tuple(K.twist(z,-s) for z in M[-1]) for M,s in frames.values()]
    return solve(K,D,loops,normals)[0]


def span_chart(K,ell):
    rows = [ell]
    for e in eye(len(ell)):
        if len(reduced(K,rows+[e]))>len(rows):
            rows.append(e)
    return tuple(rows[1:]+rows[:1])


def triangles(K,D,forms):
    edges={}
    safe = [(1,)+(0,)*(D-2)+(v,) for v in (2,3)]
    for j,L in enumerate(forms+[safe[0]]):
        f = span_chart(K,L),0
        other = next(H for H in safe if project(K,H)!=project(K,L))
        g = span_chart(K,other),0
        edges[0,2*j+1]=f
        edges[2*j+1,2*j+2]=mul(K,g,inv(K,f))
        edges[2*j+2,0]=mul(K,(eye(D),int(j==len(forms))),inv(K,g))
    return edges


def subcubic_charts(K,D,forms):
    identity=eye(D),0
    safe=[identity[0][-1]]+[(1,)+(0,)*(D-2)+(v,) for v in (2,3)]
    A,B=(span_chart(K,safe[1]),0),(span_chart(K,safe[2]),0)
    edges={(0,1):A, (1,2):mul(K,B,inv(K,A)), (2,0):mul(K,(eye(D),1),inv(K,B))}
    prior,site=identity,0
    for j,ell in enumerate(forms):
        n,m=3+2*j,4+2*j
        den=next(z for z in safe if project(K,z) not in (project(K,ell),project(K,prior[0][-1])))
        frame=span_chart(K,den),0
        edges[site,n]=mul(K,frame,inv(K,prior))
        edges[n,m]=mul(K,(span_chart(K,ell),0),inv(K,frame))
        prior,site=frame,n
    assert max(sum(i in e for e in edges) for i in {v for e in edges for v in e})<=3
    return edges


def native_encode(K,D,edges,rng):
    cnf=Formula()
    h=(D-1)*K.d
    sites={i:[cnf.var() for _ in range(h)] for i in sorted({p for e in edges for p in e})}
    def randcols():
        while True:
            v=tuple(rng.randrange(1<<h) for _ in range(h))
            if not solver(v)[1]:
                return v
    basis={i:randcols() for i in sites}
    def unpack(z):
        return tuple((z>>(j*K.d))&(K.q-1) for j in range(D-1))
    for (i,j),(M,s) in edges.items():
        output=randcols()
        loc=[[] for _ in range(h)]
        def put(bit,vector):
            for k in bits(linear(output,packed(K,vector))):
                loc[k].append(bit)
        for v,z in zip(sites[i],basis[i]):
            x=tuple(K.twist(u,s) for u in unpack(z))
            put(v,tuple(dot(K,row[:-1],x) for row in M[:-1]))
            a=dot(K,M[-1][:-1],x)
            for w,b in zip(sites[j],basis[j]):
                put(cnf.conjunction(v,w),scale(K,a,unpack(b)))
        for w,b in zip(sites[j],basis[j]):
            put(w,scale(K,M[-1][-1],unpack(b)))
        offset=linear(output,packed(K,tuple(r[-1] for r in M[:-1])))
        for k,vs in enumerate(loc):
            cnf.parity(vs,(offset>>k)&1)
    return cnf


def hard_charts(layout=triangles):
    K=polynomial_field(2)
    rng=Random(7076)
    # Coordinates (x,y,v,1): v=xy excludes x=0,v=1 and x=1,y+v=1.
    forms=[(1,0,2,2),(1,2,2,3)]
    data=[]
    for pins,expected in (([],4),([(0,0,1,0)],1),([(0,0,1,0),(1,0,0,1)],0)):
        arrows=layout(K,4,forms+pins)
        assert network(K,4,arrows)==expected
        cnf=native_encode(K,4,arrows,rng)
        parsed,_=parse(cnf)
        sites,h,tensors,free=parsed
        R,rec=native_recover(sites,h,tensors)
        assert free==0 and network(R,4,rec)==expected
        data.append((expected,cnf.count,len(cnf.clauses)))
    return data


def norm_checks():
    nontrivial=0
    counted=0
    for d in range(1,7):
        K=polynomial_field(d)
        for t in range(1,d+1):
            if d%t:
                continue
            for c in range(1,K.q):
                if K.twist(c,t)==c:
                    z=norm_preimage(K,t,c)
                    assert K.power(z,(K.q-1)//((1<<t)-1))==c
                    nontrivial+=int(gcd(d//t,(1<<t)-1)>1 and c!=1)
                    counted+=1
    return counted,nontrivial


def covers():
    checked = pencils = 0
    for d in (1,2):
        K = polynomial_field(d)
        pts = all_points(K,3)
        masks = [sum(1<<i for i,v in enumerate(pts) if not dot(K,v,l)) for l in pts]
        full = (1<<len(pts))-1
        for count in range(1,K.q+2):
            for selected in combinations(masks,count):
                union, common = 0, full
                for H in selected:
                    union |= H
                    common &= H
                survivors = len(pts)-union.bit_count()
                lower = K.q*(K.q+1-count)
                assert survivors >= lower
                assert (survivors==lower) == bool(common)  # equality requires a common projective point
                if count==K.q+1 and not survivors:
                    pencils += 1
                checked += 1
    return checked,pencils


if __name__=='__main__':
    print('semilinear group, projective points and retained common character spaces',checked_groups())
    print('finite norm preimages and nontrivial exponent-gcd cases', norm_checks())
    print('raw hidden-basis F4 chart CNFs (solutions, variables, clauses)',hard_charts())
    print('extremal hyperplane families and complete pencils',covers())
    print('raw subcubic single-cycle CNFs (solutions, variables, clauses)',hard_charts(subcubic_charts))
