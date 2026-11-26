"""Count SAT words from AND/XOR clauses using hidden fields and projective cycle maps."""
from collections import defaultdict, deque
from itertools import combinations, product
from math import gcd
from random import Random


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b


def linear(cols, x):
    out = 0
    for i in bits(x):
        out ^= cols[i]
    return out


def solver(cols):
    piv = {}
    null = []
    for i, col in enumerate(cols):
        x, lift = col, 1 << i
        while x:
            j = x.bit_length()-1
            if j not in piv:
                piv[j] = x, lift
                break
            y, c = piv[j]
            x, lift = x ^ y, lift ^ c
        if not x:
            null.append(lift)

    def preimage(y):
        ans = 0
        while y:
            j = y.bit_length()-1
            if j not in piv:
                return None
            x, c = piv[j]
            y, ans = y ^ x, ans ^ c
        return ans

    return preimage, null


def kernel(rows, n):
    return solver([sum(((row >> j) & 1) << i for i, row in enumerate(rows))
                   for j in range(n)])[1]


def inverse(cols):
    pre, null = solver(cols)
    assert not null
    return tuple(pre(1 << i) for i in range(len(cols)))


def compose(a, b):
    return tuple(linear(a, x) for x in b)


def independent(rows):
    piv = {}
    for row in rows:
        while row:
            j = row.bit_length()-1
            if j not in piv:
                piv[j] = row
                break
            row ^= piv[j]
    return list(piv.values())


def xor_clauses(vs, rhs):
    return {tuple(sorted(-x if bit else x for x,bit in zip(vs,word)))
            for word in product((0,1), repeat=len(vs)) if sum(word) % 2 != rhs}


class Formula:
    def __init__(self):
        self.count = 0
        self.clauses = set()

    def var(self):
        self.count += 1
        return self.count

    def conjunction(self, a, b):
        p = self.var()
        self.clauses.update(tuple(sorted(c)) for c in ((a,-p), (b,-p), (-a,-b,p)))
        return p

    def parity(self, vs, rhs):
        vs = list(vs)
        while len(vs) > 3:
            h = self.var()
            self.clauses.update(xor_clauses([vs.pop(), vs.pop(), h], 0))
            vs.append(h)
        self.clauses.update(xor_clauses(vs, rhs))


def parse(cnf, singleton=False, projected=False):
    remaining = set(cnf.clauses)
    gates = {}
    uses = defaultdict(set)
    for c in sorted(cnf.clauses):
        pos, neg = [x for x in c if x>0], [-x for x in c if x<0]
        if len(pos) != 1 or len(neg) != 2:
            continue
        p = pos[0]
        a, b = sorted(neg)
        group = {c, tuple(sorted((a,-p))), tuple(sorted((b,-p)))}
        if group <= cnf.clauses:
            assert group <= remaining and p not in gates
            remaining -= group
            gates[p] = (a,b)
            uses[a].add(b)
            uses[b].add(a)
    scopes = defaultdict(set)
    for c in remaining:
        scopes[tuple(sorted(abs(x) for x in c))].add(c)
    parity = []
    for vs, group in scopes.items():
        opts = [rhs for rhs in (0,1) if group <= xor_clauses(vs,rhs) <= cnf.clauses]
        assert len(opts) == 1
        parity.append(sum(1<<v for v in vs) | opts[0])
    if not gates:
        return None, parity
    twins = defaultdict(list)
    for a, neighbors in uses.items():
        twins[tuple(sorted(neighbors))].append(a)
    sites = sorted(tuple(sorted(g)) for g in twins.values())
    if singleton:
        sites = sorted((v,) for v in uses)
    d = len(sites[0])
    assert all(len(g) == d for g in sites) and not (uses.keys() & gates.keys())
    loc = {v:(i,j) for i,site in enumerate(sites) for j,v in enumerate(site)}
    endpoints = {}
    for p,(a,b) in gates.items():
        (i,k),(j,l) = sorted([loc[a],loc[b]])
        assert i != j
        endpoints[p] = i,j,k,l
    boundary = set(gates) | set(uses)
    auxmask = sum(1<<i for i in range(1,cnf.count+1) if i not in boundary)
    # Eliminate only auxiliary columns. On the recognized templates they are edge private.
    piv, rows = {}, []
    for row in parity:
        while row & auxmask:
            j = (row & auxmask).bit_length()-1
            if j not in piv:
                piv[j] = row
                break
            row ^= piv[j]
        if not row & auxmask and row:
            rows.append(row)
    free = auxmask.bit_count()-len(piv)
    by_edge = defaultdict(list)
    for row in rows:
        pairs = {endpoints[v][:2] for v in bits(row) if v in gates}
        assert len(pairs) == 1
        e = pairs.pop()
        assert all(v == 0 or v in gates or loc[v][0] in e for v in bits(row))
        by_edge[e].append(row)
    tensors = {}
    for e, eqs in by_edge.items():
        eqs = independent(eqs)
        if projected:
            assert 1 <= len(eqs) <= d
        else:
            assert len(eqs) == d
        def column(v):
            return sum(((eq >> v)&1) << i for i,eq in enumerate(eqs))
        products = {(k,l):column(p) for p,(i,j,k,l) in endpoints.items() if (i,j)==e}
        assert len(products) == d*d
        tensors[e] = ([[products[i,j] for j in range(d)] for i in range(d)],
                      [column(v) for v in sites[e[0]]], [column(v) for v in sites[e[1]]], column(0))
    return (len(sites), d, tensors, free), None


class Field:
    def __init__(self, laws):
        self.laws = tuple(laws)
        self.d = len(laws)
        self.q = 1 << self.d

    def mul(self, a, b):
        return linear([linear(col,b) for col in self.laws],a)

    def power(self, a, n):
        b = 1
        while n:
            if n & 1:
                b = self.mul(b,a)
            a = self.mul(a,a)
            n >>= 1
        return b

    def twist(self, a, s):
        for _ in range(s % self.d):
            a = self.mul(a,a)
        return a

    def verify(self):
        unit = tuple(1<<i for i in range(self.d))
        assert self.laws[0] == unit
        for i,j in product(range(self.d), repeat=2):
            a,b = 1<<i,1<<j
            ab = self.mul(a,b)
            assert ab == self.mul(b,a)
            assert all(self.mul(ab,c) == self.mul(a,self.mul(b,c)) for c in unit)
        squares = tuple(self.mul(c,c) for c in unit)
        assert not solver(squares)[1]
        assert len(solver([x^y for x,y in zip(unit,squares)])[1]) == 1


def local_chart(T):
    d = len(T)
    rows = []
    for i,j,k in product(range(d), repeat=3):
        row = sum(((T[a][j]>>k)&1) << (d*i+a) for a in range(d))
        row |= sum(((T[i][b]>>k)&1) << (d*d+d*j+b) for b in range(d))
        rows.append(row)
    pairs = kernel(rows, 2*d*d)
    assert len(pairs) == d
    side_vectors, laws = [], []
    for shift in (0, d*d):
        matrices = [tuple((v >> (shift+d*j)) & ((1<<d)-1) for j in range(d)) for v in pairs]
        values = [M[0] for M in matrices]
        rec = inverse(values)
        laws.append(tuple(tuple(linear([M[j] for M in matrices], z) for j in range(d))
                          for z in rec))
        side_vectors.append(values)
    fields = [Field(law) for law in laws]
    for field in fields:
        field.verify()
    transfer = compose(side_vectors[1],inverse(side_vectors[0]))
    for i,j in product(range(d), repeat=2):
        assert linear(transfer,fields[0].mul(1<<i,1<<j)) == fields[1].mul(transfer[i],transfer[j])
    return laws, transfer


def recover(count, d, tensors):
    fields, transport = {}, {}
    for (i,j),(T,_,_,_) in sorted(tensors.items()):
        laws, fwd = local_chart(T)
        for v,law in zip((i,j),laws):
            assert v not in fields or fields[v] == law
            fields[v] = law
        transport[i,j], transport[j,i] = fwd, inverse(fwd)
    K = Field(fields[0])
    using = {0:tuple(1<<i for i in range(d))}
    queue = deque([0])
    while queue:
        i = queue.popleft()
        for (a,j),fwd in sorted(transport.items()):
            if a == i and j not in using:
                using[j] = compose(fwd, using[i])
                queue.append(j)
    assert len(using) == count
    arcs = {}
    for (i,j),(T,P,Q,C) in sorted(tensors.items()):
        sigma = compose(inverse(using[j]), compose(transport[i,j], using[i]))
        s = next(k for k in range(d) if sigma == tuple(K.twist(1<<h,k) for h in range(d)))
        out = inverse(compose(T[0],using[j]))
        left = compose(out, compose(P, using[i]))
        right = compose(out, compose(Q, using[j]))
        a,b,c = left[0],right[0],linear(out,C)
        assert left == tuple(K.mul(a,z) for z in sigma)
        assert right == tuple(K.mul(b,1<<h) for h in range(d))
        arcs[i,j] = ((a,c,1,b),s)
    return K, arcs


class Projective:
    def __init__(self, field):
        self.k = field
        self.one = ((1,0,0,1),0)

    def normalized(self, M, s):
        pivot = next(x for x in M if x)
        inv = self.k.power(pivot, self.k.q-2)
        return tuple(self.k.mul(x, inv) for x in M), s % self.k.d

    def combine(self, g, h):
        (a,b,c,d),i = g
        (e,f,j,l),s = h
        e,f,j,l = (self.k.twist(x,i) for x in (e,f,j,l))
        mul = self.k.mul
        return self.normalized((mul(a,e)^mul(b,j), mul(a,f)^mul(b,l),
                                mul(c,e)^mul(d,j), mul(c,f)^mul(d,l)), i+s)

    def inverse(self, g):
        (a,b,c,d),s = g
        return self.normalized(tuple(self.k.twist(x,-s) for x in (d,b,c,a)), -s)

    def evaluate(self, g, x):
        (a,b,c,d),s = g
        if x == self.k.q:
            top, bottom = a,c
        else:
            y = self.k.twist(x,s)
            top, bottom = self.k.mul(a,y)^b, self.k.mul(c,y)^d
        return self.k.mul(top,self.k.power(bottom,self.k.q-2)) if bottom else self.k.q

    def ordinary_fixed(self, M):
        a,b,c,d = M
        cols = [self.k.mul(c, self.k.mul(x,x)) ^ self.k.mul(d^a,x)
                for x in (1<<i for i in range(self.k.d))]
        pre, null = solver(cols)
        z = pre(b)
        assert len(null) <= 1 or z is None
        ans = [] if z is None else [z ^ linear(null,i) for i in range(1<<len(null))]
        return ans + ([self.k.q] if c == 0 else [])


def projective_count(K, edges, site_count):
    P = Projective(K)
    arcs = {e:P.normalized(*g) for e,g in edges.items()}
    arcs.update({(j,i):P.inverse(g) for (i,j),g in list(arcs.items())})
    frames = {0:P.one}
    q = deque([0])
    while q:
        a = q.popleft()
        for (i,j),g in sorted(arcs.items()):
            if i == a and j not in frames:
                frames[j] = P.combine(g,frames[i])
                q.append(j)
    assert len(frames) == site_count
    loops = set()
    for (i,j),g in edges.items():
        f = P.combine(P.inverse(frames[j]),P.combine(g,frames[i]))
        if f != P.one:
            loops.update([f,P.inverse(f)])
    reps = {0:P.one}
    q = deque([0])
    ordinary = None
    while q and ordinary is None:
        s = q.popleft()
        for g in loops:
            v = P.combine(g,reps[s])
            t = v[1]
            if t not in reps:
                reps[t] = v
                q.append(t)
            else:
                ker = P.combine(P.inverse(reps[t]),v)
                if ker != P.one:
                    ordinary = ker[0]
                    break
    forbidden = {P.evaluate(P.inverse(g),K.q) for g in frames.values()}
    def fixed(x):
        return all(P.evaluate(g,x) == x for g in loops)
    if ordinary is not None:
        answer = sum(fixed(x) and x not in forbidden for x in P.ordinary_fixed(ordinary))
    else:
        sub = gcd(K.d, *(g[1] for g in loops))
        answer = (1<<sub)+1-sum(fixed(x) for x in forbidden)
    return answer, P, frames, loops


def two_sat(clauses, flags):
    graph = {lit:[] for f in range(1,flags+1) for lit in (f,-f)}
    for clause in clauses:
        if not clause:
            return False
        a,b = clause[0],clause[-1]
        graph[-a].append(b)
        graph[-b].append(a)
    # Reachability is sufficient for this small checker; SCC computes it in linear time.
    def reachable(a):
        seen = {a}
        queue = [a]
        for u in queue:
            for v in graph[u]:
                if v not in seen:
                    queue.append(v)
                    seen.add(v)
        return seen
    return all(-f not in reachable(f) or f not in reachable(-f) for f in range(1,flags+1))


def mixed_count(K, edges, count):
    regular, special = {}, {}
    for (i,j),g in edges.items():
        (a,c,one,b),s = g
        if c == K.mul(a,b):
            special[i,j] = (K.twist(b,-s),a)
        else:
            regular[i,j] = g
    todo = set(range(count))
    charts, available, components, domains = {}, {}, {}, {}
    while todo:
        root = min(todo)
        members = [root]
        todo.remove(root)
        for v in members:
            for i,j in regular:
                w = j if i == v else i if j == v else None
                if w in todo:
                    todo.remove(w)
                    members.append(w)
        index = {v:i for i,v in enumerate(members)}
        local = {(index[i],index[j]):g for (i,j),g in regular.items() if i in index}
        size,P,frames,loops = projective_count(K,local,len(members))
        if not size:
            return False, 0
        domains[root] = size
        forbidden = {P.evaluate(P.inverse(g),K.q) for g in frames.values()}
        available[root] = lambda x,fs=forbidden,hs=loops: x not in fs and all(P.evaluate(g,x)==x for g in hs)
        for v in members:
            components[v] = root
            charts[v] = P.inverse(frames[index[v]])
    flags = {}
    clauses = []
    names = defaultdict(set)
    for (i,j),values in special.items():
        clause = []
        for v, site_value in zip((i,j),values):
            root = components[v]
            z = P.evaluate(charts[v],site_value)
            if available[root](z):
                names[root].add(z)
                key = (root,z)
                flags.setdefault(key,len(flags)+1)
                clause.append(flags[key])
        clauses.append(clause)
    positive = list(clauses)
    for root,values in names.items():
        clauses.extend([[-flags[root,x],-flags[root,y]] for x,y in combinations(values,2)])
    accepts = two_sat(clauses,len(flags))
    # Independent finite sum over only named values and the single anonymous state.
    roots = list(domains)
    population = 0
    for values in product(*(list(names[r])+[None] for r in roots)):
        on = {flags[r,z] for r,z in zip(roots,values) if z is not None}
        if all(any(f in on for f in clause) for clause in positive):
            weight = 1
            for r,z in zip(roots,values):
                if z is None:
                    weight *= domains[r]-len(names[r])
            population += weight
    assert accepts == (population>0)
    return accepts, population


def polynomial_field(d):
    modulus = {1:3,2:7,3:11,4:19,5:37,6:67}[d]
    def mono(i,j):
        y = 1 << (i+j)
        while y >= 1<<d:
            y ^= modulus << (y.bit_length()-d-1)
        return y
    return Field(tuple(tuple(mono(i,j) for j in range(d)) for i in range(d)))


def random_basis(d, rng):
    while True:
        basis = tuple(rng.randrange(1 << d) for _ in range(d))
        if not solver(basis)[1]:
            return basis


def encode(K, site_count, edges, rng):
    formula = Formula()
    sites = [[formula.var() for _ in range(K.d)] for _ in range(site_count)]
    basis = [random_basis(K.d,rng) for _ in sites]
    for (i,j),((a,c,unit,b),s) in sorted(edges.items()):
        assert unit == 1
        loc = [[] for _ in range(K.d)]
        output = random_basis(K.d,rng)
        def add_word(v, word):
            for pos in bits(linear(output,word)):
                loc[pos].append(v)
        for h,u in enumerate(sites[i]):
            x = K.twist(basis[i][h],s)
            add_word(u,K.mul(a,x))
            for l,v in enumerate(sites[j]):
                p = formula.conjunction(u,v)
                add_word(p,K.mul(x,basis[j][l]))
        for l,v in enumerate(sites[j]):
            add_word(v,K.mul(b,basis[j][l]))
        co = linear(output,c)
        for k,vs in enumerate(loc):
            formula.parity(vs, co>>k&1)
    return formula


def check_instance(K, count, edges, rng, brute=True):
    cnf = encode(K,count,edges,rng)
    data,_ = parse(cnf)
    sites,d,tensors,free = data
    assert sites == count and d == K.d and free == 0
    root,arcs = recover(sites,d,tensors)
    value,*_ = projective_count(root,arcs,sites)
    explicit, P, frames, loops = projective_count(K,edges,sites)
    enumerated = 0
    for z in range(K.q):
        image = {v:P.evaluate(frame,z) for v,frame in frames.items()}
        enumerated += (all(x != K.q for x in image.values()) and
                       all(P.evaluate(g,image[i]) == image[j] for (i,j),g in edges.items()))
    assert value == explicit == enumerated
    if brute:
        full = sum(all(P.evaluate(g,word[i]) == word[j] for (i,j),g in edges.items())
                   for word in product(range(K.q),repeat=count))
        assert full == value
    return value,cnf.count,len(cnf.clauses)


def affine_count(cnf):
    _,rows = parse(cnf)
    piv = independent(rows)
    if any(row == 1 for row in piv):
        return 0
    return 1 << (cnf.count-len(piv))


def checks():
    rng = Random(63097)
    cycles = 0
    for k in range(2,10):
        for defect in (0,1):
            c = Formula()
            v = [c.var() for _ in range(2*k)]
            rhs = [rng.randrange(2) for _ in range(2*k-1)]
            rhs.append((sum(rhs)+defect)%2)
            for i,b in enumerate(rhs):
                c.parity([v[i],v[(i+1)%len(v)]], b)
            c.parity([v[0]],rng.randrange(2))
            assert affine_count(c) == 1-defect
            cycles += 1
    counts = set()
    hidden = 0
    for d in (2,3,4):
        K = polynomial_field(d)
        for case in range(6):
            # The triangle has distinct open neighborhoods, making all three sites recognizable.
            edges = {}
            for i,j in combinations(range(3),2):
                a,b,c = (rng.randrange(K.q) for _ in range(3))
                if c == K.mul(a,b):
                    c ^= 1
                edges[i,j] = ((a,c,1,b),rng.randrange(d))
            value,*_ = check_instance(K,3,edges,rng,brute=d<4)
            counts.add(value)
            hidden += 1
    K = polynomial_field(3)
    sizes = []
    for mode in range(4):
        edges = {}
        for i,j in product(range(3),repeat=2):
            v = 3*i+j
            if j<2:
                edges[v,v+1] = ((0,1,1,0),0)
            if i<2:
                edges[v,v+3] = ((0,1,1,0),0)
        if mode >= 1 and mode <= 2:
            edges[0,4] = ((0,1,1,0),0)
        if mode == 2:
            edges[4,8] = ((0,2,1,0),0)
        if mode == 3:
            edges[0,1] = ((0,1,1,0),1)
        value,variables,clauses = check_instance(K,9,edges,rng,brute=False)
        assert value == (7,1,0,1)[mode]
        sizes.append((value,variables,clauses))
    return cycles,hidden,sorted(counts),sizes


def check_mixed():
    rng = Random(14387)
    trials = words = 0
    classes = set()
    for d in (1,2,3):
        K = polynomial_field(d)
        for trial in range(10):
            edges = {}
            for edge in combinations(range(4),2):
                a,b = (rng.randrange(K.q) for _ in range(2))
                c = K.mul(a,b)
                if rng.randrange(3) == 0:
                    c ^= 1
                edges[edge] = ((a,c,1,b),rng.randrange(d))
            cnf = encode(K,4,edges,rng)
            data,_ = parse(cnf,singleton=d==1)
            count,_,tensors,free = data
            root,recovered = recover(count,d,tensors)
            yes,pop = mixed_count(root,recovered,count)
            assert free == 0
            total = 0
            for word in product(range(K.q),repeat=count):
                ok = True
                for (i,j),((a,c,_,b),s) in edges.items():
                    x,y = K.twist(word[i],s),word[j]
                    if K.mul(x,y) ^ K.mul(a,x) ^ K.mul(b,y) ^ c:
                        ok = False
                        break
                total += ok
            assert total == pop and yes == bool(total)
            words += K.q**count
            classes.add(min(total,2))
            trials += 1
    # A three-leaf star deliberately contains false twins. Check literally all CNF assignments.
    K = polynomial_field(1)
    graph = {(0,j):((0,0,1,0),0) for j in range(1,4)}
    cnf = encode(K,4,graph,rng)
    data,_ = parse(cnf,singleton=True)
    count,d,tensors,free = data
    root,edges = recover(count,d,tensors)
    yes,pop = mixed_count(root,edges,count)
    literal = sum(all(any(((word>>(abs(lit)-1))&1) == (lit>0) for lit in c)
                      for c in cnf.clauses) for word in range(1<<cnf.count))
    assert yes and pop == literal == 9
    # In F16 a nontrivial squaring-squared cycle fixes the nonzero F4 subfield.
    K = polynomial_field(4)
    edges = {(0,1):((0,1,1,0),2),(0,3):((0,1,1,0),0),
             (1,2):((0,1,1,0),0),(2,3):((0,1,1,0),0)}
    assert projective_count(K,edges,4)[0] == 3
    return trials,words,sorted(classes),literal


def check_clones():
    # Grade by cardinality, count the cloned graph independently on vertices.
    cases = 0
    for n in range(2,5):
        links = list(combinations(range(n),2))
        for chosen in range(1<<len(links)):
            base_edges = [e for i,e in enumerate(links) if chosen>>i&1]
            for clones in (1,2,3):
                allowed = [(1 << i)|(1 << j) for i,j in base_edges]
                exact = sum(((1<<clones)-1)**x.bit_count() for x in range(1<<n)
                            if all(x&bad != bad for bad in allowed))
                full = (1<<clones)-1
                direct = 0
                for selection in range(1<<(n*clones)):
                    if all(not (selection & (full<<(i*clones)) and selection & (full<<(j*clones)))
                           for i,j in base_edges):
                        direct += 1
                assert direct == exact
                cases += 1
    return cases


def subline_chart(K, loops):
    P = Projective(K)
    mask = K.q-1
    def triple(z):
        return z&mask, (z>>K.d)&mask, (z>>(2*K.d))&mask

    def trace_zero_matrix(z):
        a,b,c = triple(z)
        return a,b,c,a

    def product_matrix(M,N):
        a,b,c,d = M
        e,f,g,h = N
        return (K.mul(a,e)^K.mul(b,g), K.mul(a,f)^K.mul(b,h),
                K.mul(c,e)^K.mul(d,g), K.mul(c,f)^K.mul(d,h))

    cols = []
    for j in range(3*K.d):
        N = trace_zero_matrix(1<<j)
        packed = 0
        for M,s in loops:
            left = product_matrix(N,M)
            right = product_matrix(M,tuple(K.twist(a,s) for a in N))
            for x,y in zip(left,right):
                packed = (packed<<K.d) | (x^y)
        cols.append(packed)
    basis = solver(cols)[1]
    trials = basis+[x^y for x,y in combinations(basis,2)]
    lines = []
    for z in trials:
        a,b,c = triple(z)
        if not (b or c):
            continue
        lam = K.twist(K.mul(a,a)^K.mul(b,c),-1)
        num, den = (b,a^lam) if b or a^lam else (a^lam,c)
        line = K.mul(num,K.power(den,K.q-2)) if den else K.q
        if line not in lines:
            lines.append(line)
            if len(lines)==3:
                break
    assert len(lines)==3
    def rep(x):
        return (x,1) if x!=K.q else (1,0)
    (a,c),(b,d) = (rep(x) for x in lines[:2])
    pair = P.normalized((a,b,c,d),0)
    scale = P.evaluate(P.inverse(pair),lines[2])
    assert scale not in (0,K.q)
    return P.normalized((K.mul(a,scale),b,K.mul(c,scale),d),0)


def check_constructive_subline():
    rng = Random(21374)
    charts = exclusions = 0
    for d in (1,2,3,4,5,6):
        K = polynomial_field(d)
        P = Projective(K)
        for _ in range(6):
            while True:
                a,b,c,e = (rng.randrange(K.q) for _ in range(4))
                if K.mul(a,e)!=K.mul(b,c):
                    break
            h = P.normalized((a,b,c,e),0)
            s = rng.randrange(d)
            g = P.combine(h,P.combine((P.one[0],s),P.inverse(h)))
            loops = [g,P.combine(g,g)]
            frame = subline_chart(K,loops)
            t = gcd(d,s)
            fixed_basis = solver([K.twist(1<<j,t) ^ (1<<j) for j in range(d)])[1]
            assert len(fixed_basis) == t
            listed = [P.evaluate(frame,K.q)] + [P.evaluate(frame,linear(fixed_basis,i)) for i in range(1<<t)]
            genuine = {x for x in range(K.q+1) if all(P.evaluate(f,x)==x for f in loops)}
            assert set(listed) == genuine and len(listed) == len(genuine)
            for count in range(1,min(len(listed),8)):
                bad = set(listed[:count])
                assert any(x not in bad for x in listed[:count+1])
                exclusions += 1
            charts += 1
    return charts,exclusions


if __name__ == '__main__':
    print('pinned cycles, hidden-chart triangles, attained triangle counts, four mixed grids', checks())
    print('singular mixed systems, full site words, multiplicities clipped at two, raw CNF count', check_mixed())
    print('independent-set clone identities',check_clones())
    print('constructed subline charts and excluded-point witness tests',check_constructive_subline())
