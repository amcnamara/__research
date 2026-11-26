"""Verify rank-gap restriction construction and the direct-sum lower bound."""
from itertools import combinations
from random import Random

from quadratic_pair_dichotomy import bits, image, rank, parity, solve_columns
from seven_variable_quadratic_core import F, TESTS, U as SEVEN_U, X as SEVEN_X, bit_values


def affine(rows, n):
    """Particular solution and homogeneous basis for bit-coded equations."""
    basis = {}
    for mask,b in rows:
        while mask:
            i = mask.bit_length()-1
            if i not in basis:
                basis[i] = mask,b
                break
            old,s = basis[i]
            mask,b = mask ^ old,b ^ s
        if not mask and b:
            return None,[]
    def backsolve(free, use_rhs):
        x = free
        for i in sorted(basis):
            mask,b = basis[i]
            x ^= (parity(mask & x) ^ (b if use_rhs else 0)) << i
        return x
    return backsolve(0,True), [backsolve(1 << j,False) for j in range(n) if j not in basis]


def count(rows, n):
    basis = {}
    for mask,b in rows:
        while mask:
            i = mask.bit_length()-1
            if i not in basis:
                basis[i] = mask,b
                break
            mask,b = mask ^ basis[i][0], b ^ basis[i][1]
        if not mask and b:
            return 0
    return 1 << (n-len(basis))


def avoid(base, events, n):
    def margin(eqs):
        return count(eqs,n)-sum(count(eqs+event,n) for event in events)
    assert margin(base) > 0
    chosen = base[:]
    for i in range(n):
        bit = int(margin(chosen+[(1 << i,0)]) <= 0)
        chosen.append((1 << i,bit))
    x,_ = affine(chosen,n)
    assert x is not None
    return x


def restriction(row, basis):
    return sum(parity(row & v) << i for i,v in enumerate(basis))


def polar_matrix(forms, coeff):
    return [image(col,coeff) for col in zip(*forms)]


def radical(forms, n):
    return affine([(row,0) for form in forms for row in form], n)[1]


def projection_complement(R,n):
    rows = list(R)
    complement = []
    for j in range(n):
        if rank(rows+[1<<j]) > len(rows):
            rows.append(1<<j)
            complement.append(1<<j)
    return complement


def minimum(forms,R):
    return min((rank([restriction(image(C,v),R) for v in R]),l)
               for l in range(1,1<<len(forms))
               for C in [polar_matrix(forms,l)])


def high_chart(high,R,Z):
    r,d = len(high),len(Z)
    nR = len(R)
    E, vectors = [],[]
    for z in Z+[0]*r:
        base = [(v,parity(image(B,u) & z)) for v,(u,B) in
                zip(E,((u,B) for u in vectors for B in high))]
        nullE = affine([(row,0) for row in E],nR)[1]
        events = []
        for l in range(1,1<<r):
            C = polar_matrix(high,l)
            events.append([(restriction(image(C,image(R,h)),R), parity(image(C,image(R,h)) & z))
                           for h in nullE])
        v = z ^ image(R,avoid(base,events,nR))
        for u in vectors:
            assert all(not parity(image(B,u) & v) for B in high)
        vectors.append(v)
        E += [restriction(image(B,v),R) for B in high]
        assert rank(E) == len(E)
    U,Y = vectors[:d],vectors[d:]
    selectors = []
    for j in range(r):
        rhs = 1 << (j*r+j)
        a,_ = affine([(row,(rhs>>i)&1) for i,row in enumerate(E[d*r:])],nR)
        assert a is not None
        selectors.append(image(R,a))
    assert rank(U+Y+selectors)==d+2*r
    return U,Y,selectors


def kernel(forms):
    n = len(forms[0])
    low,high = [],list(forms)
    while high:
        R = radical(low,n)
        Z = projection_complement(R,n)
        r,d = len(high),len(Z)
        small,l = minimum(high,R)
        if small >= 2*r*(d+r-1)+r:
            return low,high,high_chart(high,R,Z)
        # Replace one basis member by this low combination.
        low.append(polar_matrix(high,l))
        high.pop(next(bits(l)))
    R = radical(low,n)
    return low,[],(projection_complement(R,n),[],[])


def quadratic(B,x):
    return sum(parity(B[i] & x & ((1 << i)-1)) for i in bits(x)) & 1


def value(forms,x):
    return sum(quadratic(B,x) << j for j,B in enumerate(forms))


def random_form(n,rng,ordinary=None):
    B = [0]*n
    for i,j in combinations(range(n) if ordinary is None else ordinary,2):
        if rng.randrange(2):
            B[i] |= 1 << j
            B[j] |= 1 << i
    return B


def chart_system(low,high,chart,sites,rng):
    """Pivot high equations, then solve small low systems by exhaustive search."""
    U,Y,A = chart
    h,r,d = len(low),len(high),len(U)
    n = len((low+high)[0])
    k = h+r
    # Output rows grouped by low and high globally.
    coupling = [[rng.randrange(1 << (k*sites)) for _ in range(n)] for i in range(sites)]
    def output(i,x):
        return ((value(low,x) << (h*i)) ^ (value(high,x) << (h*sites+r*i))
                ^ image(coupling[i],x))
    def highpart(x):
        return x >> (h*sites)
    target = rng.randrange(1 << (k*sites))
    offsets,columns = [],[]
    for i in range(sites):
        mask = (1 << (r*(i+1)))-1
        for control in range(1<<r):
            x = image(A,control)
            current = [output(i,x ^ y)^output(i,x) for y in Y]
            if rank(highpart(v)&mask for v in columns+current) == r*(i+1):
                offsets.append(x)
                columns += current
                break
        assert len(offsets)==i+1
    for z in range(1 << (d*sites)):
        inputs = [x ^ image(U, (z >> (d*i)) & ((1<<d)-1)) for i,x in enumerate(offsets)]
        remaining = target
        for i,x in enumerate(inputs):
            remaining ^= output(i,x)
        yc = solve_columns(list(map(highpart,columns)),highpart(remaining))
        words = [x ^ image(Y,(yc >> (r*i)) & ((1<<r)-1)) for i,x in enumerate(inputs)]
        found = 0
        for i,x in enumerate(words):
            found ^= output(i,x)
        if target == found:
            return True
    return False


def pairing(B,x,y):
    return parity(image(B,x)&y)


def symplectic(B,vectors):
    vectors = list(vectors)
    pairs,rad = [],[]
    while vectors:
        a = vectors.pop()
        j = next((j for j,b in enumerate(vectors) if pairing(B,a,b)),None)
        if j is None:
            rad.append(a)
            continue
        b = vectors.pop(j)
        pairs.append((a,b))
        vectors = [v ^ (a if pairing(B,v,b) else 0) ^ (b if pairing(B,v,a) else 0)
                   for v in vectors]
    return pairs,rad


def scalar_chart(B,R):
    W,T = symplectic(B,R)
    Z = projection_complement(R,len(B))
    d = len(Z)
    for a,b in W:
        Z = [v ^ (a if pairing(B,v,b) else 0) ^ (b if pairing(B,v,a) else 0) for v in Z]
    null = affine([(restriction(image(B,t),Z),0) for t in T],d)[1]
    Z0 = [image(Z,x) for x in null]
    Z1 = [image(Z,x) for x in projection_complement(null,d)]
    c = len(Z1)
    tau = rank(restriction(image(B,z),Z0) for z in Z0)
    rho = 2*len(W)
    essential = d+rank(image(B,v) for v in R)
    assert essential == d+rho+c
    if rho < tau+2:
        assert essential <= 2*d
        return None
    directions = [restriction(image(B,z),T) for z in Z1]
    fixed = []
    for j in range(c):
        t,_ = affine([(row,int(i==j)) for i,row in enumerate(directions)],len(T))
        fixed.append(image(T,t))
    for z0,zspace in [(True,Z0),(False,Z1)]:
        for i,z in enumerate(zspace):
            for j in range(0 if z0 else i+1,c):
                if pairing(B,z,Z1[j]):
                    z ^= fixed[j]
            zspace[i] = z
    U,singles = symplectic(B,Z0+Z1)
    assert 2*len(U)==tau
    section = list(singles)
    for (u,v),(a,b) in zip(U,W):
        section.extend((u^a,v^b))
    a,b = W[len(U)]
    chart = section+[a,b]
    assert rank(R+section)==len(R)+d
    for i,j in combinations(range(len(chart)),2):
        assert pairing(B,chart[i],chart[j]) == (i==d and j==d+1)
    return chart


def scalar_checks(rng):
    counts = [0,0]
    for n in range(2,19):
        for d in range(n+1):
            for _ in range(2):
                R = []
                while len(R)<n-d:
                    v = rng.randrange(1<<n)
                    if rank(R+[v]) > len(R):
                        R.append(v)
                B = random_form(n,rng)
                counts[int(scalar_chart(B,R) is not None)] += 1
    return counts


def pin_table(table, perturbations):
    n = (len(table)-1).bit_length()
    pin = {}
    for rows in perturbations:
        f = [y ^ bit_values(rows,x) for x,y in enumerate(table)]
        for y in set(f):
            fiber = [x for x in range(len(f)) if f[x]==y]
            for h in range(1,1<<n):
                if all(parity(h & x) == parity(h & fiber[0]) for x in fiber):
                    pin[h] = (rows,y,parity(h & fiber[0]))
    return pin


def pin_checks():
    models = [(F,7,TESTS),([0,0,0,1],2,[(i,) for i in range(4)])]
    pins = [pin_table(f,tests) for f,n,tests in models]
    assert list(map(len,pins)) == [127,3]
    # Actual product fibers under perturbations on all 511 linear hyperplanes in 9 bits.
    for H in range(1,512):
        fibers = []
        right = 1
        for j,(f,n,_) in enumerate(models):
            h = H & 127 if j==0 else H >> 7
            if not h:
                fibers.append([x for x in range(len(f)) if f[x]==0])
                continue
            rows,y,b = pins[j][h]
            desired = right
            right ^= desired
            shift = (h & -h) if b != desired else 0
            # Precomposing the perturbed quadratic table by translation changes only its affine part.
            fibers.append([x for x in range(1<<n)
                           if f[x^shift] ^ bit_values(rows,x^shift) == y])
        assert fibers[0] and fibers[1]
        assert all(parity(H & (a | (b << 7))) for a in fibers[0] for b in fibers[1])
    return len(pins[0]),len(pins[1])


def mixed_checks(rng):
    solved = 0
    for k in range(3,11):
        for copies in (1,2,4):
            kinds = (['seven']*(k//3) + ['product']*(k%3))*copies
            nout = k*copies
            inputs = []
            for kind in kinds:
                dim = 7 if kind=='seven' else 2
                inputs.append([rng.randrange(1 << nout) for _ in range(dim)])
            offsets, columns = [],[]
            out_start = 0
            for i,kind in enumerate(kinds):
                if kind=='seven':
                    free, selectors, tab, r = SEVEN_U,SEVEN_X,F,3
                else:
                    free, selectors, tab, r = [1],[2],[0,0,0,1],1
                mask = (1 << (out_start+r))-1
                for w in range(1<<len(selectors)):
                    x = image(selectors,w)
                    trial = [((tab[x^u]^tab[x])<<out_start) ^ image(inputs[i],u) for u in free]
                    if rank(v&mask for v in columns+trial)==out_start+r:
                        offsets.append((x,free,tab,out_start))
                        columns.extend(trial)
                        break
                assert len(offsets) == i+1
                out_start += r
            def evaluate(words):
                y = 0
                for i,x in enumerate(words):
                    _,_,tab,start = offsets[i]
                    y ^= (tab[x]<<start) ^ image(inputs[i],x)
                return y
            target = rng.randrange(1<<nout)
            y = solve_columns(columns,target ^ evaluate([s[0] for s in offsets]))
            words = [x ^ image(free,(y>>start)&((1<<len(free))-1)) for x,free,_,start in offsets]
            assert evaluate(words) == target
            solved += 1
    return solved


if __name__ == '__main__':
    rng = Random(88052)
    totals = {}
    for k,n,with_low in [(2,10,0),(3,18,0),(4,32,0),(3,20,1),(4,36,1)]:
        forms = [random_form(n,rng) for _ in range(k-with_low)]
        if with_low:
            low = [0]*n
            low[0],low[1]=2,1
            forms.append(low)
            forms[0] = [a^b for a,b in zip(forms[0],low)]
        low,high,C = kernel(forms)
        assert len(low)==with_low and len(high)==k-with_low
        solved = sum(chart_system(low,high,C,sites,rng) for sites in (1,2,3) for _ in range(3))
        assert solved==9
        totals[(k,n,len(low))] = solved
    n = 18
    ac,other = [0]*n,[0]*n
    for B,i,j in [(ac,0,2),(other,0,3),(other,1,2)]:
        B[i] |= 1 << j
        B[j] |= 1 << i
    mixed = [random_form(n,rng),ac,other]
    low,high,C = kernel(mixed)
    assert (len(low),len(high),len(C[0])) == (2,1,4)
    assert not any((quadratic(ac,x)^parity(x&5))==0 and quadratic(other,x)==1
                   for x in range(16))
    print('dense coupled high-chart witnesses',totals)
    print('low-dimension-four dual-number hole retained; mixed robust witnesses', mixed_checks(rng))
    print('fragile directional tables and verified hyperplanes',pin_checks(),511)
    print('scalar extensions, bounded full cores vs split sections',scalar_checks(rng))
