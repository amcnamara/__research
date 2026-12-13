"""First public selector under an unknown simultaneous affine change of literals.

The promise is on the equation span. Satisfying points alone need not
supply the same bounded-degree derivations. A rejected search is never
used as an unrestricted NO certificate.
"""

from itertools import combinations

from closed_public_products_below_the_last_degree import (
    apply,evaluate,indexbits,insert,nullspace,search)
from hidden_binary_literals_in_a_public_quadratic_span import (
    acquire,polar_space,preserving,product,solver,wedge_masks)
from surviving_public_selector_monomials import bits,product_term


def units(n):
    return [1<<i for i in range(n)]


def transpose(n,M):
    return [sum(((row>>j)&1)<<i for i,row in enumerate(M)) for j in range(n)]


def pack(n,M):
    return sum(x<<(n*i) for i,x in enumerate(M))


def unpack(n,x):
    return [(x>>(n*i))&((1<<n)-1) for i in range(n)]


def kernel(n,rows):
    pivots = {}
    for r in rows:
        insert(pivots,r)
    return nullspace(pivots,n)[1]


def saturated(n,eqs):
    """Return a basis of all rows of degree ≤2 obtained by the degree-3 rule."""
    terms = [sum(part) for j in range(4) for part in combinations(units(n),j)]
    cap = n+1+n*(n-1)//2
    pos = {z:i for i,z in enumerate(terms)}
    shifts = [[pos[z|x] for z in terms[:cap]] for x in units(n)]
    span = {}
    todo = [sum(1<<pos[z] for z in f) for f in eqs]
    while todo:
        i = insert(span,todo.pop())
        if i is None or i>=cap:
            continue
        if i==0:
            return [{0}]
        support = list(indexbits(span[i]))
        for move in shifts:
            value = 0
            for j in support:
                value ^= 1<<move[j]
            todo.append(value)
    return [{terms[j] for j in indexbits(r)} for i,r in span.items() if i<cap]


def restrict(n,eqs,pins):
    """Pin linear forms and return a chart on the remaining affine space."""
    forms = [sum(f) for f in pins]
    P,K = solver(transpose(n,forms))
    origin = P(sum((0 in f)<<i for i,f in enumerate(pins)))
    if origin is None:
        return None
    substitution = {0:{0}}
    for i,x in enumerate(units(n)):
        substitution[x] = {1<<j for j,z in enumerate(K) if x&z}
        if x&origin:
            substitution[x].add(0)
    def reduce(f):
        out = set()
        for term in f:
            if term not in substitution:
                x,y = bits(term)
                mult = set()
                for z in substitution[x]:
                    mult ^= product_term(substitution[y],z)
                substitution[term] = mult
            out ^= substitution[term]
        return out
    short = list(filter(bool,map(reduce,eqs)))
    return len(K),short,lambda y:origin^apply(K,y)


def trace_kernel(n,A):
    words = [pack(n,M) for M in A]
    transposed = [pack(n,transpose(n,M)) for M in A]
    radical = kernel(len(A),(sum(((x&y).bit_count()&1)<<i for i,x in enumerate(words))
                             for y in transposed))
    rows = (r for a in radical for r in unpack(n,apply(words,a)))
    return kernel(n,rows),len(radical)


def commutant(n,A):
    rows = {}
    for M in A:
        T = transpose(n,M)
        for i,c in enumerate(M):
            left = sum(1<<(n*h) for h in indexbits(c))
            for j,b in enumerate(T):
                insert(rows,(left<<j)^(b<<(n*i)))
    return [unpack(n,x) for x in nullspace(rows,n*n)[1]]


def maximal(n,A):
    """Recover just one maximal class, in any internal linear basis."""
    K,r = trace_kernel(n,A)
    k = len(K)
    if not k:
        return None
    coord,_ = solver(K)
    induced = []
    for M in A:
        T = transpose(n,M)
        image = [coord(apply(T,x)) for x in K]
        if None in image:
            return None
        induced.append(transpose(k,image))
    C = commutant(k,induced)
    selected = {}
    for B in C:
        zero = selected.copy()
        for b in B:
            insert(zero,b)
        if len(zero)<k:
            selected = zero
        else:
            for i,b in enumerate(B):
                insert(selected,b^(1<<i))
            if len(selected)==k:
                return None
    U = [apply(K,x) for x in nullspace(selected,k)[1]]
    return U,r,k,len(C)


def local(n,eqs,U,*,all_values=False):
    """Return one admissible assignment on a free class or clique class."""
    pairs = wedge_masks(n)
    position = {x:i for i,x in enumerate(pairs)}
    def top(f):
        return sum(1<<position[x] for x in f if x in position)
    proj,null = solver([top(f) for f in eqs])
    coord,_ = solver(U)
    equations = []
    for i,j in combinations(range(len(U)),2):
        g = product(U[i],U[j])
        lift = proj(top(g))
        if lift is None:
            continue
        for a in indexbits(lift):
            g ^= eqs[a]
        b = coord(sum(g))
        if b is None:
            return None
        f = {(1<<i)|(1<<j)} | set(bits(b))
        if 0 in g:
            f.add(0)
        equations.append(f)
    if not equations:
        return ([],0) if all_values else (0,0)
    if len(equations)!=len(U)*(len(U)-1)//2:
        return None
    assignments,_ = search(len(U),2,equations)
    if len(assignments)!=len(U)+1:
        return None
    return (assignments if all_values else assignments[0]),len(assignments)


def decide(n,eqs):
    """A failed verification or unsupported structure gives 'outside'."""
    original = [set(f) for f in eqs]
    if n<0 or any(x<0 or x.bit_length()>n or x.bit_count()>2
                  for f in original for x in f):
        raise ValueError("quadratic equations expected")
    eqs = original
    log = []
    charts = []
    while True:
        closure = saturated(n,eqs)
        if {0} in closure:
            return ("impossible" if not charts else "outside"),None,log
        linear = [f for f in closure if all(x.bit_count()<=1 for x in f)]
        view = restrict(n,closure,linear)
        if view is None:
            return "outside",None,log
        n,rows,lift = view
        charts.append(lift)
        if not rows:
            log.append((n,len(linear)))
            break
        S = polar_space(n,rows)
        A = preserving(n,S)
        trial = maximal(n,A)
        if not trial:
            return "outside",None,log
        U,r,k,c = trial
        chosen = local(n,rows,U)
        if chosen is None:
            return "outside",None,log
        z,size = chosen
        log.append((n,len(linear),len(S),len(A),r,k,c,len(U),size))
        pins = [set(bits(u))^({0} if z>>i&1 else set()) for i,u in enumerate(U)]
        view = restrict(n,rows,pins)
        if not U or view is None:
            return "outside",None,log
        n,eqs,lift = view
        charts.append(lift)
    y = 0
    for lift in reversed(charts):
        y = lift(y)
    if any(evaluate(f,y) for f in original):
        return "outside",None,log
    return "verified",y,log


def read(rows):
    rows = tuple(rows)
    parsed = acquire(rows)
    if parsed is None:
        return "outside",None,[]
    n,eqs,expand,_,_ = parsed
    status,y,log = decide(n,eqs)
    if y is None:
        return status,None,log
    word = expand(y)
    if any(all(word[abs(i)]!=int(i>0) for i in clause) for clause in rows):
        return "outside",None,log
    return status,word,log
