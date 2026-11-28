"""Compare sparse-table affine symmetry discovery with exhaustive finite groups."""

from collections import Counter
from itertools import combinations, product


def parity(x):
    return x.bit_count()%2


def apply_columns(cols, x):
    y = 0
    while x:
        bit = x & -x
        y ^= cols[bit.bit_length()-1]
        x ^= bit
    return y


def insert(basis, x):
    while x:
        j = x.bit_length()-1
        if j not in basis:
            basis[j] = x
            return True
        x ^= basis[j]
    return False


def echelon(rows):
    basis = {}
    for x in rows:
        insert(basis,x)
    return basis


def solutions(equations, n):
    # Rows have the Boolean RHS in bit 0 and unknown coefficients above.
    pivots = echelon(equations)
    if 0 in pivots:
        return []
    def fill(x):
        for j,row in sorted(pivots.items()):
            if parity(row & x):
                x ^= 1 << j
        return x >> 1
    base = fill(1)
    return [base]+[base ^ fill(1 << j) for j in range(1,n+1) if j not in pivots]


def coordinate_solver(cols):
    pivots = {}
    for j,col in enumerate(cols):
        tag = 1 << j
        while col:
            v = col.bit_length()-1
            if v not in pivots:
                pivots[v] = (col,tag)
                break
            x,y = pivots[v]
            col, tag = col^x,tag^y
        assert col
    def coordinates(x):
        tag = 0
        while x:
            y,z = pivots[x.bit_length()-1]
            x,tag = x^y,tag^z
        return tag
    return coordinates


def native_coeff(rows, n, anchored=False):
    count = Counter()
    for row in rows:
        for a,b in combinations(row,2):
            chars = [(1 << (abs(t)-1)) if abs(t)<=n else 0 for t in (a,b)]
            assert anchored or all(chars)
            count[chars[0]^chars[1]] += 1 if a*b > 0 else -1
    return {w:s for w,s in count.items() if w and s}


def energy(table,x):
    return sum(c*(-1)**parity(w & x) for w,c in table.items())


def affine_value(cols, x):
    n = len(cols)
    return sum(parity(form & ((1<<n)|x)) << j for j,form in enumerate(cols))


def pull(cols, form):
    n = len(cols)
    return apply_columns(cols,form & ((1<<n)-1)) ^ (form & (1<<n))


def generated(c, n, rank):
    support = sorted(c)
    differences = sorted({a^b for a,b in combinations(support,2)})
    result = set()
    for t in solutions([w<<1 for w in support],n):
        result.add(tuple((1<<i) | (((t>>i)&1)<<n) for i in range(n)))
    for k in range(min(rank,n)+1):
        for low in combinations(differences,k):
            basis = echelon(low)
            if len(basis)!=k:
                continue
            coords = list(low)
            for j in range(n):
                if insert(basis,1<<j):
                    coords.append(1<<j)
            index = coordinate_solver(coords)
            local = {}
            for w,num in c.items():
                u,q = divmod(index(w),1<<k)
                local.setdefault(u,[0]*(1<<k))[q] = num
            for S in product(range(1<<k),repeat=k):
                if len(echelon(S)) != k:
                    continue
                for b in range(1<<k):
                    eqs = []
                    for u,row in local.items():
                        allowed = []
                        for pair in range(1<<(k+1)):
                            e,d = divmod(pair,1<<k)
                            if all(row[apply_columns(S,q)^d]==(-1)**(e^parity(b&q))*value
                                   for q,value in enumerate(row)):
                                allowed.append(pair)
                        if not allowed:
                            eqs.append(1)
                            break
                        first = allowed[0]
                        local_eqs = []
                        for h in range(1,1<<(k+1)):
                            if all(not parity((p^first)&h) for p in allowed):
                                rhs = parity(first & h)
                                local_eqs.append((h,rhs))
                                linear = sum(h << (j*(k+1)) for j in range(n-k) if (u>>j)&1)
                                eqs.append((linear<<1)|rhs)
                        # Independent comparison with the full small coset.
                        assert allowed == [p for p in range(1<<(k+1)) if
                                           all(parity(p&h)==rhs for h,rhs in local_eqs)]
                    for dp in solutions(eqs,(n-k)*(k+1)):
                        pieces = tuple((dp >> (j*(k+1))) & ((1<<(k+1))-1) for j in range(n-k))
                        cols = []
                        for i in range(n):
                            u,q = divmod(index(1<<i),1<<k)
                            e,d = divmod(apply_columns(pieces,u),1<<k)
                            new_mask = apply_columns(coords,(u<<k)|(apply_columns(S,q)^d))
                            cols.append(new_mask|((e^parity(b&q))<<n))
                        result.add(tuple(cols))
    return result


def exhaustive(c,n,rank):
    result = set()
    for F in product(range(1,1<<n),repeat=n):
        if len(echelon(F))!=n:
            continue
        if len(echelon(apply_columns(F,w)^w for w in c)) > rank:
            continue
        for t in range(1<<n):
            if all(c.get(apply_columns(F,w),0)==(-1)**parity(t&w)*v for w,v in c.items()):
                result.add(tuple(f|(((t>>j)&1)<<n) for j,f in enumerate(F)))
    return result


def word_orbit(generators,x):
    nodes = {x}
    pending = [x]
    while pending:
        v = pending.pop()
        for g in generators:
            y = affine_value(g,v)
            if y not in nodes:
                nodes.add(y)
                pending.append(y)
    return nodes


def pull_list(generators,f,n):
    basis,retained = {},[]
    start = f^(1<<n)
    if insert(basis,start):
        retained.append((start,()))
    for form,path in retained:
        for g in generators:
            y = pull(g,form)
            if insert(basis,y):
                retained.append((y,path+(g,)))
    return retained


def control(rows,n,anchored):
    coeff = native_coeff(rows,n,anchored)
    checks = 0
    for rank in (0,1,2):
        generators = generated(coeff,n,rank)
        brute = exhaustive(coeff,n,rank)
        assert generators <= brute
        for x in range(1<<n):
            orbit = word_orbit(generators,x)
            assert orbit == word_orbit(brute,x)
            assert all(energy(coeff,x)==energy(coeff,y) for y in orbit)
            for f in range(1,2<<n):
                forms = pull_list(generators,f,n)
                hit = False
                for h,path in forms:
                    y = x
                    for g in reversed(path):
                        y = affine_value(g,y)
                    assert parity(h & (x|(1<<n))) == 1^parity(f & (y|(1<<n)))
                    hit |= not parity(f & (y|(1<<n)))
                assert hit == any(not parity(f & (y|(1<<n))) for y in orbit)
                checks += 1
    return checks


def attachment():
    n = 6
    # A large conditional complement can preserve an entire private source.
    c = native_coeff([(1,2,3),(3,4,5),(4,5,-6)],n)
    a = tuple((1<<i)^(3 if i>=2 else 0) for i in range(n))
    assert all(energy(c,x)==energy(c,affine_value(a,x)) for x in range(1<<n))
    target = (1<<n)|1|4
    forms = pull_list([a],target,n)
    bad = [x for x in range(1<<n) if all(not parity(h & ((1<<n)|x)) for h,_ in forms)]
    assert bad == [x for x in range(1<<n) if x%8 in (0,7)]
    assert all(energy(c,x)>-3 for x in bad)
    return len(bad)


if __name__ == "__main__":
    examples = [
        ([(1,2,3)],3,False),
        ([(1,2,3),(1,-2,3),(1,2,-3)],3,False),
        ([(1,2,3),(-1,2,4),(2,3,-4)],3,True),
        ([(1,2,4),(-1,2,4),(1,3,4),(-1,3,4),(1,2,3)],3,True),
    ]
    count = sum(control(*example) for example in examples)
    print(f"{count} affine-form transport comparisons against exhaustive affine group orbits")
    print(f"{attachment()} exceptional six-bit words excluded by a single original row")
