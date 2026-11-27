"""Finite checks for period grouping, forced side values and counting projections."""

from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, permutations, product
from operator import xor
from random import Random

from local_dictionary_side_terms import (
    f8mul, f8prod, poly_add, poly_mul, reduce_boolean, unit,
)


def value(form, word):
    coeff, constant = form
    return constant ^ reduce(xor, (f8mul(a, x) for a, x in zip(coeff, word)), 0)


def bit_value(form, bits):
    return form[1] ^ reduce(xor, (a for i, a in enumerate(form[0]) if bits >> i & 1), 0)


def bit_rank(masks):
    basis = {}
    for row in masks:
        while row:
            j = row.bit_length()-1
            if j in basis:
                row ^= basis[j]
            else:
                basis[j] = row
                break
    return tuple(basis.values())


def solve_rows(equations, n):
    """Return a particular solution and a basis of homogeneous solutions."""
    pivots = {}
    for mask, b in equations:
        while mask:
            j = mask.bit_length()-1
            if j in pivots:
                a, right = pivots[j]
                mask, b = mask ^ a, b ^ right
            else:
                pivots[j] = mask, b
                break
        else:
            if b:
                return None
    def complete(bits, homogeneous=False):
        for j,(mask,b) in sorted(pivots.items()):
            if ((bits & mask).bit_count() % 2) ^ (b if not homogeneous else 0):
                bits ^= 1 << j
        return bits
    return complete(0), [complete(1<<j,True) if j not in pivots else 0 for j in range(n)]


def periods(forms):
    scalar = 1
    groups = defaultdict(list)
    leftovers = []
    for a,b in forms:
        leading = next((x for x in a if x), 0)
        if not leading:
            leftovers.append((a,b))
            continue
        scalar = f8mul(scalar,leading)
        inv = next(x for x in range(1,8) if f8mul(x,leading) == 1)
        groups[tuple(f8mul(x,inv) for x in a)].append(f8mul(b,inv))
    duplicate = []
    output = leftovers[:]
    for a,offsets in groups.items():
        counts = Counter(offsets)
        for b,num in counts.items():
            duplicate.extend([(a,b)]*(num-1))
        S = set(offsets)
        t0 = min(S)
        T = {b^t0 for b in S if {s^b^t0 for s in S} == S}
        remaining = S.copy()
        while remaining:
            b = min(remaining)
            flat=T.copy()
            if len(T)==1:
                for target in sorted(remaining):
                    candidate=target^b
                    extension={z^candidate for z in flat}
                    if all((z^b) in remaining for z in extension):
                        flat |= extension
            def q(x):
                return f8prod(x^t for t in flat)
            remaining -= {b^t for t in flat}
            output.append((tuple(q(x) for x in a),q(b)))
    return output,duplicate,scalar


def restricted(form, origin, directions):
    c = bit_value(form,origin)
    a = tuple(bit_value(form,origin ^ d)^c for d in directions)
    return a,c


def hull_demands(forms):
    groups=defaultdict(set)
    for a,b in forms:
        leading=next((x for x in a if x),0)
        if not leading:
            if not b:
                return None
            continue
        inv=next(x for x in range(1,8) if f8mul(x,leading)==1)
        groups[tuple(f8mul(x,inv) for x in a)].add(f8mul(b,inv))
    equations=[]
    for a,S in groups.items():
        dimension=len(bit_rank(a))
        if 1<<dimension > 2*len(S):
            continue
        V={0}
        for t in bit_rank(a):
            V|={x^t for x in V}
        A=V-S
        if not A:
            return None
        for mask in range(1,8):
            left=sum((((t&mask).bit_count()%2)<<j) for j,t in enumerate(a))
            signs={(v&mask).bit_count()%2 for v in A}
            if left and len(signs)==1:
                equations.append((left,signs.pop()))
    return equations


def solve(forms,n,counts):
    demands = hull_demands(forms)
    if demands is None:
        counts['empty_hulls'] += 1
        return None
    if demands:
        counts['hull_rounds'] += 1
        solved = solve_rows(demands,n)
        if solved is None:
            counts['hull_inconsistencies'] += 1
            return None
        origin,directions = solved
        rec = solve([restricted(f,origin,directions) for f in forms],n,counts)
        if rec is None:
            return None
        return origin ^ reduce(xor,(d for i,d in enumerate(directions) if rec>>i & 1),0)
    grouped, junk, scale = periods(forms)
    if len(grouped) < len(forms):
        counts['period_rounds'] += 1
    assert scale and all(len(a) == n for a,_ in junk)
    demands = []
    rest = []
    for a,b in grouped:
        span = bit_rank(a)
        if not span:
            if not b:
                return None
            continue
        if b and len(bit_rank((*a,b))) > len(span):
            continue
        if len(span) == 1:
            t = span[0]
            mask = sum((int(bool(x))<<i) for i,x in enumerate(a))
            demands.append((mask,1 ^ int(b == t)))
        else:
            rest.append((a,b))
    if demands:
        counts['linear_rounds'] += 1
        result = solve_rows(demands,n)
        if result is None:
            counts['inconsistent'] += 1
            return None
        origin,directions = result
        rec = solve([restricted(f,origin,directions) for f in rest],n,counts)
        if rec is None:
            return None
        return origin ^ reduce(xor,(d for i,d in enumerate(directions) if rec>>i & 1),0)
    if len(rest) < len(forms):
        return solve(rest,n,counts)
    rows = bit_rank(sum(((a>>k)&1)<<j for j,a in enumerate(coeff))
                    for coeff,_ in rest for k in range(3))
    counts['max_terminal_rank'] = max(counts['max_terminal_rank'], len(rows))
    for y in range(1<<len(rows)):
        lifted = solve_rows([(row,(y>>i)&1) for i,row in enumerate(rows)],n)[0]
        if all(bit_value(f,lifted) for f in rest):
            return lifted
    return None


def clause(n, slots):
    a = [0]*n
    b = 0
    for j,(index,target) in enumerate(slots):
        a[index] ^= 1 << j
        if target:
            b ^= 1<<j
    return tuple(a),b


def parity(n, slots, rhs):
    return [clause(n,zip(slots,w)) for w in product(range(2), repeat=len(slots))
            if sum(w)%2 != rhs]


def solve_tests():
    rng = Random(19277)
    counts = Counter()
    for n in range(2,7):
        for j in range(65):
            factors = []
            for _ in range(rng.randrange(1,8)):
                xs = rng.sample(range(n),rng.randrange(1,min(3,n)+1))
                if rng.randrange(2):
                    factors.extend(parity(n,xs,rng.randrange(2)))
                else:
                    factors.append(clause(n,zip(xs,[rng.randrange(2) for x in xs])))
            if j%4 == 0:
                factors.append(rng.choice(factors))
            if j%3 == 0:
                factors.append((tuple(rng.randrange(8) for i in range(n)),rng.randrange(8)))
            actual = solve(factors,n,counts)
            truth = any(all(bit_value(f,w) for f in factors) for w in range(1<<n))
            assert (actual is not None) == truth
            if truth:
                assert all(bit_value(f,actual) for f in factors)
            counts['truth_tests'] += 1
    # Dense connected overlap: inconsistent binary charge on larger cyclic systems.
    for n in (8,31,80):
        forms = [f for i in range(n) for f in parity(n,[i,(i+1)%n],int(i==0))]
        assert solve(forms,n,counts) is None
    return dict(counts)


def poly(form):
    a,b = form
    return poly_add({(0,)*len(a):b} if b else {},
                    *({unit(i,len(a)):c} for i,c in enumerate(a) if c))


def raw_formal_cycles():
    """Formal proof from local coset corrections and an actual binary contradiction."""
    cases = 0
    for n in (2,3,4):
        for charge in range(1<<n):
            if charge.bit_count()%2 != 1:
                continue
            zero=(0,)*n
            one={zero:1}
            xs=[{unit(i,n):1} for i in range(n)]
            B=[poly_add(poly_mul(x,x),x) for x in xs]
            groups=[parity(n,[i,(i+1)%n],(charge>>i)&1) for i in range(n)]
            old=[reduce(poly_mul,(poly(f) for f in g),one) for g in groups]
            new=[]
            corrections=[]
            scalars=[]
            for original,ff in zip(old,groups):
                compressed,dup,co=periods(ff)
                assert len(compressed)==1 and not dup
                candidate=poly_mul(poly(compressed[0]),{zero:co})
                residual,multipliers=reduce_boolean(poly_add(original,candidate),n)
                assert not residual
                assert poly_add(*(poly_mul(b,u) for b,u in zip(B,multipliers))) == poly_add(original,candidate)
                new.append(candidate)
                scalars.append(f8mul(co,next(x for x in compressed[0][0] if x)))
                corrections.append(multipliers)
            # Origins times the shared scalar-removed affine demand rows sum to one.
            linear=[poly_mul(g,{zero:next(i for i in range(1,8) if f8mul(i,t)==1)})
                    for g,t in zip(new,scalars)]
            assert poly_add(*(poly_add(one,l) for l in linear)) == one
            raw=reduce(poly_mul,old,one)
            coeff=[{} for _ in range(n)]
            for j,local in enumerate(corrections):
                out=reduce(poly_mul,new[:j]+old[j+1:],one)
                for i in range(n):
                    coeff[i]=poly_add(coeff[i],poly_mul(out,local[i]))
            for j,l in enumerate(linear):
                out=reduce(poly_mul,linear[:j]+linear[j+1:],{zero:f8prod(scalars)})
                for i in range(n):
                    if unit(i,n) in l:
                        coeff[i]=poly_add(coeff[i],out)
            assert poly_add(*(poly_mul(b,u) for b,u in zip(B,coeff)))==raw
            cases+=1
    return cases


def f8rank(matrix):
    pivots={}
    for raw in matrix:
        row=list(raw)
        while any(row):
            j=next(i for i,x in enumerate(row) if x)
            if j not in pivots:
                inv=next(a for a in range(1,8) if f8mul(row[j],a)==1)
                pivots[j]=[f8mul(inv,x) for x in row]
                break
            row=[u^f8mul(row[j],v) for u,v in zip(row,pivots[j])]
    return len(pivots)


def matching_lower(edges,left,n):
    left=set(left)
    crossing=[(i,j) for i,j in edges if (i in left)!=(j in left)]
    chosen=[]
    adjacent={frozenset(e) for e in edges}
    for i,j in crossing:
        if all(v!=w and frozenset((v,w)) not in adjacent for v in (i,j) for e in chosen for w in e):
            chosen.append((i,j))
    return len(chosen)


def cut_tests():
    probes=0
    minimum=100
    for n,edges in [(6,list(combinations(range(6),2))),
                    (8,[(i,j) for i in range(8) for j in range(i+1,8) if (i^j).bit_count()==1]),
                    (10,[(i,j) for i in range(10) for j in range(i+1,10)
                         if (j-i)%10 in (1,5,9)])]:
        forms=[clause(n, [(i,1),(j,1)]) for i,j in edges]
        # At z=0, the other two guard clauses have coefficients 1+ωx₀ and 1+ω(1+x₀).
        weights=[f8prod([1 ^ (2 if x&1 else 0),1 ^ (0 if x&1 else 2)]+
                        [bit_value(f,x) for f in forms]) for x in range(1<<n)]
        for left in combinations(range(n),n//2):
            if left[0] != 0:
                continue
            right=sorted(set(range(n))-set(left))
            lx=[sum(((w>>j)&1)<<i for j,i in enumerate(left)) for w in range(1<<len(left))]
            rx=[sum(((w>>j)&1)<<i for j,i in enumerate(right)) for w in range(1<<len(right))]
            rank=f8rank([[weights[a|b] for b in rx] for a in lx])
            assert rank>=2**matching_lower(edges,left,n)
            minimum=min(minimum,rank)
            probes+=1
    return probes,minimum


def coefficient_tests():
    # Multilinear F2 coefficients by Boolean Möbius transform, with a deterministic
    # auxiliary chain recording successive XORs of the edge indicators.
    counts=Counter()
    for n in (2,3):
        edge=list(permutations(range(n),2))
        h=len(edge)
        words=[]
        for p in permutations(range(1,n)):
            cycle=(0,)+p
            chosen={(cycle[i],cycle[(i+1)%n]) for i in range(n)}
            words.append(sum((e in chosen)<<j for j,e in enumerate(edge)))
        accepted=set(words)
        aux=2
        raw=[int((x&((1<<h)-1)) in accepted and
                 (x>>h)==(((x&3).bit_count()%2) | ((((x&3).bit_count()+(x>>2&1))%2)<<1)))
             for x in range(1<<(h+aux))]
        for i in range(h+aux):
            for mask in range(1<<(h+aux)):
                if mask>>i&1:
                    raw[mask]^=raw[mask^(1<<i)]
        lo={mask for mask in range(1<<h) if mask.bit_count()==n and raw[((1<<aux)-1)<<h|mask]}
        assert lo==accepted
        counts['hc_monomials']+=len(lo)
    for word in product(range(2),repeat=3):
        bad=[u for u in product(range(2),repeat=3) if sum(u)!=1]
        value=reduce(lambda a,b:a*b,(sum(i!=j for i,j in zip(u,word)) for u in bad),1)
        assert value==(6 if sum(word)==1 else 0)
        counts['rational_words']+=1
    return dict(counts)


def formal_retraction():
    # An aperiodic five-offset ternary list forces a parity equation. The other
    # group's two nonparallel factors persist after restricting to that plane.
    n=3
    zero=(0,)*n
    one={zero:1}
    xs=[{unit(i,n):1} for i in range(n)]
    B=[poly_add(poly_mul(x,x),x) for x in xs]
    checks=0
    for rhs in (0,1):
        for excluded in product(range(2),repeat=3):
            if sum(excluded)%2 != rhs:
                continue
            forms=parity(n,[0,1,2],rhs)+[clause(n,zip(range(3),excluded))]
            forms.extend([((1,3,2),4),((0,1,7),3)])
            demands=hull_demands(forms)
            mask,b=next((mask,b) for mask,b in demands if mask==7)
            assert rhs==b
            origin,directions=solve_rows([(mask,b)],n)
            raw=[poly(form) for form in forms]
            shifted=[poly(restricted(form,origin,directions)) for form in forms]
            e=poly((tuple((mask>>j)&1 for j in range(n)),b))
            p=poly_add(one,e)
            H=reduce(poly_mul,raw,one)
            hp=reduce(poly_mul,shifted,one)
            # H*e ideal coefficients from the local parallel block only.
            local=reduce(poly_mul,raw[:5],e)
            residue,u=reduce_boolean(local,n)
            assert not residue
            outside=reduce(poly_mul,raw[5:],one)
            u=[poly_mul(outside,coeff) for coeff in u]
            # H-H' telescopes. A single-coordinate retraction x_j <- x_j+e
            # changes each affine factor by exactly its j coefficient times e.
            toggled=next(j for j in range(n) if directions[j]==0)
            q={}
            for j,form in enumerate(forms):
                mul_out=reduce(poly_mul,shifted[:j]+raw[j+1:],one)
                q=poly_add(q,poly_mul({zero:form[0][toggled]},mul_out))
            assert poly_add(H,hp)==poly_mul(e,q)
            u=[poly_add(c,q) if mask>>i&1 else c for i,c in enumerate(u)]
            assert poly_add(H,poly_mul(p,hp))==poly_add(*(poly_mul(a,v) for a,v in zip(B,u)))
            checks+=1
    return checks


def all_offset_sets():
    n=3
    one={(0,)*n:1}
    xs=[{unit(i,n):1} for i in range(n)]
    B=[poly_add(poly_mul(x,x),x) for x in xs]
    for mask in range(256):
        forms=[((1,2,4),b) for b in range(8) if mask>>b & 1]
        compressed,dup,s=periods(forms)
        assert not dup and s==1
        H=reduce(poly_mul,map(poly,forms),one)
        hp=reduce(poly_mul,map(poly,compressed),one)
        residue,u=reduce_boolean(poly_add(H,hp),n)
        assert not residue and poly_add(H,hp)==poly_add(*(poly_mul(b,c) for b,c in zip(B,u)))
    return 256


if __name__=='__main__':
    print('period grouping and rank-one proof-search decision checks',solve_tests())
    print('raw formal coset and inconsistency side-certificate replays',raw_formal_cycles())
    print('balanced graph cuts and minimum observed matrix rank',cut_tests())
    print('normalized coefficient projection and exact rational factor',coefficient_tests())

    print('formal nonperiodic hull and retraction identities',formal_retraction())

    print('formal offset-set compression checks',all_offset_sets())
