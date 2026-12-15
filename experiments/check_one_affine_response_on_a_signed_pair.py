"""End-to-end controls for a restricted affine proposal and for a leaking one."""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from check_rank_timing_on_two_signed_products import formula
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_activation_body_for_all_hashes_and_parity_masks import HashBody
from recovering_a_witness_from_an_unsigned_public_duration import answer, ok, parity
from separating_two_public_words_by_one_affine_response import (
    attempt, conditional, direction, make_pair, one_mode, support)


def propose(size, rows, rng):
    """Propagate singletons on groups of clauses with the same three names.

    Return a parity of the first unresolved coordinate with a random
    affine function on fixed coordinates among the first three. No promise on general formulas.
    """
    groups = {}
    for row in rows:
        i,j,k = [1 << (abs(v)-1) for v in row]
        mask = i|j|k
        if mask not in groups:
            groups[mask] = {0,i,j,k,i|j,i|k,j|k,mask}
        groups[mask].discard(sum(1 << (-v-1) for v in row if v < 0))
    fixed = value = 0
    while True:
        old = fixed
        for mask, g in groups.items():
            either = 0
            both = mask
            for v in g:
                if (v ^ value) & fixed & mask == 0:
                    either |= v
                    both &= v
            if both & ~either:
                return lambda _: 0
            value |= both
            fixed |= (mask ^ either) | both
        if old == fixed:
            break
    first = ((fixed+1) & ~fixed) & ((1 << size)-1)
    coeff = (fixed & 7 & rng.getrandbits(size)) | first
    offset = rng.getrandbits(1)
    return lambda y: parity(coeff & y) ^ offset


def adjusted(a,b):
    return b ^ (a == b)


def dots(x, a):
    return sum(parity((1+2*x)&r) << i for i,r in enumerate(a))


def full_axis():
    rng = Random(77712)
    counts = Counter()
    f = formula([5])
    for rows in product(range(16),repeat=4):
        a,b = rows[:2],rows[2:]
        s = make_pair(3,f,a,b)
        test = propose(s.size,s.rows,rng)
        i,j = dots(5,a),dots(5,b)
        u,v = i,adjusted(i,j)
        c = direction(s,test)
        assert c == (1 if (u^v)&1 else 2)
        x,y = s.extend(5,u),s.extend(5,v)
        assert ok(s.rows,x) and ok(s.rows,y)
        assert x ^ y == s.dummy(u^v) and test(x) != test(y)
        assert test(x)^test(y) == test(s.dummy(u))^test(s.dummy(v))
        counts[c] += 1
        counts[-c] += (-1)**parity(c & (i ^ j))
    assert counts == Counter({1:49152,2:16384,-1:-16384,-2:-16384})
    print("all 16^4 masks, derivative counts and raw signed sums",counts)
    for c,r in product(range(1,4),range(16)):
        a,b = conditional(3,2,c,r,rng)
        h = 0
        for i in support(c):
            h ^= a[i]^b[i]
        assert h == r
    for c in (1,2):
        assert one_mode(3,f,2,c,propose,Fraction(1,4),rng) == 5


def clauses_and_leaks():
    rng = Random(44012)
    f = formula([5])
    results = Counter()
    # A,B share this evaluation only in the physical pilot below.
    # Here choose every pair of dot products at the hidden input.
    for k in range(1,6):
        shared = [rng.randrange(8)*2 for _ in range(k)]
        assert all(y%2==0 for y in shared)
        def targets(a):
            d = dots(5,shared)^a
            return [h^((d >> i)&1) for i,h in enumerate(shared)]
        for a,b in product(range(1 << k),repeat=2):
            s = make_pair(3,f,targets(a),targets(b))
            assert all(len(row)==len({abs(j) for j in row})==3 for row in s.rows)
            t = adjusted(a,b)
            w,z = (s.extend(5,y) for y in (a,t))
            hits = {j for j in range(1 << k) if ok(s.rows,s.extend(5,j))}
            assert hits == {a,t}
            assert not any(ok(s.rows,s.extend(x,0)) for x in range(8) if x!=5)
            # The one-bit selector on the pilot is evaluated from clauses only.
            retain = propose(s.size,s.rows,rng)
            assert retain(w) != retain(z)
            assert retain(w)^retain(z)==retain(s.dummy(a))^retain(s.dummy(t))
            results[k,"tests"] += 1 << k
            if k >= 2:
                # Selecting the first two bits of a is a system of two
                # affine rows. The dummy procedure cannot use that target.
                two = lambda u: all(((u >> 3+j) ^ (u >> (s.left[j]-1)))&1 == 0
                                    for j in range(2))
                quad = lambda u: (
                    (u >> 3) ^ ((u >> 4)&(1^(u >> (s.left[0]-1))
                                             ^(u >> (s.right[0]-1)))))&1
                for rule,name in ((two,"two"),(quad,"quad")):
                    results[k,name] += rule(w)^rule(z)
                    results[k,name+"-dummy"] += rule(s.dummy(a))^rule(s.dummy(t))
        if k >= 2:
            total = 4**k
            assert results[k,"two"] == results[k,"quad"] == 3*total//4+2**k
            assert results[k,"two-dummy"] == 3*total//8+(1 << (k-1))
            assert results[k,"quad-dummy"] == total//2+2**k
    print("actual and dummy cuts",sorted(results.items()))


def signed():
    """Blindly infer one derivative coefficient and restore the actual polarity."""
    rng = Random(5311)
    p = HashBody(3,formula([0,5]))
    stats = Counter()
    def find(n,cs):
        assert n==3
        return one_mode(n,cs,2,1,propose,Fraction(1,4),rng)
    for r,z in product([2,3,1,0],range(2)):
        h = p.history(1,4,[r]+[0]*(p.q-2),2,z)
        y,x = answer(3,public_rows(p,None,h),find,rng)
        if r == 1:
            assert x is None
        elif r == 0:
            assert x in [None,0,5]
        else:
            assert x==(0 if r==2 else 5)
            assert y == z^(x&1)
        stats[r,y,x] += 1
    print("both polarities, also dead and flexible",p.n,list(stats.items()))
    f = formula([0,5])
    live = 0
    rng = Random(781124)
    for _ in range(24):
        x = attempt(3,f,lambda _:(2,Fraction(1,4)),propose,rng)
        assert x is None or ok(f,x)
        live += x is not None
    assert live > 0
    print("fresh isolation controls",live)


def mixed_gates():
    """Affine on the full layout is stronger even on a single legal history."""
    f = formula([5])
    totals = Counter()
    for a,b in product(range(4),repeat=2):
        # Keep all pure tag positions fixed, cross-products present physically.
        def data(u):
            return (2^1^(u&1),4^(u>>1))
        s = make_pair(3,f,data(a),data(b))
        assert s.size == 16
        p = HashBody(s.size,s.rows)
        t0,t1 = p.old[3:5]
        first, other = [p.old[j-1] for j in (s.left[0],s.right[0])]
        ports = {}
        for j,op in enumerate(p.ops,p.mark+1):
            if op in (("and",t1,first),("and",t1,other)):
                ports[op[-1]] = j
        assert len(ports)==2
        for mark in range(2):
            # Nontrivial first active row on x and nonzero terminal mask.
            h = p.history(1,4,[3]+[0]*(p.q-2),2,1^mark)
            arms = public_rows(p,None,h)
            vals = []
            for tag in (a,adjusted(a,b)):
                w = s.extend(5,tag)
                assert ok(s.rows,w)
                y = p.complete(h,mark,[w])
                assert verify(p,h,mark,arms[mark],y)
                vals.append(sum(y[j-1] for j in [t0,t1,*ports.values()])%2)
            totals[mark] += vals[0]^vals[1]
    assert totals == Counter({0:16,1:16})
    print("expanded layout",p.names,p.n,len(p.base),totals)


if __name__ == "__main__":
    clauses_and_leaks()
    signed()
    full_axis()
    mixed_gates()
