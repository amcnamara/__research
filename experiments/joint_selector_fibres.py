"""Exact global translations between raw selector slices, and their limitations."""

from collections import Counter
from itertools import combinations, product
from random import Random

from dense_affine_conditioning import full
from rank_one_intertwiner_groups import basis


def bits(m):
    while m:
        v = m & -m
        yield v
        m ^= v


def subs(m):
    s = m
    while True:
        yield s
        if not s:
            break
        s = (s-1) & m


def cost(rows, word):
    return sum(all((word >> (abs(l)-1) & 1) == int(l < 0) for l in row) for row in rows)


def packet(sites, accepts):
    return [tuple((-v if b else v) for v,b in zip(sites,x))
            for x in product((0,1),repeat=len(sites)) if not accepts(*x)]


def nae(a,b,c):
    return [(a,b,c),(-a,-b,-c)]


def eight_coefficients(rows, fixed=0, value=0):
    out = Counter()
    for row in rows:
        residual = []
        for l in row:
            v = 1 << (abs(l)-1)
            if fixed & v:
                if bool(value & v) == (l > 0):
                    break
            else:
                residual.append(l)
        else:
            scope = sum(1 << (abs(l)-1) for l in residual)
            neg = sum(1 << (-l-1) for l in residual if l < 0)
            for s in subs(scope):
                out[s] += (8 >> len(residual)) * (-1)**((s & neg).bit_count())
    return out


def certified_shift(n, block, source, target, charge):
    free = ((1 << n)-1) ^ block
    mean = 8*charge+source[0]-target[0]
    if mean < 0:
        return None
    supports = (source.keys() | target.keys())-{0}
    active_limit = min(free.bit_count(), 6*mean)
    # It suffices to try sets of maximum allowed size: an actual smaller
    # active set is contained in one such J, and its unused signs are free.
    for indices in combinations(bits(free),active_limit):
        active = sum(indices)
        chart = full(n)
        for i in bits(block):
            chart = chart.pin(i,0)
        interior = []
        for s in supports:
            if not s & ~active:
                interior.append(s)
            elif abs(source[s]) != abs(target[s]):
                chart = None
                break
            elif source[s]:
                chart = chart.pin(s,int(source[s] != target[s]))
                if chart is None:
                    break
        if chart is None:
            continue
        for t in subs(active):
            defect = {s:source[s]-target[s]*(-1)**((s&t).bit_count()) for s in interior}
            if any(mean+sum(c*(-1)**((z&s).bit_count()) for s,c in defect.items()) < 0 for z in subs(active)):
                continue
            candidate = chart
            for i in bits(active):
                candidate = candidate.pin(i,int(bool(t&i)))
                if candidate is None:
                    break
            if candidate is not None:
                return candidate.offset
    return None


def verify_block(n, rows, block):
    free = ((1 << n)-1)^block
    words = list(subs(free))
    vals = {a:{z:cost(rows,a | z) for z in words} for a in subs(block)}
    coeffs = {a:eight_coefficients(rows,block,a) for a in vals}
    charges = {}
    for a,b in product(vals,repeat=2):
        brute = min(max(0,max(vals[b][z^t]-vals[a][z] for z in words)) for t in words)
        if brute:
            assert certified_shift(n,block,coeffs[a],coeffs[b],brute-1) is None
        found = certified_shift(n,block,coeffs[a],coeffs[b],brute)
        assert found is not None and all(vals[b][z^found] <= vals[a][z]+brute for z in words)
        charges[a,b] = brute
    for a,b,c in product(vals,repeat=3):
        assert charges[a,c] <= charges[a,b]+charges[b,c]
    # In the transitive zero relation a sink's reachable set is exactly its
    # equivalence class. Compare the resulting count to every literal cover.
    reach = {a:frozenset(b for b in vals if charges[a,b] == 0) for a in vals}
    sinks = {bs for bs in reach.values() if all(reach[b] == bs for b in bs)}
    minimum = min(k for k in range(1,len(vals)+1) if any(
        all(not set(cover).isdisjoint(bs) for bs in reach.values()) for cover in combinations(vals,k)))
    assert minimum == len(sinks)
    return len(charges),minimum


def unrestricted_checks():
    rng = Random(2121)
    scanned = 0
    sinks = set()
    for trial in range(40):
        n = 5
        rows = [tuple(v*rng.choice((-1,1)) for v in rng.sample(range(1,n+1),3)) for _ in range(9)]
        block = 1 if trial%3 == 0 else 3
        k,c = verify_block(n,rows,block)
        scanned += k
        sinks.add(c)
    # A successful shift whose cost on nonincident clauses MUST change.
    # Two padded unaries prefer u=v=1; E(x,u,v) plus x*u charge the near rows.
    far = [(v,d,e) for v in (2,3) for d in (4,-4) for e in (5,-5)]
    near = packet((1,2,3),lambda a,b,c:a+b+c==1) + [(-1,-2,4),(-1,-2,-4)]
    rows = far+near
    assert len(set(rows)) == len(rows)
    src,dst = [eight_coefficients(rows,1,v) for v in (1,0)]
    shift = certified_shift(5,1,src,dst,0)
    assert shift is not None
    for t in subs(30):
        if all(cost(rows,z^t) <= cost(rows,z|1) for z in subs(30)):
            assert any(cost(far,z^t) != cost(far,z) for z in subs(30))
    return scanned,sorted(sinks)


def scratch_control():
    # Sites: x, pinned zero anchor, a shared boundary bit, four scratch
    # primaries, and a private NAE edge bit per edge. Two marks are nonadjacent.
    graph = ((0,1),(1,2),(2,3),(3,0),(1,3))
    rows = [(-2,)]
    for mark, boundary in ((4,2),(6,3)):
        rows += packet((1,mark,boundary),lambda a,u,v:a+u+v==1)
    for j,(u,v) in enumerate(graph):
        rows.extend(nae(4+u,4+v,8+j))
    n = 7+len(graph)
    free = ((1 << n)-1)^1
    costs = [cost(rows,x) for x in range(1 << n)]
    scratch = free & ~7
    assert all(costs[z^scratch] <= costs[z|1] for z in subs(free))
    required = [z for z in subs(free) if not costs[z|1]]
    assert required
    true_preserving = [t for t in subs(free) if all(not costs[z^t] for z in required)]
    assert all(t & scratch == scratch for t in true_preserving)
    # Both possible nonanchor boundary values lift on the pinned, exact word.
    for z in (0,4):
        assert any(costs[x] == 0 and (x & 7) == z for x in range(1 << n))
    return len(costs),min(t.bit_count() for t in true_preserving)


def complete_control():
    nold = 3
    checked = covers = 0
    for nclauses in (1,4):
        old = []
        for a,b,c in ((1,2,3),(1,2,-3),(1,-2,3),(1,-2,-3))[:nclauses]:
            old += nae(a,b,c)
        # Append q, three path edge sites; total seven physical variables.
        q = 4
        rows = old+packet((1,2,q),lambda a,b,q:(a^b)==q)
        for i in range(1,4):
            rows.extend(nae(i,i+1,4+i))
        n = 7
        costs = [cost(rows,x) for x in range(1 << n)]
        for z in range(1 << nold):
            assert min(costs[z | y << nold] for y in range(1 << (n-nold))) == cost(old,z)
        spectrum = eight_coefficients(rows)
        assert all(spectrum[1 << i] == 0 for i in range(n))
        assert len(basis(s for s,c in spectrum.items() if s and c)) == n
        for i in range(n):
            pivot = 1 << i
            free = ((1 << n)-1)^pivot
            for a,b in ((0,pivot),(pivot,0)):
                src,dst = [eight_coefficients(rows,pivot,v) for v in (a,b)]
                assert src[0] == dst[0] and certified_shift(n,pivot,src,dst,0) is None
                assert all(any(costs[b | (z^t)] > costs[a | z] for z in subs(free)) for t in subs(free))
                checked += 1
        # Close the path, preserving a connected tree when any one auxiliary
        # is removed. The two low-mean orientations cannot cover each other.
        cycle = rows + nae(4,1,8)
        n = 8
        cycle_costs = [cost(cycle,x) for x in range(1 << n)]
        for u,p in ((1,5),(2,6),(3,7),(4,8)):
            ubit,pbit = 1 << (u-1),1 << (p-1)
            mask = ubit | pbit
            free = ((1 << n)-1)^mask
            for a in subs(mask):
                b = ubit if a & ubit else pbit
                assert all(cycle_costs[b|z] <= cycle_costs[a|z] for z in subs(free))
            good_means = [sum(cycle_costs[z|a] for z in subs(free)) for a in (ubit,pbit)]
            assert good_means[0] == good_means[1]
            assert all(sum(cycle_costs[z|a] for z in subs(free)) > good_means[0] for a in (0,mask))
            for a,b in ((ubit,pbit),(pbit,ubit)):
                assert all(any(cycle_costs[(z^t)|b] > cycle_costs[z|a] for z in subs(free)) for t in subs(free))
            covers += 1
        for z in range(1 << nold):
            q = ((z ^ (z >> 1)) & 1) << 3
            primaries = z | q
            word = primaries | ((primaries ^ 15) << 4)
            assert cycle_costs[word] == cost(old,z)
    return checked,covers


if __name__ == "__main__":
    pairs,sizes = unrestricted_checks()
    words,support = scratch_control()
    print(f"{pairs} ordered orientations: certified charges equal brute minima; sink cover sizes {sizes}.")
    print(f"All {words} nonlinear scratch words pass the repair; every true-preserving shift flips ≥{support} sites.")
    single,covers = complete_control()
    print(f"{single} pivot directions ruled out on signed-NAE YES/NO images, including every global shift.")
    print(f"{covers} optimal two-orientation covers confirmed on the cycle extension.")
