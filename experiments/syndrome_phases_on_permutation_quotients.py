"""Exact controls for permutation-quotient phases, fibers and static certificates."""

from collections import defaultdict, deque
from itertools import combinations, product
from random import Random


def bit(x, i):
    return (x >> i) & 1


def dot(x, y):
    return (x & y).bit_count() % 2


def span(rows):
    out = {0}
    for row in rows:
        out |= {x ^ row for x in out}
    return out


def block_parity(x, n):
    return sum(((x >> (4*i) & 15).bit_count() % 2) << i for i in range(n))


def whole(c, n):
    return sum(15 << (4*i) for i in range(n) if bit(c, i))


def e2(word):
    size = word.bit_count()
    return size*(size-1)//2 % 2


def gauge_phase(x, n, a, coeff):
    return dot(x, a) ^ (sum(e2(x >> (4*i) & 15) for i in range(n) if bit(coeff, i)) % 2)


def solve_fibers(qspace, code, n, a):
    coeffs = {}
    for q in qspace:
        coeffs[q] = next((u for u in range(1 << n) if not (u & ~q) and
                          all(dot(u, c) == dot(a, whole(c, n)) for c in code)), None)
        obstruction = any(not (q & c) and dot(a, whole(c,n)) for c in code)
        assert obstruction == (coeffs[q] is None)
    return coeffs


def check_orbits(qspace, code, n, a):
    shifts = [whole(c, n) for c in code]

    def canonical(x):
        return min(x ^ h for h in shifts)

    coeffs = solve_fibers(qspace, code, n, a)
    by_fiber = defaultdict(set)
    for x in range(1 << (4*n)):
        q = block_parity(x, n)
        if q in qspace:
            base = canonical(x)
            by_fiber[q].add(base)
            if coeffs[q] is not None:
                assert gauge_phase(x,n,a,coeffs[q]) == gauge_phase(base,n,a,coeffs[q])

    edges_checked = 0
    for q, words in by_fiber.items():
        height = {}
        consistent = True
        for start in words:
            if start in height:
                continue
            queue = deque([start])
            height[start] = 0
            while queue:
                x = queue.popleft()
                for i in range(n):
                    for j in range(3):
                        mask = 3 << (4*i+j)
                        if not dot(x, mask):
                            continue
                        target = canonical(x ^ mask)
                        charge = dot(a, mask)
                        if coeffs[q] is not None:
                            assert gauge_phase(x,n,a,coeffs[q]) ^ gauge_phase(target,n,a,coeffs[q]) == charge
                        trial = height[x] ^ charge
                        if target in height:
                            consistent &= trial == height[target]
                        else:
                            height[target] = trial
                            queue.append(target)
                        edges_checked += 1
        assert consistent == (coeffs[q] is not None)
    return edges_checked, sum(v is None for v in coeffs.values()), len(coeffs)


def raw_swaps(n, edges):
    # Construct the two tree gauges and the component quadratic, or reject.
    by_site = defaultdict(list)
    for u,v,c,z in edges:
        by_site[u].append((v,c,z))
        by_site[v].append((u,c,z))
    comps, c_gauge, v_gauge = [], 0, 0
    visited = set()
    for root in range(n):
        if root in visited:
            continue
        comp = 0
        queue = deque([root])
        visited.add(root)
        while queue:
            u = queue.popleft()
            comp |= 1 << u
            for v,c,z in by_site[u]:
                if v in visited:
                    continue
                visited.add(v)
                queue.append(v)
                c_gauge |= (c ^ bit(c_gauge,u)) << v
                v_gauge |= (z ^ bit(v_gauge,u)) << v
        comps.append(comp)
    quad = []
    for comp in comps:
        charges = set()
        for u,v,c,z in edges:
            if not bit(comp,u):
                continue
            mask = (1 << u) | (1 << v)
            if c ^ dot(mask,c_gauge):
                charges.add(z ^ dot(mask,v_gauge))
            elif z ^ dot(mask,v_gauge):
                return None
        if len(charges) > 1:
            return None
        if charges == {1}:
            quad.append(comp)
    return lambda x: dot(x,v_gauge) ^ (sum(e2((x^c_gauge) & comp) for comp in quad) % 2)


def full_cube():
    rng = Random(30037)
    accepted = 0
    for _ in range(150):
        n = rng.randrange(3,7)
        edges = [(*rng.sample(range(n),2), rng.randrange(2), rng.randrange(2))
                 for _ in range(rng.randrange(3,13))]
        result = raw_swaps(n, edges)
        heights, consistent = {}, True
        for base in range(1 << n):
            if base in heights:
                continue
            heights[base] = 0
            queue = deque([base])
            while queue:
                x = queue.popleft()
                for u,v,c,z in edges:
                    mask = (1 << u) | (1 << v)
                    if not (dot(x,mask) ^ c):
                        continue
                    target = x ^ mask
                    if result:
                        assert result(x) ^ result(target) == z
                    trial = heights[x] ^ z
                    if target not in heights:
                        heights[target] = trial
                        queue.append(target)
                    else:
                        consistent &= trial == heights[target]
        assert (result is not None) == consistent
        accepted += consistent
    return 150, accepted


def quotient():
    rng = Random(7043)
    cases = issues = fibers = edges = 0
    for n in (1,2,3):
        for _ in range(15 if n != 3 else 6):
            offset = rng.randrange(1 << n)
            qspace = {offset ^ x for x in span(rng.choices(range(1 << n), k=rng.randrange(n+1)))}
            code = span(rng.choices(range(1 << n), k=rng.randrange(n+1)))
            a = rng.randrange(1 << (4*n))
            size, bad, count = check_orbits(qspace, code, n, a)
            cases += 1
            edges += size
            issues += bad
            fibers += count
    return cases, fibers, issues, edges


def cnf_transfer():
    # F consists of the four clauses forbidding the four bit pairs. Their
    # violation indicators sum to one, an exact degree-two static certificate.
    rng = Random(87086)
    clauses = list(product(range(2), repeat=2))
    checked = 0
    for y in range(4):
        q = [int(bit(y,j) == pattern[j]) for pattern in clauses for j in range(2)]
        violations = [q[2*j] * q[2*j+1] for j in range(4)]
        assert sum(violations) == 1
        choice = [v for j in range(4) for v in (1 ^ q[2*j], q[2*j])]
        assert all((choice[2*j]+choice[2*j+1])%2 == 1 for j in range(4))
        a = 1 | (1 << 4)
        coeff = 3 << (2*violations.index(1))
        h = whole(sum(v << j for j,v in enumerate(choice)), 8)
        canonical = sum((1 + 2*(1^v)) << (4*j) for j,v in enumerate(q))
        permuted = canonical ^ h
        for j, v in enumerate(choice):
            if v:
                cell = (permuted >> (4*j)) & 15
                swapped = ((cell & 3) << 2) | (cell >> 2)
                permuted ^= (swapped ^ cell) << (4*j)
        expected_delta = sum(10 << (4*(2*j+1)) for j,v in enumerate(violations) if v)
        assert canonical ^ permuted == expected_delta
        symmetric = lambda x: gauge_phase(x,8,0,coeff)
        assert symmetric(canonical) ^ symmetric(permuted) == 1
        for _ in range(100):
            x = 0
            for j,v in enumerate(q):
                cell = rng.randrange(8)
                cell |= (cell.bit_count()%2 ^ v) << 3
                x |= cell << (4*j)
            common = rng.randrange(2)
            c = 0
            for j in range(4):
                b = rng.randrange(2)
                c |= (b | ((b ^ common) << 1)) << (2*j)
            assert gauge_phase(x,8,a,coeff) == gauge_phase(x ^ whole(c,8),8,a,coeff)
            site = rng.randrange(8)*4 + rng.randrange(3)
            mask = 3 << site
            if dot(x,mask):
                assert gauge_phase(x,8,a,coeff) ^ gauge_phase(x^mask,8,a,coeff) == dot(a,mask)
            checked += 1
    return checked


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length()-1
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def ternary_spans():
    checked = 0
    rng = Random(197)
    for m in (5, 6, 8, 17):
        pairs = sorted({tuple(sorted((i,(i+d) % m))) for i in range(m) for d in (1,2)})
        stars = [[k for k, pair in enumerate(pairs) if i in pair] for i in range(m)]
        sites = len(pairs)
        ternaries, outer, lefts = [], [], set()
        for star in stars:
            assert len(star) == 4
            for j in (1,2,3):
                first = (star[0],star[j])
                second = tuple(v for v in star if v not in first)
                lefts.add(sites)
                r1 = (1 << sites) | sum(1 << v for v in first)
                r3 = (1 << sites) | sum(1 << v for v in second)
                sites += 1
                lefts.add(sites)
                r2 = 7 << sites
                sites += 3
                outer.append((r1,r3))
                ternaries.extend([r1,r2,r3])
        # Spanning rows for an illustrative n-dimensional invariant space.
        n = m // 2
        for _ in range(n):
            lefts.add(sites)
            ternaries.append(7 << sites)
            sites += 3
        left_mask = sum(1 << i for i in lefts)
        assert all(row.bit_count() == 3 and (row & left_mask).bit_count() == 1 for row in ternaries)
        assert all((a & b).bit_count() <= 1 for a,b in combinations(ternaries,2))
        assert max(sum(bit(row,i) for row in ternaries) for i in range(sites)) == 6
        assert rank(ternaries) == 9*m-(2*m+1)+n
        for _ in range(100):
            common = rng.randrange(2)
            parities = [common] * m
            if rng.randrange(2):
                parities[0] ^= 1
            total = 0
            for j, parity in enumerate(parities):
                a, b = rng.randrange(2), rng.randrange(2)
                for k,c in enumerate((a,b,parity ^ a ^ b)):
                    if c:
                        r1,r3 = outer[3*j+k]
                        total ^= r1 ^ r3
            assert (total == 0) == (len(set(parities)) == 1)
            checked += 1
    return checked


if __name__ == "__main__":
    print("Full-cube signed-swap groups and feasible groups:", *full_cube())
    print("Quotients, parity fibers, obstructed fibers and active edges:", *quotient())
    print("CNF phase, representative, and certificate controls:", cnf_transfer())
    print("Native ternary relation controls:", ternary_spans())
