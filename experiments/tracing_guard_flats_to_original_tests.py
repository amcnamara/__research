"""Native partial conflicts and exact cover certificates on dense probe fibers."""

from collections import Counter
from itertools import combinations, product

from compressing_native_right_extension_messages import reduce_equations
from refuting_one_random_guard_bucket import forward, transpose


def raw_support(blocks, partial):
    n = 1 + max(max(b[2], b[3]) for b in blocks)
    for right in range(1 << n):
        if all((partial[i] == pole) + (((right >> u) & 1) ^ g) + (((right >> v) & 1) ^ h) != 2
               for i, pole, u, v, g, h in blocks if i in partial):
            return True
    return False


def triangle(scope, bad):
    # The edge along the triangle flips the unsigned right bit if and only
    # if this source literal is false. Every satisfied disjunction extends.
    return [(g, bad >> j & 1, j, (j+1) % 3, 0, 1) for j,g in enumerate(scope)]


def physical_records():
    # Physical guard 3 is x0+x1, guard 4 is a fresh tag = x0+x1+x2.
    # Guard 5 is a canonical zero. Each component uses its own right sites.
    maps = (1, 2, 4, 3, 7, 0)
    canonical = [forward(maps, x) for x in range(8)]
    old = [(0, 1, 0, 1, 0, 0), (0, 1, 0, 1, 0, 1)]
    pieces = [('layer', old)]
    for x in range(8):
        left, y = x & 1, x >> 1
        if any((left == p) + (((y >> u) & 1) ^ g) + (((y >> v) & 1) ^ h) == 2
               for _,p,u,v,g,h in old):
            pieces.append(('corner', triangle((0,1,2), x)))
    for scope in [(0,1,3), (3,2,4)]:
        pieces.extend(('wire', triangle(scope, x)) for x in (1,2,4,7))
    # Constant and copy controls are a reduced finite wiring calibration.
    pieces.append(('wire', [(5,1,0,1,0,0), (5,1,1,2,0,0), (5,1,2,0,0,1)]))
    # Equality rings at the two controlled sites and their two translation
    # poles; both constants can be chosen on every legitimate guard value.
    pieces.append(('wire', [(5,0,0,1,0,0), (5,0,2,3,0,0),
                            (1,0,0,2,0,0), (1,1,1,3,0,1)]))
    result = Counter()
    for b in (0,1):
        free = (0,1,2,3,5)
        for pattern in product((-1,0,1), repeat=len(free)):
            chosen = {g:x for g,x in zip(free, pattern) if x != -1}
            with_tag = {**chosen, 4:b}
            unsat = [(kind, rows) for kind, rows in pieces if not raw_support(rows, with_tag)]
            if not unsat:
                continue
            if any(any(not raw_support(rows, {i:t for i,t in with_tag.items() if i != j})
                       for _,rows in pieces) for j in chosen):
                continue
            flat = {x for x,y in enumerate(canonical)
                    if all(((y >> i) & 1) == t for i,t in with_tag.items())}
            if not flat:
                result['wiring-empty'] += 1
                continue
            for kind, rows in unsat:
                assert kind in {'corner', 'layer'} and 4 not in {r[0] for r in rows}
                assert not raw_support(rows, chosen)
                assert chosen.keys() <= {r[0] for r in rows}
                assert all(i < 3 for i in chosen)
                global_hole = {x for x in range(8) if all(x >> i & 1 == t for i,t in chosen.items())}
                assert flat == {x for x in global_hole if canonical[x] >> 4 & 1 == b}
                if kind == 'corner':
                    assert len(global_hole) == 1
                else:
                    assert chosen == {0:1} and len(global_hole) == 4
                result[kind] += 1
    assert all(result[k] for k in ('wiring-empty','corner','layer'))
    return result


def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            break
        s = (s-1) & mask


def char(mask, x):
    return (-1)**((mask & x).bit_count() % 2)


def restrict(mask, equations):
    sign = 1
    for row,rhs in equations:
        if mask & (1 << (row.bit_length()-1)):
            mask ^= row
            if rhs:
                sign *= -1
    return mask, sign


def indicator_poly(scope, corner):
    # Monomial masks in the squarefree Boolean ring over GF(2).
    terms = {0}
    for site in scope:
        v = 1 << site
        nxt = {m | v for m in terms}
        if not (corner & v):
            nxt ^= terms
        terms = nxt
    return terms


def xor_cover():
    n = 15
    pivot = 0b101001011101010
    r = [sum(1 << (i-1) for i in range(1,16) if i & (1 << j)) for j in range(3)]
    probes = [(r[0],r[1]), (r[1],r[2]), (r[0],r[2])]
    assert all(transpose(r,u).bit_count() == 8 for u in range(1,8))
    # Four checks imply the dense r0 parity; six further old left sites
    # occur in one check each. All rows have one left and two right sites.
    scopes = [(1,4*j,4*j+2) for j in range(4)]
    scopes += [(2*j+1,2*j,(2*j+2)%16) for j in range(1,7)]
    corners, linear = set(), []
    for scope in scopes:
        mask = sum(1 << j for j in scope)
        rhs = (pivot & mask).bit_count() % 2
        bad = [p for p in subsets(mask) if p.bit_count() % 2 != rhs]
        # Generate actual corners from two distinct signed raw blocks.
        generated = {p for p in subsets(mask) for shift in bad[:2] if (p ^ shift).bit_count() == 2}
        assert generated == set(bad)
        corners.update((mask,p) for p in generated)
        total = set()
        for p in generated:
            total ^= indicator_poly(scope,p)
        assert total == {1 << j for j in scope} | ({0} if rhs else set())
        linear.append((mask,rhs))
    words = {x for x in range(1 << n) if not any((x & s) == p for s,p in corners)}
    assert len(words) > 1 and pivot in words
    small = [sum(1 << i for i in c) for k in range(4) for c in combinations(range(n),k)]
    counts = Counter()
    for target in probes:
        for b in range(4):
            equations = reduce_equations((t,(b >> i) & 1) for i,t in enumerate(target))
            dual = {}
            for s in small:
                residue,phase = restrict(s,equations)
                assert residue not in dual
                dual[residue] = phase*char(s,pivot)
            assert dual[0] == 1 and all(abs(x) <= 1 for x in dual.values())
            eligible = [x for x in words if forward(target,x) == b]
            empty = reduce_equations(list(equations) + linear) is None
            assert empty == (not eligible)
            counts['covered' if empty else 'surviving'] += 1
            # Directly expand each origin indicator in actual quotient
            # characters. Omit the common positive Fourier normalization.
            for origin in [(), *probes]:
                for previous in range(1 << len(origin)):
                    for mask,corner in corners:
                        coeff = Counter()
                        for s in subsets(mask):
                            for u in range(1 << len(origin)):
                                freq = s ^ transpose(origin,u)
                                residue,phase = restrict(freq,equations)
                                coeff[residue] += phase*char(s,corner)*char(u,previous)
                        assert sum(c * dual.get(v,0) for v,c in coeff.items()) == 0
                        counts['flat duals'] += 1
    assert counts['covered'] and counts['surviving']
    return len(words), counts



def overlap_controls():
    comparisons = upper = 0
    for m in range(2, 10):
        # The complement represents the same character on the odd bucket
        # with opposite sign. Below m/2 the small physical representatives
        # never collide; check this on all individual corner-product supports
        # through the boundary in the two smallest nontrivial sizes.
        n = 3*m
        mask = (1 << n)-1
        if 3 <= m <= 5:
            supports = [7 << (3*j) for j in range(m)]
            dual = {}
            for order in range((m-1)//2+1):
                for group in combinations(supports,order):
                    for monomial in subsets(sum(group)):
                        rep = min(monomial, mask ^ monomial)
                        phase = 1 if rep == monomial else -1
                        assert dual.setdefault(rep,phase) == phase
                        comparisons += 1
            for order in range(1,(m-1)//2+1):
                for group in combinations(range(m),order):
                    sites = sum(supports[j] for j in group)
                    for values in product((1,2,4,7),repeat=order):
                        corner = sum(v << (3*j) for j,v in zip(group, values))
                        score = 0
                        for u in subsets(sites):
                            rep = min(u, mask ^ u)
                            score += char(u,corner) * (1 if rep == u else -1) * dual[rep]
                        assert score == 0
        # Formally expand both 1-products into signed intersections of
        # error indicators and evaluate the integer-coefficient polynomial.
        groups = [(1 << (m//2))-1, ((1 << m)-1) ^ ((1 << (m//2))-1)]
        coeff = {s: -((-2)**s.bit_count())//2 for g in groups for s in subsets(g) if s}
        assert max(s.bit_count() for s in coeff) == (m+1)//2
        for e in range(1 << m):
            if e.bit_count() % 2:
                assert sum(v for s,v in coeff.items() if e & s == s) == 1
                upper += 1
    return comparisons, upper


if __name__ == '__main__':
    local = physical_records()
    size, dense = xor_cover()
    print(f'Minimal physical conditional conflicts: {dict(local)}.')
    print(f'{size} original words; exact binary cover certified {dense["covered"]} empty '
          f'buckets and identified {dense["surviving"]} surviving buckets. '
          f'All {dense["flat duals"]:,} actual Walsh indicators annihilated.')
    lower, upper = overlap_controls()
    print(f'{lower:,} small-representative comparisons, {upper:,} odd-bucket errors for '
          'the exact signed-intersection order at 2 through 9 triples.')
