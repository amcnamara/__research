"""Exhaustive signed projections of the two Boolean Håstad–Khot predicates."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product


def guards(k, i, col, almost_disjoint):
    return ((-i-col) % k if almost_disjoint else i), col


def bit_columns(k, almost_disjoint):
    count = 1 << (4*k)
    all_words = (1 << count) - 1
    columns = []
    for bit in range(4*k):
        run = 1 << bit
        columns.append((((1 << run) - 1) << run) * (all_words // ((1 << (2*run))-1)))
    for i, col in product(range(k), repeat=2):
        j, l = guards(k, i, col, almost_disjoint)
        columns.append(columns[i] ^ columns[k+col] ^ (columns[2*k+j] & columns[3*k+l]))
    return all_words, columns


def data_quartets(k, almost_disjoint):
    deficient = {}
    for i, col in product(range(k), repeat=2):
        gate = 4*k+i*k+col
        j, l = guards(k, i, col, almost_disjoint)
        for guard in (2*k+j, 3*k+l):
            scope = tuple(sorted((i, k+col, gate, guard)))
            deficient[scope] = set()
            for a, b in product(range(2), repeat=2):
                entries = {i:a, k+col:b, gate:1^a^b, guard:0}
                deficient[scope].add(tuple(entries[v] for v in scope))
    return deficient


def witness_masks(all_words, columns, scope):
    masks = [all_words]
    for coordinate in scope:
        one = columns[coordinate]
        masks = [part for mask in masks for part in (mask & ~one, mask & one)]
    return masks


def all_quartets(k, almost_disjoint):
    all_words, columns = bit_columns(k, almost_disjoint)
    expected = data_quartets(k, almost_disjoint)
    graph = defaultdict(set)
    views = 0
    for size in range(1, 5):
        for scope in combinations(range(len(columns)), size):
            masks = witness_masks(all_words, columns, scope)
            missing = {bits for bits, mask in zip(product(range(2), repeat=size), masks)
                       if not mask}
            assert missing == expected.get(scope, set())
            views += len(masks)
            for pattern in missing:
                signed = tuple(zip(scope, pattern))
                for mate in (1, 2, 3):
                    a = (signed[0], signed[mate])
                    b = tuple(signed[p] for p in range(1,4) if p != mate)
                    graph[a].add(b)
                    graph[b].add(a)
    assert sum(map(len, graph.values())) == 48*k*k
    return graph, views


def distinct_names(*pairs):
    coords = [v for pair in pairs for v, _ in pair]
    return len(coords) == len(set(coords))


def star_capacity(k, graph):
    fans = 0
    checks = 0
    for x, neighbors in graph.items():
        # Quotient the two signs of any given partner scope before subset search.
        scopes = sorted({tuple(v for v, _ in pair) for pair in neighbors})
        best = 0
        for r in range(1, len(scopes)+1):
            if any(len(set().union(*choice)) == 2*r for choice in combinations(scopes,r)):
                best = r
        fans = max(fans, best)
        for a, b in combinations(neighbors, 2):
            if not distinct_names(x, a, b):
                continue
            for y in graph[a].intersection(graph[b]):
                assert not distinct_names(x, y, a, b)
                checks += 1
    assert fans == k
    return checks


def projected_cost(k):
    total = 0
    ext_count = 2*k + 2
    for bits in product(range(2), repeat=ext_count):
        g, t = bits[:2]
        singleton = (g,t) == (0,0)
        long_side = sum((bits[j],bits[j+1]) == (0,1) for j in range(2,ext_count,2))
        total += min(singleton, long_side)
    expected = (1-Fraction(3,4)**k) / (4*(k+1))
    assert Fraction(total, (k+1)*(1 << ext_count)) == expected
    for f, g, s, t in product(range(2), repeat=4):
        h = f ^ g ^ (s & t)
        assert (g,t) != (0,0) or (f,h) != (0,1)
    return 1 << ext_count


def balanced_column_control(n):
    k = 2*n
    for almost_disjoint in (False, True):
        f = [0]*k
        g = [0]*k
        s = [0]*k
        t = [1] + [0]*(k-1)
        for i in range(n):
            j, _ = guards(k, i, 0, almost_disjoint)
            s[j] = 1
        h = {(i,l): f[i]^g[l]^(s[guards(k,i,l,almost_disjoint)[0]] & t[l])
             for i,l in product(range(k), repeat=2)}
        positive = sum((f[i],h[i,0]) == (0,1) for i in range(n))
        negative = sum((f[i],h[i,0]) == (0,0) for i in range(n,k))
        assert min(positive, negative) == n


def solve_parities(equations):
    basis = {}
    for coefficients, rhs in equations:
        while coefficients:
            lead = coefficients.bit_length()-1
            if lead not in basis:
                basis[lead] = (coefficients, rhs)
                break
            known, target = basis[lead]
            coefficients ^= known
            rhs ^= target
        else:
            if rhs:
                return None
    word = 0
    for lead, (coefficients, rhs) in sorted(basis.items()):
        word |= (rhs ^ ((word & coefficients).bit_count() % 2)) << lead
    return word


def complete_corner(k, almost_disjoint, pins):
    required = {v for v in pins if 2*k <= v < 4*k}
    gates = []
    fixed = [(1 << v, value) for v, value in pins.items() if v < 2*k]
    for v, value in pins.items():
        if v >= 4*k:
            i, col = divmod(v-4*k, k)
            j, l = guards(k, i, col, almost_disjoint)
            s, t = 2*k+j, 3*k+l
            required.update((s,t))
            gates.append(((1 << i) | (1 << (k+col)), s, t, value))
    free = sorted(required.difference(pins))
    for choices in product((0,1), repeat=len(free)):
        guards_word = dict(pins)
        guards_word.update(zip(free, choices))
        equations = [(mask, value ^ (guards_word[s] & guards_word[t]))
                     for mask, s, t, value in gates]
        word = solve_parities(fixed + equations)
        if word is None:
            continue
        word |= sum(guards_word[v] << v for v in required)
        for i, col in product(range(k), repeat=2):
            j, l = guards(k, i, col, almost_disjoint)
            bit = (word >> i) ^ (word >> (k+col)) ^ ((word >> (2*k+j)) & (word >> (3*k+l)))
            word |= (bit & 1) << (4*k+i*k+col)
        assert all(((word >> v) & 1) == value for v, value in pins.items())
        return word
    return None


def corner_construction():
    cases = 0
    k = 2
    for almost_disjoint in (False, True):
        all_words, columns = bit_columns(k, almost_disjoint)
        for scope in combinations(range(len(columns)),4):
            masks = witness_masks(all_words, columns, scope)
            for corner, lanes in zip(product(range(2), repeat=4), masks):
                word = complete_corner(k, almost_disjoint, dict(zip(scope, corner)))
                assert (word is not None) == bool(lanes)
                cases += 1
    k, n = 30, 15
    for i, j in product(range(n), range(n,k)):
        pins = {i:0, j:0, 4*k+i*k:1, 4*k+j*k:0}
        assert complete_corner(k, True, pins) is not None
        cases += 1
    return cases


def affine_guard_control():
    # Signed constraint words share old variables and have three private pivots.
    # Solve the odd signed-row equations by row reduction, then score actual ORs.
    rows = []
    planted = 0b101001110010
    for pivot in range(9,12):
        g = (planted >> pivot) & 1
        for pos, (f, h) in enumerate(((0,3),(1,4),(2,5),(3,6),(4,7),(5,8))):
            negative_pivot = int(pos >= 3)
            sign_f = (pivot + f) % 2
            # Make the primary signed F,H bits differ by g, as in a zero-guard column.
            sign_h = ((planted >> f) ^ (planted >> h) ^ sign_f ^ g) & 1
            row = ((pivot,negative_pivot),(f,sign_f),(h,sign_h ^ (1-negative_pivot)))
            rows.append(row)
    equations = []
    for row in rows:
        equation = sum(1 << v for v, _ in row)
        rhs = 1 ^ (sum(sign for _, sign in row) % 2)
        equations.append((equation,rhs))
    word = solve_parities(equations)
    assert word is not None
    assert all(any(((word >> v) & 1) ^ sign for v,sign in row) for row in rows)
    return len(rows)


def main():
    assignments = 0
    signed_views = 0
    biclique_tests = 0
    for k, almost_disjoint in product((1,2,3), (False,True)):
        graph, views = all_quartets(k, almost_disjoint)
        assignments += 1 << (4*k)
        signed_views += views
        biclique_tests += star_capacity(k, graph)
    local_words = sum(projected_cost(k) for k in range(1,8))
    for n in (1,2,7,15):
        balanced_column_control(n)
    corners = corner_construction()
    rows = affine_guard_control()
    print(f"{assignments:,} accepted tuples, {signed_views:,} signed restrictions, "
          f"{biclique_tests:,} tests of a second disjoint center")
    print(f"{corners:,} constructive corner tests, {local_words:,} literal asymmetric-star costs, "
          f"8 balanced counterwords, "
          f"{rows} shared guarded rows solved and scored")


if __name__ == "__main__":
    main()
