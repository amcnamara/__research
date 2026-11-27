"""Exact finite controls for whole-group Tait forest selection by cyclic symmetry."""

from collections import Counter
from functools import reduce
from itertools import combinations
from operator import xor

from spanning_tree_clause_selection import minor


def insert(pivots, word):
    while word:
        top = word.bit_length()
        if top not in pivots:
            pivots[top] = word
            return True
        word ^= pivots[top]
    return False


def rank(words):
    pivots = {}
    for word in words:
        insert(pivots, word)
    return len(pivots)


def prescribed_map(pairs):
    """Return a linear action on the domain span, or None on conflicting images."""
    pivots = {}
    for word, image in pairs:
        while word:
            top = word.bit_length()
            if top not in pivots:
                pivots[top] = word, image
                break
            u, v = pivots[top]
            word ^= u
            image ^= v
        else:
            if image:
                return None

    def apply(word):
        image = 0
        while word:
            u, v = pivots[word.bit_length()]
            word ^= u
            image ^= v
        return image

    return apply


def shift_of(groups):
    return prescribed_map((u, group[(j + 1) % len(group)])
                          for group in groups for j, u in enumerate(group))


def cyclic_primary_lines(group, factor):
    """Division in GF(2)[X] followed by evaluation on the first orbit vector."""
    numerator = (1 << len(group)) ^ 1
    quotient = 0
    while numerator.bit_length() >= factor.bit_length():
        degree = numerator.bit_length() - factor.bit_length()
        quotient ^= 1 << degree
        numerator ^= factor << degree
    if numerator:
        return ()
    e = factor.bit_length() - 1
    return tuple(reduce(xor, (group[(j + h) % len(group)]
                              for j in range(len(group)) if quotient >> j & 1), 0)
                 for h in range(e))


def corridor(n, base_edges, degree, direct=True):
    edge_groups = []
    for a, b in base_edges:
        sites = range(n, n + degree)
        n += degree
        if direct:
            edge_groups.append([(a, b)])
        edge_groups.extend([[(a, j) for j in sites], [(b, j) for j in sites]])
    return n, edge_groups


def incidence(groups):
    return [[((1 << a) ^ (1 << b)) >> 1 for a, b in group] for group in groups]


def all_subsets(count):
    for size in range(count + 1):
        yield from combinations(range(count), size)


def flatten(parts, indices):
    return [u for i in indices for u in parts[i]]


def greedy(groups):
    lines = [reduce(xor, group) for group in groups]
    pivots = {}
    return [i for i in sorted(range(len(groups)), key=lambda i: -len(groups[i]))
            if insert(pivots, lines[i])]


def check_all(vertex_count, edge_groups):
    groups = incidence(edge_groups)
    shift = shift_of(groups)
    assert shift is not None and all(rank(g) == len(g) for g in groups)
    first, second = ([cyclic_primary_lines(group, p) for group in groups]
                     for p in (0b11, 0b111))
    for group, line1, line2 in zip(groups, first, second):
        assert line1 == (reduce(xor, group),) and shift(line1[0]) == line1[0]
        if line2:
            u, v = line2
            assert shift(u) == v and shift(v) == u ^ v and rank(line2) == 2
    valid = 0
    for indices in all_subsets(len(groups)):
        words = flatten(groups, indices)
        binary = flatten(first, indices)
        quartic = flatten(second, indices)
        independent = rank(words) == len(words)
        assert independent == (rank(binary) == len(binary) and rank(quartic) == len(quartic))
        valid += independent and len(words) == vertex_count - 1
    if not any(second):
        chosen = flatten(groups, greedy(groups))
        assert rank(chosen) == len(chosen)
        assert (len(chosen) == vertex_count - 1) == bool(valid)
        pairs = []
        for group in groups:
            v = group[0]
            chain = []
            while v:
                chain.append(v)
                v ^= shift(v)
            assert rank(chain) == len(chain) == len(group)
            pairs.extend(zip(chain, chain[1:] + [0]))
        nilpotent = prescribed_map(pairs)
        assert nilpotent is not None
        assert all(nilpotent(v) == v ^ shift(v) for group in groups for v in group)
    return valid, 1 << len(groups)


def obstruction(d):
    group = [1 << j for j in range(d)]
    groups = [group] + [[w] for w in group]
    assert shift_of(groups) is None
    for subset in all_subsets(len(groups)):
        words = flatten(groups, subset)
        assert (rank(words) == len(words)) == (0 not in subset or len(subset) == 1)
    return 1 << len(groups)


def flag_control():
    # U_i are the planes spanned by e0 and one of e1, e2, e1+e2.
    # The preserving flag-lowering maps send e1 -> a e0 and e2 -> b e0.
    forms = ((1, 0), (0, 1), (1, 1))

    def value(form, coefficients):
        return reduce(xor, (c for bit, c in zip(form, coefficients) if bit), 0)

    assert all(not all(value(f, (a, b)) for f in forms)
               for a in range(2) for b in range(2))
    coefficients = []
    for j in range(2):
        ending = [f for f in forms if f[j] and not any(f[j + 1:])]
        forbidden = {value(f, coefficients) for f in ending}
        coefficients.append(next(c for c in range(4) if c not in forbidden))
    assert coefficients == [1, 2]
    assert [value(f, coefficients) for f in forms] == [1, 2, 3]
    # Addition by xor in GF(4); all three restrictions have rank one.
    upper = ((1, 0), (0, 1), (1, 1))
    assert all(value(u, coefficients) != 0 for u in upper)


def radial_obstruction(order):
    rings = (tuple(range(order)), tuple(range(order, 2 * order)))
    faces = list(rings) + [(i, (i + 1) % order, (i + 1) % order + order, i + order)
                           for i in range(order)]
    incident = {}
    for face_id, face in enumerate(faces):
        for a, b in zip(face, face[1:] + face[:1]):
            incident.setdefault(tuple(sorted((a, b))), []).append(face_id)
    assert all(len(sides) == 2 for sides in incident.values())
    for edge, (first, second) in incident.items():
        u, v = edge
        new_ids = {f: i + 2 * order for i, f in enumerate(f for f in range(len(faces))
                                                          if f != second)}
        new_ids[second] = new_ids[first]
        quad = {(a, b): (a, new_ids[f], b, new_ids[g])
                for (a, b), (f, g) in incident.items() if (a, b) != edge}
        anchor_count = 2 * order + len(faces) - 1
        r = anchor_count - 1
        ground = r
        bit = lambda x: (1 << x) if x != ground else 0
        all_bits = (1 << r) - 1
        equations = []
        for anchors in quad.values():
            # The three input differences span the whole zero-sum space of this quad.
            columns = [bit(anchors[0]) ^ bit(p) for p in anchors[1:]]
            for p in set(range(anchor_count)) - set(anchors):
                outside = all_bits if p == ground else bit(p)
                for w in columns:
                    equations.append(sum(w << (r * j) for j in range(r) if outside >> j & 1))
        assert rank(equations) == r * r - 5
        identity = sum((1 << j) << (r * j) for j in range(r))
        family = [identity]
        for z in (u, v):
            boundary = set.intersection(*(set(q) for e, q in quad.items() if z in e)) - {z}
            assert len(boundary) == 2
            for f in boundary:
                d = bit(z) ^ bit(f)
                family.append(sum(bit(z) << (r * j) for j in range(r) if d >> j & 1))
        assert rank(family) == 5
        assert all((q & m).bit_count() % 2 == 0 for q in equations for m in family)
        squared_zero = 0
        for chosen in all_subsets(len(family)):
            m = reduce(xor, (family[j] for j in chosen), 0)
            rows = [(m >> (r * i)) & all_bits for i in range(r)]
            sq = [reduce(xor, (rows[j] for j in range(r) if row >> j & 1), 0) for row in rows]
            squared_zero += not any(sq)
        assert squared_zero == 4
    return len(incident)


def main():
    flag_control()
    radial_count = sum(radial_obstruction(k) for k in (3, 4, 5, 6))
    assert radial_count == 54
    triangle = [(0, 1), (1, 2), (2, 0)]
    checked = 0
    for degree in (2, 3, 4, 6, 8):
        vertices, parts = corridor(3, triangle, degree)
        true_count, cases = check_all(vertices, parts)
        old_trees = minor(3, Counter(triangle), (0,))
        assert true_count == old_trees * 2 ** len(triangle) == 24
        actual_total = minor(vertices, Counter(e for g in parts for e in g), (0,))
        terminal_trees = (2 + degree) * 2 ** (degree - 1)
        assert actual_total == old_trees * terminal_trees ** 2 * 2 ** degree
        checked += cases

    for degree in (3, 4, 6):
        n, parts = corridor(2, [(0, 1)], degree, direct=False)
        found, cases = check_all(n, parts)
        assert found == 0
        checked += cases
        if degree == 3:
            groups = incidence(parts)
            assert rank(reduce(xor, g) for g in groups) == 2
            assert rank(flatten(groups, (0, 1))) < 2 * degree
            second = [cyclic_primary_lines(g, 0b111) for g in groups]
            assert rank(flatten(second, (0, 1))) == 2

    n, parts = corridor(2, [(0, 1)], 4)
    parts[1][0], parts[1][1] = parts[1][1], parts[1][0]
    assert shift_of(incidence(parts)) is None
    checked += obstruction(8)

    grid = [(v, v + step) for v in range(16) for step in (1, 4)
            if (step == 1 and v % 4 < 3) or (step == 4 and v < 12)]
    n, parts = corridor(16, grid, 8)
    groups = incidence(parts)
    assert shift_of(groups) is not None
    selected = flatten(groups, greedy(groups))
    assert rank(selected) == len(selected) == n - 1
    print(f"Checked {checked} native group settings, 5 exact tree counts, 3 NO corridors, "
          f"and a {n}-vertex grid construction with {len(selected)} selected bands.")
    print(f"{radial_count} marked edges from four prism graphs: endomorphism dimension five, "
          "four square-zero operators over GF(2) in each case.")


if __name__ == "__main__":
    main()
