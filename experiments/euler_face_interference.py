"""Exact planar face-spin Euler charges, parity sectors, and paired physical loop switches."""

from collections import defaultdict
from itertools import combinations, product
from math import prod

from boundary_spin_word import pfaffian
from face_score_rank import hamilton_cycles, prism
from selecting_nonseparating_matchings import components, edge, matchings, neighbors


def incidence(faces):
    result = defaultdict(list)
    for i, f in enumerate(faces):
        for u, v in zip(f, f[1:] + f[:1]):
            result[edge(u, v)].append(i)
    assert all(len(row) == 2 for row in result.values())
    return result


def geometry(faces, cover):
    pairs = incidence(faces)
    dual = defaultdict(list)
    for e, (f, g) in pairs.items():
        dual[f].append((g, int(e in cover)))
        dual[g].append((f, int(e in cover)))
    colors = {0: 0}
    stack = [0]
    while stack:
        f = stack.pop()
        for g, different in dual[f]:
            c = colors[f] ^ different
            if g in colors:
                assert colors[g] == c
            else:
                colors[g] = c
                stack.append(g)
    sites = {u for e in pairs for u in e}
    assert all(len(row) == 2 for row in neighbors(cover, sites).values())
    black = set(f for f in colors if colors[f])
    chi = len(black) - sum(f in black and g in black for f, g in pairs.values())
    c = components(cover, sites)
    assert (chi - c) % 2 == 0
    assert 2*chi == len(sites) + sum(2 - len(faces[f]) for f in black)
    return chi, c, sum(1 << i for i in black)


def orient(faces, pairs):
    """Orient the sphere boundaries coherently, then fix odd parity by the dual tree."""
    boundary = [{edge(u, v): int(u < v) for u, v in zip(f, f[1:] + f[:1])} for f in faces]
    reversed_face = {0: 0}
    tree = []
    queue = [0]
    for f in queue:
        for e, loc in boundary[f].items():
            g, = set(pairs[e]) - {f}
            rev = 1 ^ loc ^ boundary[g][e] ^ reversed_face[f]
            if g not in reversed_face:
                reversed_face[g] = rev
                tree.append((g, e))
                queue.append(g)
            assert reversed_face[g] == rev
    direction = {e: 1 for e in pairs}
    for g, parent in reversed(tree):
        same = sum(v ^ reversed_face[g] == direction[e] for e, v in boundary[g].items())
        if not same % 2:
            direction[parent] ^= 1
    return direction


def rank(values):
    basis = {}
    for v in values:
        while v:
            j = v.bit_length()
            if j not in basis:
                basis[j] = v
                break
            v ^= basis[j]
    return list(basis.values())


def polar_control(faces, spins):
    base = next(iter(spins))
    basis = rank(w ^ base for w in spins)
    n = len({u for f in faces for u in f})
    values = []
    for word in range(1 << len(basis)):
        x = base
        for i, b in enumerate(basis):
            if word >> i & 1:
                x ^= b
        double = n + sum((2-len(f))*((x >> i) & 1) for i, f in enumerate(faces))
        assert double % 2 == 0
        values.append((double//2) % 2)
    d = len(basis)
    polar = [sum((values[0] ^ values[1<<i] ^ values[1<<j] ^ values[(1<<i) ^ (1<<j)]) << j
                 for j in range(d)) for i in range(d)]
    coefficients = [1-2*v for v in values]
    for j in range(d):
        bit = 1 << j
        for u in range(len(values)):
            if not u & bit:
                a, b = coefficients[u], coefficients[u | bit]
                coefficients[u], coefficients[u | bit] = a+b, a-b
    r = len(rank(polar))
    assert sum(bool(v) for v in coefficients) == 1 << r
    assert set(v*v for v in coefficients if v) == {1 << (2*d-r)}
    return r


def parity_partition(faces):
    pairs = incidence(faces)
    sites = sorted({u for e in pairs for u in e})
    actual = []
    for m in matchings(neighbors(pairs, sites), set(sites)):
        chi, count, color = geometry(faces, set(pairs) - m)
        weight = prod(1 + (u + 2*v) % 3 for u, v in m)
        actual.append((color, weight, count, m))
    # Each rooted spin x_f is an affine parity of matching bits on a dual path.
    forest = {0: frozenset()}
    while len(forest) < len(faces):
        for e, (a, b) in pairs.items():
            if (a in forest) ^ (b in forest):
                a, b = (a, b) if a in forest else (b, a)
                forest[b] = forest[a] | {e}
    assert all((len(path - m) & 1) == ((color >> f) & 1)
               for color, _, _, m in actual for f, path in forest.items())
    # Symbolic expansion of the fourth-root factors; denominator is a power of two.
    terms = {0: 1j ** (len(sites) % 4)}
    for f, boundary in enumerate(faces):
        q = 1j ** ((2 - len(boundary)) % 4)
        nxt = defaultdict(complex)
        for mask, coeff in terms.items():
            nxt[mask] += coeff * (1+q)/2
            nxt[mask ^ (1 << f)] += coeff * (1-q)/2
        terms = {mask: coeff for mask, coeff in nxt.items() if coeff}
    assert len(terms) == 2**sum(len(f) % 2 for f in faces)
    direction = orient(faces, pairs)
    sign = None
    for marked in [None, *pairs]:
        chosen = [a for a in actual if marked is None or marked in a[3]]
        signed = sum(w*(-1)**c for _, w, c, _ in chosen)
        expanded = sum(coeff * sum(w*(-1)**((mask & color).bit_count()) for color, w, _, _ in chosen)
                       for mask, coeff in terms.items())
        from_pfaffians = 0
        for mask, coeff in terms.items():
            path = set()
            for f, p in forest.items():
                if mask >> f & 1:
                    path ^= p
            matrix = [[0]*len(sites) for _ in sites]
            for (u, v), orient_bit in direction.items():
                if marked and (u, v) != marked and ({u, v} & set(marked)):
                    continue
                val = (1+(u+2*v)%3) * (1 if orient_bit else -1) * (-1)**((u, v) in path)
                matrix[u][v], matrix[v][u] = val, -val
            value = pfaffian(matrix)*(-1)**len(path)
            target = sum(w*(-1)**((mask & color).bit_count()) for color, w, _, _ in chosen)
            if sign is None and target:
                sign = 1 if value == target else -1
            assert (sign or 1)*value == target
            from_pfaffians += coeff*(sign or 1)*value
        assert expanded == from_pfaffians == signed
        assert (sum(w for _, w, _, _ in chosen) - signed)//2 == sum(w for _, w, c, _ in chosen if c % 2)
    return len(actual), len(terms), polar_control(faces, {x for x, _, _, _ in actual})


def triangles(faces, cover):
    pairs = incidence(faces)
    labels = {(u, v): i for i, (u, v) in enumerate(sorted(p for e in pairs for p in (e, e[::-1])))}
    sites = {u for e in pairs for u in e}
    adj = neighbors(pairs, sites)
    new_faces = [tuple(label for i, u in enumerate(f)
                       for label in (labels[u, f[i-1]], labels[u, f[(i+1) % len(f)]]))
                 for f in faces]
    new_faces += [tuple(labels[u, v] for v in sorted(adj[u])) for u in sorted(sites)]
    lift = {edge(labels[u, v], labels[v, u]) for u, v in cover}
    omitted = {}
    for u, row in adj.items():
        a, b = sorted(v for v in row if edge(u, v) in cover)
        c, = row - {a, b}
        omitted[u] = labels[u, c]
        lift.update((edge(labels[u, a], labels[u, c]), edge(labels[u, b], labels[u, c])))
    return new_faces, lift, labels, omitted


def prisms(faces, cover, labels):
    """Each second-round corner keeps the exterior edge at its prism spoke."""
    pairs = incidence(faces)
    adj = neighbors(pairs, {u for e in pairs for u in e})
    opposite = {site: labels[v, u] for (u, v), site in labels.items()}
    port = {}
    for u, row in adj.items():
        a, b = sorted(row - {opposite[u]})
        port[u] = {a: 1, b: 2, opposite[u]: 3}
    # Private ids 5*u ... 5*u+4 represent local sites numbered 1 ... 5.
    def local(u, j):
        return 5*u + j - 1
    face_arc = {(1, 2): (1, 2), (2, 3): (2, 5, 3), (1, 3): (1, 4, 3)}
    path = {(1, 2): (1, 4, 3, 5, 2), (1, 3): (1, 2, 5, 4, 3), (2, 3): (2, 1, 4, 5, 3)}
    new_faces = []
    for old in faces:
        new = []
        for i, u in enumerate(old):
            a, b = port[u][old[i-1]], port[u][old[(i+1) % len(old)]]
            seq = face_arc[edge(a, b)]
            new.extend(local(u, j) for j in (seq if a < b else seq[::-1]))
        new_faces.append(tuple(new))
    new_faces += [tuple(local(u, j) for j in f) for u in sorted(adj)
                  for f in ((3, 4, 5), (1, 2, 5, 4))]
    lift = {edge(local(u, port[u][v]), local(v, port[v][u])) for u, v in cover}
    switches = {}
    for u in sorted(adj):
        a, b = sorted(port[u][v] for v in adj[u] if edge(u, v) in cover)
        seq = path[a, b]
        inside = {edge(local(u, i), local(u, j)) for i, j in zip(seq, seq[1:])}
        lift.update(inside)
        if (a, b) == (1, 2):
            bubble = {edge(local(u, i), local(u, j)) for i, j in ((1, 2), (3, 4), (4, 5), (5, 3))}
            switches[u] = inside ^ bubble
    return new_faces, lift, switches


def cube_control():
    faces = list(combinations(range(4), 3))
    cycles = hamilton_cycles(list(range(4)), list(incidence(faces)))
    all_words = set()
    single = 0
    for cycle in cycles:
        first, lifted, labels, _ = triangles(faces, cycle)
        second, lifted, next_labels, omitted = triangles(first, lifted)
        last, honest, switches = prisms(second, lifted, next_labels)
        assert len({v for f in last for v in f}) == 180
        assert geometry(last, honest)[:2] == (1, 1)
        disjoint = []
        for v in range(4):
            positive, negative = [], []
            for (u, _), corner in labels.items():
                if u != v:
                    continue
                move = switches[omitted[corner]]
                chi, c, _ = geometry(last, honest ^ move)
                single += 1
                assert c == 2 and chi in (0, 2)
                (positive if chi == 2 else negative).append(move)
            assert sorted((len(positive), len(negative))) == [1, 2]
            disjoint.append(positive[0] | negative[0])
        colors = {}
        for mask in range(16):
            word = set(honest)
            for i, switch in enumerate(disjoint):
                if mask >> i & 1:
                    word ^= switch
            actual = frozenset(word)
            assert actual not in all_words
            all_words.add(actual)
            chi, c, colors[mask] = geometry(last, word)
            assert (chi, c) == (1, 1 + 2*mask.bit_count())
        for a, b in product(colors, repeat=2):
            assert colors[a ^ b] == colors[a] ^ colors[b] ^ colors[0]
    for rows in product(range(16), repeat=2):
        assert sum(all((x & row).bit_count() % 2 == 0 for row in rows) for x in range(16)) >= 4
    return single, len(all_words)


if __name__ == "__main__":
    print("tetrahedron, matching count, signed evaluations, polar rank", *parity_partition(list(combinations(range(4), 3))))
    for n in range(3, 10):
        print("prism, matching count, signed evaluations, polar rank", n, *parity_partition(prism(n)))
    print("180-site K4 extension, single switches and distinct balanced words", *cube_control())
