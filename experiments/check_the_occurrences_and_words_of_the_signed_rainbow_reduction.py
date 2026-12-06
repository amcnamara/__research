"""Score ordinary and native words and certify the negative by exact local elimination."""

from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations, product
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from compiling_cubic_exact_one_to_signed_rainbow_sat import (
    COLORS, PORT_EDGES, comparison_template, compile_exact_one, embedded_names,
    fits, port_pattern, port_roles, positive_graph_rows, regularize_five, translated,
)
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def word_masks(row):
    return (sum(1 << (a - 1) for a in row if a > 0),
            sum(1 << (-a - 1) for a in row if a < 0))


def exhaustive_template():
    import numpy as np

    for d, n, m, deg in ((1, 3, 2, 2), (2, 18, 312, 52), (3, 108, 17568, 488)):
        tpl = comparison_template(d)
        assert (len(tpl.edges), len(tpl.clauses)) == (n, m)
        assert len({frozenset(r) for r in tpl.clauses}) == m
        assert Counter(abs(a) for row in tpl.clauses for a in row) == dict.fromkeys(range(1, n+1), deg)
    tpl = comparison_template(2)
    words = np.arange(1 << 18, dtype=np.uint32)
    good = np.ones(len(words), dtype=bool)
    for row in tpl.clauses:
        pos, neg = word_masks(row)
        good &= ((words & pos) != 0) | ((words & neg) != neg)
    witnesses = np.zeros(len(words), dtype=np.uint8)
    for position, color in product(range(2), COLORS):
        pos, neg = word_masks(port_pattern(tpl.edges, position, color))
        witnesses += ((words & pos) == pos) & ((words & neg) == 0)
    assert np.array_equal(good, witnesses == 1) and max(witnesses) == 1 and sum(good) == 384
    return len(words), int(sum(good))


def port_controls():
    slot_set = [e for e in comparison_template(2).edges if len(set(zip(*e))) > 1]
    assert len(slot_set) == 15
    def separated(edges):
        for a, b in product(COLORS, repeat=2):
            if not any((u[0], v[1]) == (a, b) or (v[0], u[1]) == (a, b)
                       for u, v in edges):
                return False
        return True
    assert not any(separated(edges) for edges in combinations(slot_set, 4))
    count = sum(separated(edges) for edges in combinations(slot_set, 5))
    assert count == 57 and separated(PORT_EDGES)
    role_counts = Counter(tuple(port_roles(bits)) for bits in product(range(2), repeat=5))
    assert role_counts == {(0,): 10, (1,): 10, (): 12}

    # All ternary color tests depending only on one bit at each of three ports.
    products = tuple(product(range(2), repeat=3))
    honest = [b for b in products if sum(b) == 1]
    tests = legal = 0
    for groups in product(COLORS, repeat=3):
        for flat in product(COLORS, repeat=6):
            def rainbow(b):
                return len({flat[2*j + b[g]] for j, g in enumerate(groups)}) == 3
            tests += 1
            if all(map(rainbow, honest)):
                assert all(map(rainbow, products))
                legal += 1

    import numpy as np
    words = np.arange(1 << 15, dtype=np.uint32)
    keep = np.ones(len(words), dtype=bool)
    allowed = {abs(name): (1 if name > 0 else -1) * (5*j + i)
               for j, block in enumerate(embedded_names()) for i, name in enumerate(block, 1)}
    retained = []
    for row in comparison_template(3).clauses:
        if all(abs(l) in allowed for l in row):
            retained.append(tuple(translated(l, allowed) for l in row))
    for row in retained:
        pos, neg = word_masks(row)
        keep &= ((words & pos) != 0) | ((words & neg) != neg)
    outcomes = Counter()
    for b in map(int, words[keep]):
        roles = tuple(next(iter(port_roles(tuple((b >> (5*j+i)) & 1 for i in range(5)))), None)
                      for j in COLORS)
        outcomes[roles] += 1
    assert (len(retained), int(sum(keep))) == (42, 4608)
    assert all(outcomes[b] == 520 for b in products)
    return count, tests, legal, len(retained), int(sum(keep))


def color_score(rows, arcs):
    assert all(a != b for a, b in arcs.values())
    return sum(len({arcs[abs(lit)][int(lit < 0)] for lit in row}) != 3 for row in rows)


def boolean_score(rows, bits):
    return sum(all(bits[abs(lit)] == (lit < 0) for lit in row) for row in rows)


def complete_native(rows, bits, decorated):
    # The original printer uses consecutive private names and a common anchor.
    # Reuse its exact signed one-row template, then read back the assembled bytes.
    @cache
    def section(signs, raw):
        row = tuple((i+1) * (1 if s else -1) for i, s in enumerate(signs))
        _, last, blocks = print_native([row], decorated)
        packed = lift_word([row], raw, decorated, 0, False)
        data = bytes((packed >> j) & 1 for j in range(4, last))
        return data, literal_masks(blocks[0])

    n = max(bits)
    word = bytearray(n + 2)
    for i, b in bits.items():
        word[i] = b
    for row in rows:
        raw = sum(word[abs(lit)] << i for i, lit in enumerate(row))
        data, _ = section(tuple(lit > 0 for lit in row), raw)
        word.extend(data)
    price = 0
    start = n + 2
    stride = 13 if decorated else 10
    for row in rows:
        raw = sum(word[abs(lit)] << i for i, lit in enumerate(row))
        _, masks = section(tuple(lit > 0 for lit in row), raw)
        packed = raw | (word[n+1] << 3)
        for j, b in enumerate(word[start:start+stride], 4):
            packed |= b << j
        price += loss(masks, packed)
        start += stride
    assert start == len(word)
    return len(word)-1, len(rows)*(25 if decorated else 19), price, sha256(word[1:]).hexdigest()[:16]


def exact_local_elimination(instance):
    # A slice fixes precisely its outgoing edges. The private fixed bits extend
    # independently. Exhaust all compatible options at the actual shared names.
    shared = {i for port in instance.ports.values() for i in port}
    options = []
    local = comparison_template(3)
    for mapping in instance.maps:
        row_options = []
        for k, c in product(COLORS, repeat=2):
            fixed = [translated(lit, mapping) for lit in port_pattern(local.edges, k, c)]
            row_options.append(word_masks(tuple(v for v in fixed if abs(v) in shared)))
        options.append(row_options)
    def visit(block, positive, negative):
        if block == len(options):
            return 1
        return sum(visit(block+1, positive | p, negative | n) for p, n in options[block]
                   if not (p & negative or n & positive))
    return visit(0, 0, 0)


def cubic_images():
    checks = []
    for m in (4, 6):
        old = [tuple(1+(i+j) % m for j in range(3)) for i in range(m)]
        original_solutions = [bits for bits in product(range(2), repeat=m)
                              if all(sum(bits[v-1] for v in row) == 1 for row in old)]
        image = compile_exact_one(old)
        rows = tuple(image.rows())
        assert len(rows) == 17568*m and image.site_count == 98*m
        assert all(len(set(map(abs, r))) == 3 for r in rows)
        counts = Counter(abs(lit) for r in rows for lit in r)
        assert Counter(counts.values()) == {488: 93*m, 1464: 5*m}
        assert sum(counts.values()) == 3*len(rows)
        compat = exact_local_elimination(image)
        assert bool(compat) == bool(original_solutions) == (m == 6)
        if original_solutions:
            source = dict(enumerate(original_solutions[0], 1))
            arcs = image.honest_arcs(source)
            assert len(arcs) == image.site_count and color_score(rows, arcs) == 0
            for perm in permutations(COLORS):
                bits = {i: int(perm[a] < perm[b]) for i, (a,b) in arcs.items()}
                assert boolean_score(rows, bits) == 0 and image.decode(bits) == source
            native = tuple(complete_native(rows, bits, dec) for dec in (False, True))
            assert all(result[2] == 0 for result in native)
        else:
            native = ()
        checks.append((m, image.site_count, len(rows), len(original_solutions), compat, native))
    return checks


def regular_five_controls():
    checks = []
    for size in (3, 4):
        edges = tuple(combinations(range(size), 2))
        colors = next((c for c in product(COLORS, repeat=size) if all(c[u] != c[v] for u,v in edges)), None)
        old, incident = positive_graph_rows(edges)
        rows, copies = regularize_five(old)
        names = set(copies.values())
        counts = Counter(v for row in rows for v in row)
        assert counts == dict.fromkeys(names, 5)
        assert all(len(set(r)) == 3 for r in rows) and len({frozenset(r) for r in rows}) == len(rows)
        if colors is not None:
            site_color = {x: colors[v] for v, inc in incident.items() for x in inc}
            for a, b, c in old[:len(edges)]:
                site_color[c] = 3 - site_color[a] - site_color[b]
            for x, a, b in old[len(edges):]:
                remaining = sorted(set(COLORS) - {site_color[x]})
                site_color[a], site_color[b] = remaining
            arcs = {idx: ((site_color[v] + s) % 3, (site_color[v] + s + 1) % 3)
                    for (v,s,_), idx in copies.items()}
            assert color_score(rows, arcs) == 0
        # Scramble before acquiring the easy weak witness on both strong promises.
        rng = Random(7100 + size)
        shuffled = list(sorted(names))
        rng.shuffle(shuffled)
        renaming = {i: v * rng.choice((-1, 1)) for i, v in zip(sorted(names), shuffled)}
        switched = [tuple(translated(lit, renaming) for lit in r) for r in rows]
        rng.shuffle(switched)
        read = {abs(lit): int(lit > 0) for r in switched for lit in r}
        assert boolean_score(switched, read) == 0
        native = tuple(complete_native(switched, read, dec) for dec in (False, True))
        assert all(result[2] == 0 for result in native)
        checks.append((size, len(names), len(rows), colors is not None, native))
    return checks


if __name__ == "__main__":
    print("two-dimensional comparison template", exhaustive_template(), flush=True)
    print("separating ports and private-free tests", port_controls(), flush=True)
    print("cubic YES and NO images", cubic_images(), flush=True)
    print("five incidences on every site", regular_five_controls(), flush=True)
