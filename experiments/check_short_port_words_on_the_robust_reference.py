"""Exhaust actual hub symmetries, palette subsets, padded grids and recovered signed formulas."""

from argparse import ArgumentParser
from collections import Counter, deque
from functools import cache
from itertools import combinations, permutations, product
from random import Random

from boolean_gates_in_four_lift_matchings import clean_module_groups
from check_recover_old_clauses_from_robust_reprints import canonical, print_rows
from native_reprint_of_robust_matching_losses import raw_parity_rows, reprinted_clauses
from ordered_old_formula_from_reference_charts import numbered_reference
from recover_old_clauses_from_robust_reprints import decode_scopes
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from short_port_words_on_the_robust_reference import (
    PALETTE, ShortWordOldFormula, hub_coordinates, nine_port_links, ordered_seams, short_word_order,
)


def point(color):
    return 13*(color//6)+color%6


def local_control():
    module = [range(13*s, 13*(s+1)) for s in range(3)]
    rows = {tuple(t) for t, _ in clean_module_groups(module)}
    actions = []
    for perm, a, b in product(permutations(range(3)), range(1, 13), range(13)):
        image = [13*perm[v//13]+(a*(v%13)+b) % 13 for v in range(39)]
        if all(tuple(sorted(image[v] for v in t)) in rows for t in rows):
            actions.append(image)
    assert len(actions) == 312
    physical = [point(c) for c in range(15)]
    # Record all cycles of a nontrivial action wholly contained in the fifteen printed ports.
    constraints = []
    for action in actions:
        seen, moved, fixed = set(), [], 0
        for p in physical:
            if p in seen:
                continue
            orbit = []
            while p not in seen:
                orbit.append(p)
                seen.add(p)
                p = action[p]
            if all(v in physical for v in orbit):
                bits = sum(1 << physical.index(v) for v in orbit)
                if len(orbit) == 1:
                    fixed |= bits
                else:
                    moved.append(bits)
        if moved:
            fixes_anchor = any(action[p] == p for p in (12, 25, 38))
            constraints.append((moved, fixed, fixes_anchor))
    best = []
    for palette in combinations(range(15), 9):
        mask = sum(1 << c for c in palette)
        worst_blank = worst_occupied = 0
        for cycles, fixed, fixes_anchor in constraints:
            moved = sum(c for c in cycles if mask & c == c)
            if moved:
                size = (moved | (mask & fixed)).bit_count()
                worst_blank = max(worst_blank, size)
                if fixes_anchor:
                    worst_occupied = max(worst_occupied, size)
        if worst_occupied < 4 and worst_blank <= 4:
            best.append((palette, worst_blank, worst_occupied))
    assert len(best) == 2 and (PALETTE, 4, 0) in best
    points = [point(c) for c in PALETTE]
    checked = 0
    for count in range(10):
        for seams in combinations(points, count):
            for anchor in (None, 12, 25, 38):
                expected = all(not any(g[v] != v for v in seams) for g in actions
                               if (anchor is None or g[anchor] == anchor)
                               and {g[v] for v in seams} == set(seams))
                assert (ordered_seams(seams, anchor) is not None) == expected
                if anchor is not None or count >= 5:
                    assert expected
                checked += 1
    rng = Random(85472)
    for _ in range(32):
        names = list(range(39))
        rng.shuffle(names)
        renamed = {tuple(sorted(names[v] for v in t)) for t in rows}
        frame = hub_coordinates(renamed)
        assert [frame[names[v]] for v in range(39)] in actions
    return len(actions), len(best), checked, 32*len(rows)


def grid_control():
    total_edges = total_blanks = 0
    for q in (*range(1, 35), 48, 72, 91):
        graph = numbered_reference(q)
        colors = {v:set() for v in graph}
        pairs = set()
        for u, v, color in nine_port_links(q):
            assert color in PALETTE and color not in colors[u] and color not in colors[v]
            colors[u].add(color)
            colors[v].add(color)
            pairs.add((u, v))
        assert pairs == {(u, v) for u in graph for v in graph[u] if u < v}
        total_edges += len(pairs)
        if q >= 9:
            assert 1 <= sum(len(n) == 4 for n in graph.values()) <= 9
            for v in range((q-1)**2+1, q*q):
                assert len(graph[v]) >= 6
                assert ordered_seams(tuple(sorted(point(c) for c in colors[v])), None) is not None
                total_blanks += 1
    return total_edges, total_blanks


def word_control():
    # Check the complete least-root word rankings without using breadth-first queue order.
    checks = 0
    for size in range(3, 19):
        rng = Random(91683+size)
        adj = [{(v+1) % size, (v-1) % size} for v in range(size)]
        for i, j in combinations(range(size), 2):
            if rng.randrange(10) == 0:
                adj[i].add(j)
                adj[j].add(i)
        orders = {}
        for v in range(size):
            neighbors = sorted(adj[v])
            rng.shuffle(neighbors)
            orders[v] = tuple(neighbors)
        for root in range(size):
            @cache
            def follow(start, word):
                if not word:
                    return start
                if len(word) == 1:
                    return orders[start][word[0]] if start is not None and word[0] < len(orders[start]) else None
                k = len(word)//2
                return follow(follow(start, word[:k]), word[k:])
            names = {}
            pending = deque([()])
            while len(names) < size:
                word = pending.popleft()
                v = follow(root, word)
                names.setdefault(v, word)
                pending.extend(word+(j,) for j in range(len(orders[v])))
            assert list(short_word_order(orders, root).values()) == sorted(names, key=lambda v:(len(names[v]), names[v]))
            checks += size
    return checks


def source(perfect):
    if perfect:
        # 4 and 5 have equal signed incidence; variables 1 and 2 feed multiple clauses.
        return ((1, 2, 3), (-1, 4, 5), (-2, 4, 5))*3
    return tuple(tuple((1 if bit else -1)*j for j, bit in enumerate(bits, 1))
                 for bits in product((0, 1), repeat=3))


def sign_control(complete, perfect, decorated):
    old = source(perfect)
    lift = RobustMatchingLift(old, 13, reference_links=nine_port_links)
    expected = canonical(old)
    raw = [s for s, _ in raw_parity_rows(lift)]
    codes = []
    comparisons = 0
    names = sorted({abs(x) for c in old for x in c})
    for seed in (391, 716):
        labels = list(range(1, 2*lift.fibers+1))
        Random(seed).shuffle(labels)
        scopes = {tuple(sorted(labels[v-1] for v in s)) for s in raw}
        _, geo = decode_scopes(scopes, 76*len(scopes), 19, retain_geometry=True)
        decoded = ShortWordOldFormula(geo, scopes)
        assert decoded.orders is not None and all(set(ns) == decoded.graph[v] for v, ns in decoded.orders.items())
        origin = {geo.wire_at[labels[2*lift.modules[lift.hubs[w][0]][0][0]]]:w for w in names}
        presentations = []
        for code, wires in decoded.presentations():
            assert canonical(code) == expected
            assert {origin[w] for w in wires} == set(names)
            back = [tuple(sorted((1 if l > 0 else -1)*origin[wires[abs(l)-1]] for l in c)) for c in code]
            assert Counter(back) == Counter(tuple(sorted(c)) for c in old)
            def loss(cs, vals):
                return sum(not any(vals[abs(x)] ^ (x < 0) for x in c) for c in cs)
            for bits in product(range(2), repeat=len(wires)):
                assert loss(code, dict(enumerate(bits, 1))) == loss(old, {origin[v]:b for v, b in zip(wires, bits)})
                comparisons += 1
            presentations.append(code)
        assert 1 <= len(presentations) <= 9
        codes.append(sorted(presentations))
    assert codes[0] == codes[1]
    if complete:
        stream = print_rows(reprinted_clauses(lift), 2*lift.fibers, decorated, 1789+perfect+2*decorated)
        received = ShortWordOldFormula.from_print(stream)
        assert sorted(code for code, _ in received.presentations()) == codes[0]
    return len(lift.hubs[0]), len(codes[0]), comparisons, 16*(25 if decorated else 19)*len(lift.base)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--microscopic', choices=('bare', 'decorated'))
    args = parser.parse_args()
    if not args.microscopic:
        print('Hub actions, qualifying palettes, pointed masks, scrambled triples:', local_control(), flush=True)
        print('Properly colored edges and potential blank hubs checked:', grid_control(), flush=True)
        print('Short-word ranks from balanced composition:', word_control(), flush=True)
    for perfect in (True, False):
        print('Reference hubs, charts, actual old word comparisons, physical rows:', perfect,
              sign_control(bool(args.microscopic), perfect, args.microscopic == 'decorated'), flush=True)
