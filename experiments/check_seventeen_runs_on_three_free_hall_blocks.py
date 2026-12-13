"""Three free Hall blocks. Exhaust every two-block face, not the 27-bit product."""

from collections import Counter
from itertools import combinations, product

import numpy as np

from check_a_return_saving_one_inversion_on_twenty_three_permissions import bits
from check_eleven_hall_runs_on_two_free_three_by_three_blocks import F, PAIR, verified_pair
from check_hall_reports_with_a_universal_row_and_one_switch import measured_game
from check_hall_runs_on_ordered_triangular_blocks import canonical, worst_chain
from check_the_seventeenth_hall_run_on_eleven_per_shore import decode_panels, native
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList
from hall_runs_on_ordered_triangular_blocks import local_starts, set_bits, submasks


def aligned(i, j):
    return i//3 == j//3 or i % 3 == j % 3


def audit_menus():
    need, menu, price = measured_game(3, F)
    assert len(need) == 22 and price[F] == 5
    fav = {}
    for i in range(9):
        g = F ^ (1 << i)
        assert price[g] == 4
        fav[i], = set.intersection(*(menu[h] for h in submasks(g) if price[h] == 4))
        assert fav[i] == 63 ^ (1 << (i//3) | 8 << (i % 3))
    assert len(set(fav.values())) == 9
    for i, j in combinations(range(9), 2):
        assert price[F ^ (1 << i) ^ (1 << j)] == 3+int(aligned(i, j))
    shapes = Counter()
    for w, mask in need.items():
        occupied = set(set_bits(mask))
        # Every aligned pair can extend across either end while avoiding the other.
        for i in occupied:
            for j in occupied - {i}:
                if aligned(i, j):
                    assert any(aligned(j, k) for k in occupied - {i, j})
        seen = {min(occupied)}
        for _ in occupied:
            seen.update({j for j in occupied if any(aligned(k, j) for k in seen)})
        assert seen == occupied
        if w.bit_count() == 4:
            shapes[len(occupied)] += 1
    assert shapes == {3: 6, 4: 9}
    print('Four-name line/square counts, all words, favorites', shapes, len(need), fav)
    return need, menu


def cube():
    """All 12-edge high sets in one elementary cube, retaining every choice of tag."""
    axes = range(3)
    cells = set(range(8))
    edges = [(v, i) for v in sorted(cells) for i in axes if not v >> i & 1]
    checks = [(1 << edges.index((v, i))) | (1 << edges.index((v ^ (1 << j), i)))
              for v, i in edges for j in axes if j != i and not v >> j & 1]
    assert len(checks) == 12
    covers = good = 0
    colors = set()
    for mask in range(4096):
        if not all(mask & pair for pair in checks):
            continue
        covers += 1
        links = [e for k, e in enumerate(edges) if mask >> k & 1]
        unseen = cells.copy()
        comps, options = [], []
        while unseen:
            comp = {min(unseen)}
            for _ in cells:
                for v, j in links:
                    pair = {v, v ^ (1 << j)}
                    if comp & pair:
                        comp.update(pair)
            unseen -= comp
            possible = []
            for i in axes:
                forced = {v >> i & 1 for v, j in links if i != j and v in comp}
                if len(forced) < 2:
                    possible.append((i, next(iter(forced), None)))
            comps.append(comp)
            options.append(possible)
        if not all(options):
            continue
        good += 1
        assert len(comps) == 2 and all(len(c) == 4 for c in comps)
        for choice in product(*options):
            assert len(set(choice)) == 2 and all(z is not None for _, z in choice)
            table = tuple(next(u for c, u in zip(comps, choice) if v in c) for v in range(8))
            for i, b in product(axes, (0, 1)):
                freq = Counter(table[v] for v in cells if v >> i & 1 == b)
                assert sorted(freq.values()) == [1, 3] and set(freq) == set(choice)
                (j, s), _ = freq.most_common(1)[0]
                assert i != j or s == b
            colors.add(table)
    assert (covers, good, len(colors)) == (343, 4, 36)
    # Neighbor in the direction of the first label, across the face
    # opposite its favorite. Even a changed choice must keep that name.
    tried = 0
    for table in colors:
        i, origin = table[0]
        shared = [v for v in cells if v >> i & 1 != origin]
        assert table[0] in {table[v] for v in shared}
        for other in colors:
            # Replace the favorite at the origin by a fresh value 2.
            shown = [(a, 2 if a == i and b == origin else b) for a, b in other]
            assert any(table[v] != shown[v] for v in shared)
            tried += 1
    print('High covers, component patterns, labelings, impossible joins',
          covers, good, len(colors), tried)


def assemble(names, rank):
    circuit = GateList(27)
    # The pair is one six-row panel. The last block uses the first isolated policy.
    one = [(w & 7) | (((w >> 6) & 7) << 3) for w in names[:512]]
    counts, starts = local_starts(circuit, list(range(18)), PAIR, names, rank)
    last, extra = local_starts(circuit, list(range(18, 27)), F, one, rank)
    assert len(counts) == 11 and len(last) == 6
    program = decode_panels(circuit, [(6, starts), (3, extra)], counts + last)
    return program, one


def permits(gs, i, j):
    if j >= 18:  # two isolates
        return False
    if j < 9 or i >= 9:
        return True
    a, r = divmod(i, 3)
    b, c = divmod(j-9, 3)
    return a > b or (a == b and gs[a] >> (3*r+c) & 1)


def masks(x):
    return x & F, (x >> 9) & F, x >> 18


def expected(g, names, one):
    w = names[g & PAIR]
    if w:
        return (w & 63) | ((w >> 6) << 9) | (7 << 6)
    y = one[g >> 18]
    return canonical(3, 3, 2, y) if y else 0


def inspect(words, samples, program):
    c, yes, no, _ = program
    limit = (1 << len(words))-1
    trace = c.evaluate(samples, limit)
    live = bits(words != 0)
    for i, (x, y) in enumerate(zip(yes, no, strict=True)):
        right = bits((words >> i) & 1)
        assert trace[x] == right and trace[y] == live ^ right


def faces(program, names, one):
    block = 1 << 14
    universe = (1 << block)-1
    indexes = np.arange(block, dtype=np.uint32)
    low = [bits((indexes >> i) & 1) for i in range(14)]
    costs = []
    for empty in range(3):
        order = [i for i in range(27) if i//9 != empty]
        table = []
        ranks = bytearray()
        active = [i for i in range(3) if i != empty]
        for g in range(PAIR+1):
            x = ((g & F) << (9*active[0])) | ((g >> 9) << (9*active[1]))
            word = expected(x, names, one)
            table.append(word)
            k = int(bool(word))
            for i in set_bits(g):
                h = g ^ (1 << i)
                k = max(k, ranks[h]+int(word != table[h] and table[h] != 0))
            ranks.append(k)
        costs.append(ranks[-1])
        for offset in range(0, PAIR+1, block):
            inputs = [0]*27
            for j, pos in enumerate(order):
                inputs[pos] = low[j] if j < 14 else universe if offset >> j & 1 else 0
            inspect(np.array(table[offset:offset+block], dtype=np.uint32), inputs, program)
    assert costs == [12, 12, 11]
    print('Three empty-block faces, input checks, 36 rails, runs', 3*(PAIR+1), costs, flush=True)


def chain(program, names, rank, one, need, menu):
    c, _, _, size = program
    assert c.inputs == 27 and c.ops.count(2) == len(c.inversions) == 5
    print('Inputs, plain entries, signed entries, NOTs', c.inputs, size, len(c.ops), 5)
    route = [x | (F << 18) for x in worst_chain(PAIR, names, rank)]
    route.extend(y << 18 for y in list(worst_chain(F, one, rank))[1:])
    assert len(route) == 28 and route[0] == (1 << 27)-1 and not route[-1]
    assert all(y < x and (x ^ y).bit_count() == 1 for x, y in zip(route, route[1:]))
    tags = {canonical(3, 2, j, w): (j, w) for j in range(2)
            for w in need if w.bit_count() == 4}
    count = 0
    example = None
    for g, w in enumerate(names):
        if not w:
            continue
        i, v = tags[w]
        for j in set_bits(g):
            h = g ^ (1 << j)
            if names[h] and tags[names[h]][0] != i and v in menu[masks(h)[i]]:
                count += 1
                if example is None:
                    example = g, h
    assert count == 26712 and example == (4075, 4074)
    samples = route + [x | (F << 18) for x in example]
    words = [expected(x, names, one) for x in samples]
    inputs = [sum(((x >> j) & 1) << i for i, x in enumerate(samples)) for j in range(27)]
    inspect(np.array(words, dtype=np.uint32), inputs, program)
    for x, w in zip(samples, words, strict=True):
        if w:
            assert w.bit_count() == 10
            assert all(permits(masks(x), i, j) for i, j in combinations(set_bits(w), 2))
    assert all(permits(masks(samples[-1]), i, j) for i, j in combinations(set_bits(words[-2]), 2))
    assert words[-2] != words[-1]
    print('Voluntary block changes, two live tags, raw outputs', count,
          [tags[names[x]] for x in example], *map(hex, words[-2:]))
    starts = [i for i in range(len(route)) if words[i] and (not i or words[i-1] != words[i])]
    assert len(starts) == 17
    trace = c.evaluate(inputs, (1 << len(samples))-1)
    def signature(j):
        return sum(((trace[wire] >> j) & 1) << i for i, wire in enumerate(c.inversions))
    assert len({signature(j) for j in starts}) == 17
    print('Chain starts', [(hex(route[i]), hex(words[i]), signature(i)) for i in starts])
    j = starts[-1]
    return [(masks(route[h]), words[h]) for h in (j-1, j)]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    need, menu = audit_menus()
    cube()
    names, ranks = verified_pair()
    program, one = assemble(names, ranks)
    faces(program, names, one)
    native(chain(program, names, ranks, one, need, menu), side=9, permission=permits)
