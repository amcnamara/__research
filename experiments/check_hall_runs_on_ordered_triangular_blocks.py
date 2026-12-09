"""Exercise actual Hall words, diagonal permissions and the forced-pair padding extractor."""

from collections import Counter
from itertools import combinations, product
from random import Random

from check_named_hall_cliques_on_positive_cross_permissions import (
    catalogue, deletion_game, has_perfect, read,
)
from check_nine_constant_runs_for_a_side_four_hall_witness import certified_selector, children
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList
from hall_runs_on_ordered_triangular_blocks import FamilyGame, compile_blocks, set_bits


def join(side, blocks):
    n = side * len(blocks)
    def permission(row, col):
        i, p = divmod(row, side)
        j, q = divmod(col, side)
        if i != j:
            return i > j
        return blocks[i] >> (side*p+q) & 1
    return sum(int(permission(i, j)) << (n*i+j) for i in range(n) for j in range(n))


def canonical(side, count, chosen, local):
    n = side*count
    mask = (1 << side)-1
    left = (local & mask) << (side*chosen)
    right = (local >> side) << (side*chosen)
    left |= ((1 << n)-1) ^ ((1 << (side*(chosen+1)))-1)
    right |= (1 << (side*chosen))-1
    return left | (right << n)


def is_clique(n, graph, word):
    rows = word & ((1 << n)-1)
    cols = word >> n
    return word.bit_count() == n+1 and all(not (cols & ~(graph >> (i*n))) for i in set_bits(rows))


def all_two_blocks():
    local = catalogue(2)
    combined = catalogue(4)
    counts = Counter()
    wins = {}
    for pair in product(range(16), repeat=2):
        graph = join(2, pair)
        menus = [{w for edges, w in local if not edges & ~g} for g in pair]
        global_words = [w for edges, w in combined if not edges & ~graph]
        assert bool(global_words) == any(menus)
        for w in global_words:
            blocks = [(w >> (2*i) & 3) | (w >> (4+2*i) & 3) << 2 for i in range(2)]
            winners = [i for i, b in enumerate(blocks) if b.bit_count() >= 3]
            assert len(winners) == 1
            i, = winners
            small = sum(1 << j for j in list(set_bits(blocks[i]))[:3])
            assert small in menus[i] and canonical(2, 2, i, small) in global_words
            counts[sum(map(bool, menus)), blocks[i].bit_count()] += 1
        # Independently solve the full deletion game on all variable edges of each raw word.
        words = []
        for w in global_words:
            replies = []
            for i, g in enumerate(pair):
                for e in set_bits(g):
                    h = list(pair)
                    h[i] ^= 1 << e
                    if not is_clique(4, join(2, h), w):
                        replies.append(wins[tuple(h)])
            assert replies
            words.append(1 + max(replies))
        wins[pair] = min(words, default=0)
    assert counts == {(2,3):288, (1,3):224, (2,4):36, (1,4):28}
    prices, _ = deletion_game(2, all_prices=True)
    assert all(x == prices[a]+prices[b] for (a,b), x in wins.items()) and wins[15,15] == 6
    print('Two-block word/excess counts and raw deletion-game states', dict(counts), len(wins), flush=True)


def padding(menus):
    cir = GateList(10)
    words = [[] for _ in range(8)]
    masks = []
    for chosen in combinations(range(10), 6):
        if 4 in chosen and 9 in chosen:
            continue
        old = [i if i < 4 else i-1 for i in chosen if i != 4 and i != 9]
        picked = sum(1 << i for i in old[:5])
        edges = sum(1 << (4*i+j-4) for i in old if i < 4 for j in old if j >= 4)
        monomial = cir.fold(8, chosen, 1)
        for i in set_bits(picked):
            words[i].append(monomial)
        masks.append((sum(1 << i for i in chosen), picked, edges, len(old)))
    output = [cir.fold(14, col, 0) for col in words]
    batch = [w for w, _, _, _ in masks]+[0]
    inputs = [sum((w >> i & 1) << j for j, w in enumerate(batch)) for i in range(10)]
    vals = cir.evaluate(inputs, (1 << len(batch))-1)
    assert [read(output, vals, j) for j in range(len(batch))] == [p for _,p,_,_ in masks]+[0]
    supports = dict((w, e) for e, w in catalogue(4))
    assert not cir.inversions
    counts = Counter()
    for _, picked, edges, old_count in masks:
        assert supports[picked] & ~edges == 0
        counts[old_count] += 1 << (16-edges.bit_count())
    # Existence in both directions and the projection on every compatible (input, six-set).
    nb = 0
    by_old = {w: e for _, w, e, size in masks if size == 5}
    assert by_old == supports
    for g, candidates in enumerate(menus):
        assert bool(candidates) == any(not e & ~g for e in by_old.values())
        nb += bool(candidates)
    assert nb == 27713
    print('Padded six-word cases by old vertices, raw YES/NO and positive extractor entries',
          dict(counts), nb, len(menus)-nb, len(cir.ops), flush=True)


def padded_literal_words():
    # Old cross mask 0x7777, new entries incident to just one new vertex are present.
    words = [(0, 1, 2, 5, 6, 9), (0, 1, 2, 3, 5, 6)]
    for isolates in (1, 2):
        count = 10+isolates
        host = PermissionHost(count, 6)
        def present(i, j):
            if j >= 10:
                return False
            if i//5 == j//5:
                return True
            if i == 4 or j == 9:
                return (i,j) != (4,9)
            return bool(0x7777 >> (4*i+j-5) & 1)
        graph = [int(present(i,j)) for i,j in combinations(range(count), 2)]
        suffix = list(host.printed_permissions(graph))
        for vertices in words:
            assert all(present(i,j) for i,j in combinations(vertices, 2))
            raw = host.lift({i+1 for i in vertices}) + bytearray(3*len(graph))
            for block in (host.clauses, suffix):
                assert all(any(raw[abs(lit)] == (lit > 0) for lit in row) for row in block)
        print('Padded host vertices, named six-sets, raw clause count per word',
              count, words, len(host.clauses)+len(suffix), flush=True)


def companion_replies(prices, menus):
    edges = {w: e for e,w in catalogue(4)}
    kinds = Counter()
    for g, words in enumerate(menus):
        for w in words:
            kids = [g ^ (1 << i) for i in set_bits(edges[w])]
            h = max(kids, key=prices.__getitem__)
            assert h & ~g == 0 and w not in menus[h] and prices[h]+1 >= prices[g]
            if prices[h] == 0:
                assert prices[g] == 1 and not menus[h]
                kinds['last deletion'] += 1
            elif prices[h]+1 == prices[g]:
                kinds['exact positive'] += 1
            else:
                kinds['exceeds cap'] += 1
    assert all(kinds[key] > 0 for key in ('last deletion', 'exact positive', 'exceeds cap'))
    print('Companion responses over every local positive word and graph', dict(kinds), flush=True)


def worst_chain(allowed, selected, rank):
    g = allowed
    yield g
    while g:
        opts = sorted(children(g))
        if rank[g] > 1:
            h = next(h for h in opts if rank[h] and rank[h] + (selected[h] != selected[g]) == rank[g])
        else:
            h = opts[0]
        yield h
        g = h


def physical_blocks(allowed, selected, rank, trials):
    circuit, outputs = compile_blocks(allowed, selected, rank)
    n = 4*len(allowed)
    graphs = list(allowed)
    chain = [tuple(graphs)]
    for i, g in enumerate(allowed):
        for h in list(worst_chain(g, selected, rank))[1:]:
            graphs[i] = h
            chain.append(tuple(graphs))
    rng = Random(29061)
    samples = chain + [tuple(rng.getrandbits(16) & g for g in allowed) for _ in range(trials)]
    inputs = [sum(((row[i] >> e) & 1) << j for j,row in enumerate(samples))
              for i, g in enumerate(allowed) for e in set_bits(g)]
    values = circuit.evaluate(inputs, (1 << len(samples))-1)
    reports = [read(outputs, values, j) for j in range(len(samples))]
    for gs, word in zip(samples, reports):
        packed = join(4, gs)
        found = next((i for i,g in enumerate(gs) if selected[g]), None)
        if found is None:
            assert word == 0 and has_perfect(n, ((1 << (n*n))-1) ^ packed)
        else:
            assert is_clique(n, packed, word)
            assert word == canonical(4, len(gs), found, selected[gs[found]])
    positive = [w for w in reports[:len(chain)] if w]
    runs = 1+sum(x != y for x,y in zip(positive, positive[1:]))
    assert runs == sum(rank[g] for g in allowed)
    assert len(circuit.inversions) == circuit.ops.count(2) == runs.bit_length()
    print('Block host: side, positive variables, entries, shared NOTs, attained runs, checked words',
          n, len(inputs), len(circuit.ops), len(circuit.inversions), runs, len(samples), flush=True)


if __name__ == '__main__':
    prices, menus = deletion_game(4, all_prices=True)
    families = FamilyGame(prices, menus)
    for root, k in ((0x7777,5), (0xf777,6), (0xff77,6)):
        assert prices[root] == k
        print('Raw family root, price, states, graph labels, moves, terminals',
              hex(root), k, *families.verify(root), flush=True)
    assert prices[0xfff7] == 7 and prices[0xffff] == 8
    companion_replies(prices, menus)
    all_two_blocks()
    padding(menus)
    selected, rank = certified_selector()
    physical_blocks((0xffff,)*2, selected, rank, 128)
    physical_blocks((0xffff,)*4, selected, rank, 128)
    physical_blocks((0x7777, 0x7777, 0xf777), selected, rank, 128)
    physical_blocks((0xffff,)+(0xf777,)*4, selected, rank, 128)
    physical_blocks((0xffff,)+(0xf777,)*20, selected, rank, 16)
    padded_literal_words()
