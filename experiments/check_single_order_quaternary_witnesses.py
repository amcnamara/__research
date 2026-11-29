"""Literal checks for the two-reference operation, the one-port change and the degree bound."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from random import Random

from boolean_search_in_quaternary_additions import SWAP, registered_packets
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from equality_sign_queries import rank
from recovering_quaternary_addition_from_signed_packets import DIGITS, ModFourFiber, signed_packet
from second_word_on_degree_two_quaternary_networks import DegreeTwo
from single_order_quaternary_witnesses import DirectBooleanPrint, DirectPacket, OUTLETS, TILE, star, tile_table


def clause_cost(rows, bits):
    data = bits.to_bytes(max(1, (bits.bit_length()+7)//8), "little")
    def true(lit):
        pos = abs(lit)-1
        value = (data[pos//8] >> (pos % 8)) & 1 if pos//8 < len(data) else 0
        return value == int(lit > 0)
    return sum(not any(map(true, row)) for row in rows)


def tile_checks():
    direct = [DirectPacket(p) for p in TILE]
    masks = literal_masks(r for j, p in enumerate(direct) for r in p.rows(8, j))
    regs = tuple((2*i+1, 2*i+2) for i in range(8))
    for j, p in enumerate(direct):
        (_, rows), _ = signed_packet(regs, p.ports, (DIGITS, DIGITS, SWAP), 16+2*j)
        assert rows == p.rows(8, j)
    zero_pins, known = set(), []
    contested = (0, 2, 3, 4, 5, 6)
    for word in range(4**8):
        d = [(word >> (2*i)) & 3 for i in range(8)]
        named = word
        expected = 0
        for j, (a, b, c) in enumerate(TILE):
            v = ((d[a] ^ d[b]) >> 1) + 2*(d[a] & d[b] & 1)
            named |= v << (16+2*j)
            expected += (((d[a]+d[b]) % 4) ^ SWAP[d[c]]).bit_count()
        assert loss(masks, named) == expected
        if not expected:
            known.append(tuple(d))
        if not any(d[x] for x in OUTLETS) and not any((d[a]^d[b]^(d[c]>>1)) & 1 for a, b, c in TILE):
            zero_pins.add(tuple(d[x] for x in contested))
    assert known == [(0,)*8, (1,)*8]
    assert zero_pins == {(0, 0, 0, 0, 0, 0), (0, 0, 0, 2, 0, 1),
                         (0, 0, 3, 1, 3, 3), (0, 0, 3, 3, 3, 2)}
    assert tile_table() == {(d,)*3: [(d,)*8] for d in (0, 1)}
    assert [w for w in product((0, 1), repeat=3) if star(w[0], w[1]) == w[2]] == [(0, 0, 0), (1, 1, 1)]
    phase_lists = [ds for ds in product((0, 1), repeat=7) if all(
        star(ds[2*i], ds[2*i+1]) == ds[2*i+2] for i in range(3))]
    assert phase_lists == [(0,)*7, (1,)*7]
    for d in DIGITS:
        assert star(d, d) == d % 2
        assert star(star(d, 0), 0) == d
        assert (star(star(d, 1), 1) == d) == (d == 1)
    return 4**8, 4**8*len(masks), len(zero_pins)


def rank_and_wiring(f):
    seen = set()
    uses = defaultdict(list)
    lows = []
    for p in f.packets:
        low = 0
        assert len(set(p.ports)) == 3
        for v, flipped in zip(p.ports, p.swaps):
            uses[v].append(flipped)
            low |= 1 << (2*v+flipped)
        lows.append(low)
        for pair in combinations(sorted(p.ports), 2):
            assert pair not in seen
            seen.add(pair)
    assert len(uses) == f.register_count and max(map(len, uses.values())) == 3
    front = [f.packets[0].ports[0]]
    adjacent = defaultdict(set)
    for p in f.packets:
        for x in p.ports:
            adjacent[x].update(p.ports)
    reached = set(front)
    for x in front:
        for y in adjacent[x]-reached:
            reached.add(y)
            front.append(y)
    assert len(reached) == f.register_count
    contested = sum(3 << (2*v) for v, flags in uses.items() if len(set(flags)) == 2)
    rho = contested.bit_count()-rank(lows)+rank(r & ~contested for r in lows)
    assert rho >= 2*len(f.tiles)
    return rho


def literal_and_logic():
    rng = Random(69211)
    scores = arbitrary = renamed = 0
    examples = []
    inputs = [((1, -2, 3),), ((1, 1, 1), (-1, -1, -1)),
              tuple((i+1, -i-1, (i+1) % 4+1) for i in range(4))]
    for rows in inputs:
        models = sum(not clause_cost(rows, w) for w in range(1 << max(abs(x) for row in rows for x in row)))
        originals, printings = [], []
        for guard in (None, "input", "output"):
            f = DirectBooleanPrint(rows, guard)
            rho = rank_and_wiring(f)
            print_rows = f.rows()
            assert len(print_rows) == 16*len(f.packets)
            assert sum(p.swaps != (False, False, True) for p in f.packets) == int(guard is not None)
            originals.append(f)
            printings.append(print_rows)
            n = len(f.logic.variables)
            ground = defaultdict(int)
            for phase in (0, 1):
                for source in product(DIGITS, repeat=n+1):
                    values = {None: phase, **dict(enumerate(source))}
                    for a, b, c in f.logic.producers:
                        values[c] = star(values[a], values[b])
                    if not any(star(values[a], values[b]) != values[c] for a, b, c in f.logic.equations):
                        if phase == 0 or guard is None:
                            ground[phase] += 1
                    arbitrary += 1
            assert (ground[0],ground[1]) == (1+models, int(guard is None))
            for old in range(1 << n):
                data = f.digits(0, 1, old)
                named = f.named_word(data)
                assert f.read(named) == (1, old)
                assert clause_cost(print_rows, named) == clause_cost(rows, old)
                scores += len(print_rows)
            assert f.named_word(f.digits(0, 0, 0)) == 0
            ref = f.named_word(f.digits(1, 1, (1 << n)-1))
            assert clause_cost(print_rows, 0) == 0
            assert clause_cost(print_rows, ref) == {None: 0, "input": 1, "output": 2}[guard]
            scores += 2*len(print_rows)
            if len(rows) == 1:
                names = list(range(1, f.width+1))
                rng.shuffle(names)
                shuffled = [tuple(rng.sample([names[abs(x)-1]*(1 if x > 0 else -1) for x in r], 3))
                            for r in print_rows]
                rng.shuffle(shuffled)
                regs, packets = registered_packets(shuffled)
                assert len(packets) == len(f.packets) and len(regs) == f.register_count
                assert max(Counter(v for ps, _ in packets for v in ps).values()) == 3
                assert not clause_cost(shuffled, 0)
                renamed += len(shuffled)
            examples.append((len(rows), guard, len(f.tiles), len(f.packets), rho, sum(ground.values())))
        assert [p.ports for p in originals[0].packets] == [p.ports for p in originals[1].packets]
        assert sum(a != b for a, b in zip(printings[0], printings[1])) == 12
        assert sum(a != b for a, b in zip(printings[0], printings[2])) == 8
    f = originals[0]
    aligned = f.aligned()
    solver = ModFourFiber(f.register_count, [({a: 1, b: 1, c: -1}, 0) for a, b, c in (p.ports for p in aligned)])
    rows = tuple(r for j, p in enumerate(aligned) for r in p.rows(f.register_count, j))
    for _ in range(3):
        digits = solver.unrank(rng.randrange(solver.count))
        # The true V and C depend only on input order, which is ordinary in both prints.
        assert clause_cost(rows, f.named_word(digits)) == 0
        scores += len(rows)
    return arbitrary, scores, renamed, solver.count.bit_length()-1, examples


def make_graph(edges, rng, swaps=True):
    touching = defaultdict(list)
    for e, (u, v) in enumerate(edges):
        touching[u].append(e)
        if v is not None:
            touching[v].append(e)
    return [DirectPacket(tuple(rng.sample(names, 3)),
                         tuple(bool(rng.randrange(2)) for _ in names) if swaps else (False, False, True))
            for _, names in sorted(touching.items())]


def cycles(graph):
    out = set()
    for root in graph.order:
        def walk(path):
            for v in graph.adj[path[-1]]:
                if v == root and len(path) >= 3:
                    out.add(min(tuple(path), (root, *reversed(path[1:]))))
                elif v > root and v not in path:
                    walk(path+[v])
        walk([root])
    return out


def degree_two_checks():
    rng = Random(27786)
    k4 = tuple(combinations(range(4), 2))
    k33 = tuple((a, b) for a, b in product(range(3), range(3, 6)))
    prism = tuple((a+offset, (a+1) % 3+offset) for offset, a in product((0, 3), range(3)))
    prism += tuple((i, i+3) for i in range(3))
    cycles_seen = words_seen = signs_seen = balanced_seen = 0
    dp = excluded_cycles = 0
    for edges in (k4, k33, prism):
        for trial in range(40):
            pkts = make_graph(edges, rng, trial % 3 != 0)
            graph = DegreeTwo(pkts)
            balanced, weights = graph.signed_edges()
            negative = 0
            cycle_count = 0
            for cycle in cycles(graph):
                returns = graph.cycle_words(cycle)
                assert all(graph.valid(w) and any(w.values()) and 0 in w.values() for w in returns)
                if balanced:
                    total = sum(weights[graph.adj[v][cycle[(i+1) % len(cycle)]]] for i, v in enumerate(cycle))
                    assert len(returns) == 3*int(total % 3 == 0)
                negative += len(returns) == 1
                cycle_count += len(returns)
                cycles_seen += 1
                words_seen += len(returns)
            if not balanced:
                assert negative
            else:
                balanced_seen += 1
            excluded_cycles += (cycle_count == 0)
            found = graph.extra_word(quick_cycles=trial % 4 != 0)
            assert found and graph.valid(found) and any(found.values()) and set(found.values()) != {1}
            if trial < 4 and len(edges) == 6:
                tree = graph.separator_tree(set(graph.edges), 3)
                literal = {w for w in product(range(4), repeat=6) if graph.valid(dict(enumerate(w)))}
                for e in range(6):
                    for d in DIGITS:
                        counted = graph.separator_count(tree, set(graph.edges), {e: d})
                        assert counted == sum(w[e] == d for w in literal)
                        dp += 1
            signs_seen += 1
    # A tree on four packets with two free leaves on each terminal branch.
    edges = [(0, 1), (0, 2), (0, 3)] + [(v, None) for v in range(1, 4) for _ in range(2)]
    g = DegreeTwo(make_graph(edges, rng))
    unranked = [g.open_unrank(i) for i in range(4**(len(edges)-4))]
    assert len({tuple(w[e] for e in sorted(w)) for w in unranked}) == len(unranked)
    assert all(g.valid(w) for w in unranked)
    return signs_seen, balanced_seen, cycles_seen, words_seen, dp, len(unranked), excluded_cycles


if __name__ == "__main__":
    print("Tile assignments, literal rows and boundary-zero projected words", tile_checks(), flush=True)
    print("Outer digit words, full row scores, renamed rows, aligned exponent and native counts",
          literal_and_logic(), flush=True)
    print("Closed networks, balanced gauges, cycles, nonzero returns, pinned counts, open words, cycle-free networks",
          degree_two_checks(), flush=True)
