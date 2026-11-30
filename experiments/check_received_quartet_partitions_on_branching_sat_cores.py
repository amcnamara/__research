"""True-support branching charts, weighted separator certificates and native words."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from random import Random
from unittest.mock import patch

import networkx as nx
import connected_piece_fits_on_branching_numbered_sat_quotients as reader

from check_cut_orientations_and_full_numbered_folded_sat_words import (
    literal_frame_totals, literal_loss,
)
from check_sat_loss_at_five_row_junctions import print_native
from connected_five_clause_folded_sat_fixture import check_pair, numbered_rows, path_inventory, projection
from connected_piece_fits_on_branching_numbered_sat_quotients import (
    connected_fit, connected_sets, neighbors_and_rows, numbered_tree_words,
)
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import connect_and_complement
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from replaying_cut_orientations_on_the_numbered_folded_quotient import (
    IndexedNativeWord, quartet_loss, repeated_bank_counts,
)


def branching_source(parents):
    n = len(parents) + 1
    neighbors = [[] for _ in range(n)]
    for child, parent in enumerate(parents, 1):
        assert 0 <= parent < child
        neighbors[parent].append(child)
        neighbors[child].append(parent)
    assert max(map(len, neighbors)) <= 3
    clauses = [[[3*i+j+1 for j in range(3)] for _ in range(5)] for i in range(n)]
    for child, parent in enumerate(parents, 1):
        a = clauses[parent][neighbors[parent].index(child)]
        b = clauses[child][neighbors[child].index(parent)]
        a[2], b[2] = b[2], a[2]
    old = tuple(tuple(-v if (corner >> j) & 1 else v for j, v in enumerate(row))
                for group in clauses for corner, row in enumerate(group))
    assert set(Counter(abs(v) for row in old for v in row).values()) == {5}
    assert all(len(set(map(abs, row))) == 3 and any(v > 0 for v in row) for row in old)
    charts = [old[5*i+4] for i in range(n)]
    links = []
    for child, parent in enumerate(parents, 1):
        bridge = len(charts)
        charts.append(old[5*parent + neighbors[parent].index(child)])
        links.extend(((parent, bridge, True), (bridge, child, False)))
    return old, charts, links


def branching_frames(parents, heavy, seed, opposed=True):
    """Selected positive received rows on the original u=2 chart support."""
    old, charts, links = branching_source(parents)
    n = len(parents) + 1
    frozen = tuple((1 if v > 0 else -1)*(3*n + abs(v)) for v in charts[0])
    protos = []
    for left, right, is_heavy in links:
        common = min(set(map(abs, charts[left])) & set(map(abs, charts[right])))
        frame = []
        for node, sign in ((left, 1), (right, 0)):
            proj = projection(charts[node], frozen, common)
            assert len(proj) == 49 and check_pair(proj, 5 if sign else 10, 0, 10, 0, sign)[0] == 0
            for j in range(15):
                port = 30*int(node >= n) + 2*j
                frame.extend((((node, 0, port), 1), ((node, 10, port+1), -1 if sign else 1)))
        protos.append((frame, heavy if is_heavy else 1))
    if opposed:
        proj = projection(charts[0], frozen, abs(charts[0][0]))
        alternatives = (((0, 2, 0, 1), (4, 10, 0, 0)), ((0, 4, 0, 1), (2, 10, 0, 1)))
        reserved = {0: 0, 10: 1, 2: 2, 4: 3}
        for special in alternatives:
            frame = []
            extra = iter(range(4, 60))
            for j in range(30):
                a, b, sa, sb = special[j >= 15] if j in (0, 15) else alternatives[0][j >= 15]
                check_pair(proj, 9 if j < 15 else 6, a, b, sa, sb)
                for truth, neg in ((a, sa), (b, sb)):
                    port = reserved[truth] if j in (0, 15) else next(extra)
                    frame.append(((0, truth, port), -1 if neg else 1))
            protos.append((frame, 1))
    keys = sorted({v for f, _ in protos for v, _ in f})
    labels = list(range(1, len(keys)+1))
    rng = Random(seed)
    rng.shuffle(labels)
    codes = {v: label if rng.randrange(2) else -label for v, label in zip(keys, labels)}
    inventory = []
    for f, w in protos:
        assert len({v[2] for v, _ in f}) == 60
        signed = tuple(codes[v]*sign for v, sign in f)
        inventory.extend(((signed, w), (tuple(-v for v in signed), w)))
    return old, charts, inventory


def exhaustive_geometry():
    rng = Random(8331)
    cases = 0
    for n in range(4, 10):
        for _ in range(10):
            table = {s: rng.randint(1, 13) for s in combinations(range(n), 4)
                     if rng.randrange(5) == 0}
            graph, _ = neighbors_and_rows(table)
            if not graph:
                continue
            size = min(5, len(graph))
            observed = set(connected_sets(graph, size))
            graph = nx.Graph(graph)
            expected = {frozenset(s) for k in range(1, size+1)
                        for s in combinations(graph, k) if nx.is_connected(graph.subgraph(s))}
            assert expected == observed
            cases += len(expected)

    def label(v, residue, period):
        while v and ((v+1).bit_length()-1) % period != residue:
            v = (v-1)//2
        return v
    depth_cases = 0
    for v in range(31):
        near = [v]+([(v-1)//2] if v else []) + [j for j in (2*v+1, 2*v+2) if j < 31]
        for scope in combinations_with_replacement(near, 4):
            for period in (2, 3, 5):
                bad = sum(len({label(w, t, period) for w in scope}) > 1 for t in range(period))
                assert bad <= 2
                depth_cases += 1
    return cases, depth_cases


def partition_residues():
    """Price correlation across two tree coordinates and arbitrary consecutive connectors."""
    rng = Random(5771)
    reps = [(0, 0), (1, 2), (5, 6), (4, 3), (0, 2), (4, 4)]
    period = 7
    scopes = []
    for comp in range(len(reps)):
        for _ in range(32):
            common = (rng.randrange(15), rng.randrange(15))
            near = [[v] + ([(v-1)//2] if v else []) + [c for c in (2*v+1, 2*v+2) if c < 31]
                    for v in common]
            scope = [(comp, (rng.choice(near[0]), rng.choice(near[1])), -1) for _ in range(4)]
            scopes.append((scope, 4))
        if comp+1 < len(reps):
            for r in range(4):
                # Fresh connector names join the representative's tile at the left.
                scope = [(comp, reps[comp], -1), (comp+1, reps[comp+1], -1),
                         (comp, reps[comp], 2*r), (comp, reps[comp], 2*r+1)]
                scopes.append((scope, 1))

    def tile(v, depth):
        while v and ((v+1).bit_length()-1) % period != depth:
            v = (v-1)//2
        return v

    hits = [0]*len(scopes)
    for a, b, seam in product(range(period), repeat=3):
        for i, (scope, _) in enumerate(scopes):
            cells = set()
            for comp, point, _ in scope:
                loc = tile(point[0], a), tile(point[1], b)
                rep = tile(reps[comp][0], a), tile(reps[comp][1], b)
                if loc == rep:
                    cells.add(("chain", (comp + period-1 - seam)//period))
                else:
                    cells.add(("local", comp, loc))
            hits[i] += len(cells) > 1
    assert all(h <= cap * period**2 for h, (_, cap) in zip(hits, scopes))
    return len(scopes)*period**3, max(hits)


def true_support_geometry():
    answer = []
    for height in range(1, 7):
        parents = [(child-1)//2 for child in range(1, 2**(height+1)-1)]
        old, charts, inv = branching_frames(parents, 3, 15681, opposed=False)
        graph = nx.Graph()
        for frame, _ in inv[::2]:
            # Every cross pair of copied positions belongs to one actual bank quartet.
            graph.add_edges_from(product(map(abs, frame[:30]), map(abs, frame[30:])))
        count = max(map(len, nx.biconnected_components(graph)))
        assert count == 30*len(charts)
        root = abs(inv[0][0][0])
        radius = len(nx.single_source_shortest_path_length(graph, root, cutoff=2*height+1))
        assert radius == count
        answer.append((len(old), height, count, radius))
    return answer


def raw_branch():
    # One parent has three distinct children; this source is not an exchange path.
    old, _, inv = branching_frames([0, 0, 0], 3, 11387)
    rows = numbered_rows(inv, 2)
    results = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        printed = [tuple(reversed(c)) for b in blocks for c in b]
        Random(6061).shuffle(printed)
        length, fit, outputs = numbered_tree_words(printed)
        assert fit is not None and length == 2
        costs = tuple(literal_loss(printed, w) for w, _ in outputs)
        assert costs == tuple(paid for _, paid in outputs)
        assert 32*max(costs) < 3*len(rows)
        results.append((len(old), len(rows)//30, len(printed), len(fit.pieces),
                        fit.cut_weight, fit.internal_loss, fit.orientation.loss, costs))
    assert results[0][3:] == results[1][3:]
    return results


def weighted_branch():
    parents = [(v-1)//2 for v in range(1, 15)]
    _, _, inv = branching_frames(parents, 128, 313892)
    copies = 450
    pivots = copies*sum(n for _, n in inv)
    full = repeated_bank_counts(inv, copies)
    fit = connected_fit(full, pivots)
    assert fit.touched_weight == 225*pivots
    assert quartet_loss(full, fit.orientation.word) == fit.orientation.loss
    totals, checks = [], 0
    for flip in (0, 1):
        raw = {v: bit ^ flip for v, bit in fit.orientation.word.items()}
        sheets = [IndexedNativeWord(inv, copies, raw, d) for d in (False, True)]
        assert sheets[0].cost == sheets[1].cost and 32*sheets[0].cost < 3*30*pivots
        checks += sum(literal_frame_totals(s) for s in sheets)
        totals.append(sheets[0].cost)
    return pivots, len(fit.pieces), fit.cut_weight, fit.orientation.loss, totals, checks


def earlier_passing_replication():
    inventory = path_inventory(2, 3, seed=7411, opposed=True)
    base = tuple(frame for frame, weight in inventory for _ in range(weight))
    lift = SocketLift(base, 32, 64, Random(2607), by_sign=True)
    rows = ordinary_rows(tuple(lift.materialize()))
    pivots = len(rows)//30
    assert pivots == 384
    full_block = reader.full_block_quotients

    def only_length_one(source, lengths):
        return full_block(source, [v for v in lengths if v == 1])

    results = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        printed = [clause for block in blocks for clause in block]
        with patch.object(reader, "full_block_quotients", only_length_one):
            first, _, weak = numbered_tree_words(printed)
        chosen, _, strong = numbered_tree_words(printed)
        for words, expected in ((weak, (344, 344)), (strong, (0, 0))):
            assert tuple(literal_loss(printed, w) for w, _ in words) == expected
            assert tuple(paid for _, paid in words) == expected
        assert first == 1 and chosen in (4, 8, 16, 32)
        assert 19*pivots < 1000*344 and 32*344 < 3*len(rows)
        results.append((len(printed), first, chosen, (344, 344), (0, 0)))
    return results


def price_complete_connector(frames):
    """Join two disjoint copies of a genuine frame inventory and score both orientations."""
    m = max(abs(v) for frame, _ in frames for v in frame)
    left = list(frames[::2])
    right = [(tuple((1 if v > 0 else -1)*(m+abs(v)) for v in f), w) for f, w in left]
    primary = left + right
    unsigned = tuple(f for f, _ in primary)
    # These two primary supports are disjoint. Use the complete registered omission printer.
    printed = connect_and_complement(unsigned, 1, complete_connectors=True)
    omission = printed[2*len(primary):]
    assert len(omission) == 2*31**2
    inv = [(signed, 16*w) for f, w in primary for signed in (f, tuple(-v for v in f))]
    inv.extend((f, 1) for f in omission)
    copies = 2
    pivots = copies * sum(w for _, w in inv)
    full = repeated_bank_counts(inv, copies)
    connector_table = repeated_bank_counts([(f, 1) for f in omission], copies)
    fit = connected_fit(full, pivots)
    owner = {v: i for i, part in enumerate(fit.pieces) for v in part}
    def crossing(table):
        return sum(w.total() for scope, w in table.items() if len({owner[v] for v in scope}) > 1)
    assert crossing(full) == fit.cut_weight
    omitted_charge = crossing(connector_table)
    assert 0 < omitted_charge <= fit.cut_weight

    # Evaluate every old clause from each signed frame against native truth tables.
    # At two named ordinary rows on each omission frame also read the actual indexed registers.
    literal_checks = 0
    costs = []
    for swap, decorated in product((0, 1), repeat=2):
        raw = {v: b ^ swap for v, b in fit.orientation.word.items()}
        word = IndexedNativeWord(inv, copies, raw, bool(decorated))
        root, _, blocks = print_native([(1, 2, 3)], bool(decorated))
        patterns = {}
        for truth in product((0, 1), repeat=3):
            local = dict(zip((1, 2, 3), truth))
            local[root] = state = 0
            cursor = root
            for bit in truth:
                past, state = state, state | bit
                local[cursor+1] = state
                local[cursor+2] = local[cursor+3] = 1
                cursor += 3
                if decorated:
                    cursor += 1
                    local[cursor] = 1 ^ past
            local[cursor+1] = 0
            patterns[truth] = literal_loss(blocks[0], local)
            assert patterns[truth] == int(not any(truth))
            literal_checks += len(blocks[0])

        begin = total = 0
        for group, ((frame, _), end) in enumerate(zip(inv, word.ends)):
            for j in range(30):
                a, b = frame[2*j:2*j+2]
                truth = (word.pivot_bits[group] ^ (j >= 15),
                         raw[abs(a)] ^ (a < 0), raw[abs(b)] ^ (b < 0))
                total += (end - begin) * patterns[truth]
                if group < 2*len(primary) or j not in (0, 15):
                    continue
                p = word.first + begin
                row = (-p if j >= 15 else p, a, b)
                anchor, _, numbered = print_native([row], bool(decorated))
                start = word.anchor + (30*begin + j)*word.stride
                def bit(v):
                    name = v if v < anchor else word.anchor if v == anchor else start + v - anchor
                    return word.bit(name)
                score = sum(all(bit(abs(v)) == (v < 0) for v in c) for c in numbered[0])
                assert score == patterns[truth]
                literal_checks += len(numbered[0])
            begin = end
        assert total == word.cost
        costs.append(total)
    return (pivots, len(full), len(fit.pieces), fit.cut_weight, omitted_charge,
            fit.orientation.loss, literal_checks), tuple(costs)


def omission_control():
    _, _, frames = branching_frames([0, 0, 0], 3, 14591)
    prices, costs = price_complete_connector(frames)
    assert costs == (0, 0, 0, 0)
    return prices


if __name__ == "__main__":
    print("connected subsets and tree-depth residues", exhaustive_geometry(), flush=True)
    print("product-coordinate and connector separation tests", partition_residues(), flush=True)
    print("true recorded chart growth and biconnected layers", true_support_geometry(), flush=True)
    print("independent native reads of the received branching packet", raw_branch(), flush=True)
    print("earlier verifier-passing candidate and strong native selection", earlier_passing_replication(), flush=True)
    print("full signed weights and native literal checks on the binary tree", weighted_branch(), flush=True)
    print("complete 31-by-31 omission charge and literal native words", omission_control(), flush=True)
