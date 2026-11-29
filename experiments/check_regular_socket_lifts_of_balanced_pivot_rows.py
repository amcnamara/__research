"""Exact permutation, graph surgery, original verifier, and native printing controls."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb
from random import Random

from balanced_pivot_degree_reduction import common_price
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from high_girth_near_parity_gap import girth
from high_girth_tables_for_balanced_pivot_sources import (
    optimal_word, ordinary_rows, product_price, star_loss,
)
from regular_socket_lifts_of_balanced_pivot_rows import (
    SocketLift, ball, bounded_shuffle, fixed_yes, parameters,
)


def exhaustive_sockets():
    base = [(1, -2, 3, -4)]
    placements = []
    for pair in combinations(range(4), 2):
        placements.append(tuple(int(i in pair) for i in range(4)))
    # For a one-row-per-side star the minimized loss is the AND of the four false literals.
    words = [dict(enumerate(bits, 1)) for bits in product((0, 1), repeat=8)]
    sums = [0] * len(words)
    table = {}
    cycle_sum = 0
    for layouts in product(placements, repeat=4):
        lift = SocketLift(base, 4, 2, placements=dict(enumerate(layouts, 1)))
        cycle_sum += sum(comb(sum(x[i] == x[j] for x in layouts), 2)
                         for i, j in combinations(range(4), 2))
        for _, star in lift.materialize():
            if star not in table:
                table[star] = tuple(star_loss(star, word) for word in words)
            for i, loss in enumerate(table[star]):
                sums[i] += loss
    for i, word in enumerate(words):
        p = {v: F(word[2*v-1] + word[2*v], 2) for v in range(1, 5)}
        assert sums[i] == len(placements)**4 * 4 * product_price(base[0], p)
    assert cycle_sum == 4 * len(placements)**4
    return len(placements)**4, len(placements)**4 * len(words), cycle_sum


def exposure_and_switches():
    base = [(1, 2, 3, 4), (-1, 5, 6, 7)]
    ports = list(permutations(range(4), 2))
    histories = Counter()
    largest = 0
    for bits in product((0, 1), repeat=8):
        word = dict(enumerate(bits, 1))
        values = {}
        for selected in ports:
            placement = {v: (0, 0) for v in range(2, 8)}
            placement[1] = tuple(int(j in selected) for j in range(4))
            lift = SocketLift(base, 2, 2, placements=placement)
            rows = ordinary_rows(tuple(lift.materialize()))
            observed = literal_score(rows, optimal_word(rows, word))
            assert observed == sum(star_loss(star, word) for _, star in lift.materialize())
            values[selected] = observed
        for prefix in [()] + [(i,) for i in range(4)]:
            means = []
            for j in set(range(4)) - set(prefix):
                costs = [cost for addresses, cost in values.items()
                         if addresses[:len(prefix)+1] == prefix + (j,)]
                means.append(F(sum(costs), len(costs)))
            spread = max(means) - min(means)
            histories[spread] += 1
            largest = max(largest, spread)
    assert largest == 2
    return len(ports) * 256, sum(histories.values()), histories[2]


def independent_cycles(lift, limit):
    """Enumerate undirected simple cycles canonically on the small graph."""
    cycles = set()
    for root in lift.graph:
        pending = [(root,)]
        while pending:
            path = pending.pop()
            for vertex in lift.graph[path[-1]]:
                if vertex == root and 4 <= len(path) <= limit and path[1] < path[-1]:
                    cycles.add(path)
                elif len(path) < limit and vertex > root and vertex not in path:
                    pending.append(path + (vertex,))
    return cycles


def graph_repairs():
    checks = moves = old_rows = 0
    rng = Random(672910)
    for copies in (64, 128, 256):
        base = [(1, 2, -3, 4)]
        lift = SocketLift(base, copies, 2, rng=Random(351))
        replay = SocketLift(base, copies, 2, rng=Random(351))
        initial = independent_cycles(lift, 6)
        assert initial
        assert SocketLift(base, copies, 2, rng=Random(351)).remove_short_cycles(6, 0) is None
        switches = lift.remove_short_cycles(6, len(initial))
        assert switches and not lift.join_components()
        moves += len(switches)
        previous = initial
        words = [{v: rng.randrange(2) for v in replay.graph if v > 0} for _ in range(8)]
        for first, second in switches:
            parents = [first[0], second[0]]
            before = dict(enumerate(replay.materialize()))
            replay.swap(first, second)
            after = dict(enumerate(replay.materialize()))
            current = independent_cycles(replay, 6)
            assert current < previous
            previous = current
            for word in words:
                change = sum(star_loss(after[i][1], word) - star_loss(before[i][1], word)
                             for i in parents)
                assert abs(change) <= 2
                checks += 1
        assert not previous and replay.labels == lift.labels
        assert all(len(neighbors) == (4 if node < 0 else 2)
                   for node, neighbors in lift.graph.items())
        entries = tuple(lift.materialize())
        rows = ordinary_rows(entries)
        assert girth([tuple(map(abs, row)) for row in rows]) > 6
        for word in words:
            assert literal_score(rows, optimal_word(rows, word)) == sum(
                star_loss(star, word) for _, star in entries)
            old_rows += len(rows)
    return moves, checks, old_rows


def full_prints(rng):
    prime = 61
    exterior = []
    for j in range(30):
        a, b = 2*j+1, 2*j+2
        exterior.extend((-a if j == 15 else a, -b if j < 15 else b))
    # Each clone has degree two. After contraction its ends lie on opposite sides
    # of a simple bipartite graph, so the star incidence graph has girth at least eight.
    placements = {}
    for j in range(60):
        placements[j+1] = tuple(c*prime + (i + side*j) % prime
                                for c, side, i in product(range(2), range(2), range(prime)))
    lift = SocketLift([exterior], 4 * prime, 2, placements=placements)
    def check_graph():
        edges = set()
        for cloud in lift.clouds.values():
            for v in cloud:
                a, b = sorted(~n for n in lift.graph[v])
                assert (a // prime) % 2 != (b // prime) % 2
                assert (a, b) not in edges
                edges.add((a, b))
        assert len(edges) == 120 * prime
    check_graph()
    assert len(ball(lift.graph, [-1], len(lift.graph))) * 2 == len(lift.graph)
    switches = lift.join_components()
    assert len(switches) == 1
    check_graph()
    assert len(ball(lift.graph, [-1], len(lift.graph))) == len(lift.graph)
    entries = tuple(lift.materialize())
    rows = ordinary_rows(entries)
    pair_counts = Counter(pair for row in rows for pair in combinations(sorted(map(abs, row)), 2))
    assert max(pair_counts.values()) == 1
    pivots = {abs(row[0]) for row in rows}
    polarities = Counter(row[0] for row in rows)
    assert all(polarities[v] == polarities[-v] == 15 for v in pivots)
    for _ in range(8):
        old = {v: rng.randrange(2) for v in range(1, 61)}
        bit = rng.randrange(2)
        new = {clone: old[v] for v, cloud in lift.clouds.items() for clone in cloud}
        new.update(dict.fromkeys(pivots, bit))
        parent_rows = ordinary_rows([(0, exterior)])
        old[61] = bit
        flags = [tuple(old[abs(v)] ^ (v < 0) for v in row) for row in parent_rows]
        assert all(tuple(new[abs(v)] ^ (v < 0) for v in row) == flags[j % 30]
                   for j, row in enumerate(rows))
    coherent = {v: 0 for v in lift.graph if v > 0}
    tested = 0
    losses = []
    for raw in [coherent, {v: rng.randrange(2) for v in coherent}]:
        word = optimal_word(rows, raw)
        loss = literal_score(rows, word)
        losses.append(loss)
        assert loss == sum(star_loss(star, raw) for _, star in entries)
        repaired, spent, mean = lift.decode_exterior(raw)
        assert spent == star_loss(exterior, repaired) <= mean
        if raw is coherent:
            flags = [sum(word[abs(lit)] ^ (lit < 0) for lit in row) % 2 for row in rows]
            assert not loss and flags.count(0) == len(entries)
            assert all(flag or word[abs(p)] ^ (p < 0) for flag, (p, _, _) in zip(flags, rows))
        for decorated in (False, True):
            printed = [r for block in print_native(rows, decorated)[2] for r in block]
            shuffled, names = transformed(printed, rng)
            full = lift_named_word(rows, word, decorated)
            switched = {abs(v): full[u] ^ (v < 0) for u, v in names.items()}
            assert literal_score(shuffled, switched) == loss
            tested += len(printed)
    assert losses[1] > 0
    return len(rows), tuple(losses), tested, len(switches)


def constants_and_fallback():
    degree, a, eta = 2**27, F(147, 10**6), F(1, 2**25)
    rate = 15 * a**2 - 60 * F(694, 1000) / degree
    margin = common_price(15, F(1, 4)) - 77*eta - a - eta/15 - F(1, 15*degree) - F(3, 32)
    assert rate > F(1389, 10**11) and margin > F(47116, 10**10)
    endpoint = F(1, 4) - F(1, 2**17)
    assert common_price(15, endpoint) > F(3, 32) + a + eta/15 + F(1, 15*degree) + 10*eta
    assert endpoint/2 + 32*eta < F(1, 8) - 4*eta
    for stars in (1, 73, 2**400):
        copies, length, budget = parameters(stars)
        assert not copies % degree and copies >= (stars + 1)**4
        assert length >= 4 and degree**(8 * (length + 1)) > copies
        assert 16 * degree**(length + 3) < copies and rate * stars * copies >= 4
        assert 64 * degree**(length + 1) * stars <= budget <= eta * stars * copies
        assert 4 * length * budget <= copies
    for d in (2, 8, 34):
        rows = list(fixed_yes(d))
        zero = {abs(v): 0 for row in rows for v in row}
        degrees = Counter(abs(v) for _, a, b in rows for v in (a, b))
        assert set(degrees.values()) == {d} and literal_score(rows, zero) == 0
        assert all(sum(v < 0 for v in row) % 2 == 1 for row in rows)
        assert max(Counter(pair for row in rows for pair in combinations(sorted(map(abs, row)), 2)).values()) == 1
    class Reject:
        def getrandbits(self, bits):
            return (1 << bits) - 1
    assert not bounded_shuffle([1, 1, 2], Reject(), 4)
    return float(rate), float(margin), float(common_price(15, endpoint)), length


if __name__ == "__main__":
    print("Uniform layouts, clone-word costs and total four-cycles", exhaustive_sockets())
    print("Exposures, exact conditional ranges and saturated ranges", exposure_and_switches())
    print("Short-cycle switches, per-word switch prices and true rows", graph_repairs())
    print("Joined full old rows, losses, microscopic evaluations and joins", full_prints(Random(430122)))
    print("Uniform rate, strict margin, reverse endpoint and large-size girth", constants_and_fallback())
