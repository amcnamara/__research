"""Whole-witness changes on nested ordinary graphs sampled without consulting a selector."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from math import comb, factorial
from random import Random

from check_residue_and_shared_inverters_on_clique_permissions import layer_inverter
from check_shared_negations_on_matching_products import negations, pack
from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from forced_changes_of_named_bipartite_matching_witnesses import mask_of, ordinary_selector


def witnesses(n):
    return tuple(map(mask_of, permutations(range(n))))


def harmonic(m):
    return sum((Fraction(1, k) for k in range(1, m+1)), Fraction())


def row_rate(n):
    return (n+1)*harmonic(n) - 2*n


def row_steps(n, orders):
    """One triple (graph, deleted bit, surviving row choices) per charged step."""
    if len(orders) != n or any(sorted(order) != list(range(n)) for order in orders):
        raise ValueError("each row needs its own permutation of the columns")
    g = (1 << (n*n))-1
    free = set(range(n))
    for i, order in enumerate(orders):
        candidates = [j for j in order if j in free]
        for start, j in enumerate(candidates[:-1]):
            bit = 1 << (n*i+j)
            yield g, bit, len(candidates)-start
            g ^= bit
        free.remove(candidates[-1])


def all_row_streams(n):
    def recurse(i, g, free, past):
        if len(free) < 2:
            yield tuple(past)
            return
        for order in permutations(free):
            nxt = g
            steps = []
            for start, j in enumerate(order[:-1]):
                bit = 1 << (n*i+j)
                steps.append((nxt, bit, len(order)-start))
                nxt ^= bit
            residual = tuple(v for v in free if v != order[-1])
            yield from recurse(i+1, nxt, residual, past + steps)
    yield from recurse(0, (1 << (n*n))-1, tuple(range(n)), [])


def single_matrix_row_law(n, rng):
    """Choose the predeletion graph with rational mass proportional to the hit hazard."""
    stages = [(r, k) for r in range(n, 1, -1) for k in range(r, 1, -1)]
    if not stages:
        raise ValueError("the one-vertex host has no priced steps")
    normalizer = row_rate(n)
    denominator = factorial(n)
    roll = rng.randrange(int(normalizer*denominator))
    for index, (_, k) in enumerate(stages):
        tickets = denominator//k
        if roll < tickets:
            break
        roll -= tickets
    orders = [rng.sample(range(n), n) for _ in range(n)]
    return next(g for i, (g, _, _) in enumerate(row_steps(n, orders)) if i == index)


def priority_menu(n, order):
    """Select the first available candidate, defaulting to the last on any input."""
    target = Circuit(n*n)
    tests = [target.fold(8, (i for i in range(n*n) if (m >> i) & 1), 1) for m in order[:-1]]
    if tests:
        inv, indices = layer_inverter(len(tests), list(range(len(tests)+1)))
        # Share the one input inverter across all candidate flags.
        nodes = tests[:]
        for table, parents in inv.gates:
            nodes.append(target.gate(table, [nodes[j] for j in parents]))
        failures = [nodes[w] for w in indices]
    else:
        failures = []
    choices = [target.fold(8, failures[:i] + [test], 1) for i, test in enumerate(tests)]
    choices.append(target.fold(8, failures, 1))
    outputs = [target.fold(14, (w for w, m in zip(choices, order) if (m >> e) & 1), 0)
               for e in range(n*n)]
    return target, outputs


def row_controls():
    result = []
    rng = Random(9123)
    for n in (2, 3, 4):
        words = witnesses(n)
        streams = list(all_row_streams(n))
        mass = defaultdict(Fraction)
        histogram = Counter()
        for stream in streams:
            switches = 0
            for graph, removed, k in stream:
                old = next(w for w in words if w & ~graph == 0)
                new = next(w for w in words if w & ~(graph ^ removed) == 0)
                assert (new != old) == bool(old & removed)
                switches += new != old
                mass[graph] += Fraction(1, k*len(streams))
            histogram[switches] += 1
        law = [Fraction(1)]
        for _, _, k in streams[0]:
            extended = [Fraction(0)]*(len(law)+1)
            for j, prob in enumerate(law):
                extended[j] += prob*(k-1)/k
                extended[j+1] += prob/k
            law = extended
        assert all(p*len(streams) == histogram[j] for j, p in enumerate(law))
        assert sum(mass.values()) == row_rate(n) == sum(j*p for j, p in enumerate(law))
        assert all(single_matrix_row_law(n, rng) in mass for _ in range(160))
        graphs = list(mass)
        menu_prices = []
        rotations = [mask_of([(i+j) % n for i in range(n)]) for j in range(n)]
        priorities = rotations + [w for w in words if w not in rotations]
        for length in sorted({1, 2, min(4,len(words))}):
            menu = priorities[:length]
            circuit, outputs = priority_menu(n, menu)
            table = circuit.evaluate(pack(graphs,n*n), (1 << len(graphs))-1)
            actual = {g: sum(((table[w] >> i) & 1) << e for e, w in enumerate(outputs))
                      for i, g in enumerate(graphs)}
            for g, w in actual.items():
                expected = next((m for m in menu if not m & ~g), menu[-1])
                assert w == expected
            signatures = {g: tuple((table[w] >> i) & 1 for w in negations(circuit))
                          for i, g in enumerate(graphs)}
            q = len(negations(circuit))
            success_mass = sum(mass[g] for g, w in actual.items() if not w & ~g)
            assert success_mass <= 2**q
            for stream in streams:
                hits = Counter(signatures[g] for g, b, _ in stream if not actual[g] & ~g and actual[g] & b)
                assert max(hits.values(), default=0) <= 1
            menu_prices.append((q, str(success_mass/row_rate(n))))
        result.append((n, len(streams), str(row_rate(n)), sorted(histogram.items()), menu_prices))
    return result


def planted_chain(n, rng):
    """Uniform hidden permutation, then a uniformly shuffled list of every other edge."""
    pi = mask_of(rng.sample(range(n), n))
    edges = [1 << e for e in range(n*n) if not (pi >> e) & 1]
    rng.shuffle(edges)
    return pi, edges


def whole_posterior_trace():
    n = 3
    N = n*n
    words = witnesses(n)
    full = (1 << N)-1
    histories = defaultdict(Counter)
    hits = switches = chains = 0
    for planted in words:
        eligible = [1 << e for e in range(N) if not (planted >> e) & 1]
        for deletions in permutations(eligible):
            g = full
            for i in range(len(deletions)+1):
                histories[deletions[:i]][planted] += 1
                if i == len(deletions):
                    assert g == planted
                    break
                before = next(w for w in words if not w & ~g)
                g ^= deletions[i]
                after = next(w for w in words if not w & ~g)
                hits += bool(before & deletions[i])
                switches += before != after
            chains += 1
    for history, counts in histories.items():
        graph = full ^ sum(history)
        assert counts == {w: factorial(N-n-len(history)) for w in words if not w & ~graph}
    assert hits == switches
    return chains, len(histories), Fraction(hits,chains)


def planted_native_rates(n):
    """Exact finite hazard interval for arbitrary witnesses and the cost of fixed priority."""
    N = n*n
    words = witnesses(n)
    levels = defaultdict(lambda: [0, 0, 0, 0])
    hosts = posteriors = 0
    for g in range(1 << N):
        incl = [w for w in words if not w & ~g]
        if not incl:
            continue
        s = g.bit_count()
        sums = [sum((w & ~p).bit_count() for p in incl) for w in incl]
        counted = [len(incl), min(sums), sums[0], max(sums)]
        for i, value in enumerate(counted):
            levels[s][i] += value
        hosts += 1
        posteriors += len(incl)
    rates = [Fraction(0)]*3
    for s, (count, *sums) in levels.items():
        denominator = factorial(n)*comb(N-n,s-n)
        assert count == denominator
        if s > n:
            for j, v in enumerate(sums):
                rates[j] += Fraction(v,(s-n)*denominator)
    return hosts, posteriors, rates


def optimal_three():
    """After one K3,3 deletion the four remaining matchings each have a private edge."""
    full, words = 511, witnesses(3)
    subchains = 0
    def erase(g, options):
        nonlocal subchains
        if len(options) == 1:
            subchains += 1
            return
        for w in options:
            others = [m for m in options if m != w]
            union = 0
            for m in others:
                union |= m
            private = w & ~union
            assert private
            after = g ^ (private & -private)
            assert [m for m in words if not m & ~after] == others
            erase(after, others)
    for e in range(9):
        graph = full ^ (1 << e)
        options = [w for w in words if not w & ~graph]
        assert len(options) == 4
        erase(graph, options)
    exact = Fraction(1,3) + harmonic(4)-1
    assert exact == Fraction(17,12)
    return subchains, exact


def common_priorities_and_online_draws():
    rng = Random(81635)
    n = 3
    words = witnesses(n)
    full = (1 << (n*n))-1
    prices = []
    for _ in range(24):
        _, deletions = planted_chain(n, rng)
        g = full
        sets = [words]
        for deleted in deletions:
            g ^= deleted
            sets.append(tuple(w for w in words if not w & ~g))
        hazards = [1-Fraction(len(b),len(a)) for a,b in zip(sets,sets[1:])]
        changes = 0
        for order in permutations(words):
            outputs = [next(w for w in order if w in choices) for choices in sets]
            changes += sum(a != b for a,b in zip(outputs,outputs[1:]))
        assert Fraction(changes,factorial(len(words))) == sum(hazards)
        masses = {w: Fraction(1,len(words)) for w in words}
        for choices, expected in zip(sets[1:], hazards):
            killed = sum(p for w,p in masses.items() if w not in choices)
            assert killed == expected
            masses = {w: masses[w] + killed/len(choices) for w in choices}
            assert set(masses.values()) == {Fraction(1,len(choices))}
        assert sum(hazards) <= harmonic(len(words))-1
        prices.append(sum(hazards))
    return len(prices)*factorial(len(words)), min(prices), max(prices)


def interleaved_samples():
    rng = Random(22526)
    results = []
    for n in (8, 16, 32):
        switches = []
        for _ in range(12):
            planted, deletions = planted_chain(n,rng)
            g = (1 << (n*n))-1
            m = mask_of(ordinary_selector(n,g))
            changes = 0
            for removed in deletions:
                g ^= removed
                if m & removed:
                    m = mask_of(ordinary_selector(n,g))
                    changes += 1
                assert not (m & ~g)
            assert m == g == planted
            switches.append(changes)
        results.append((n, len(switches), min(switches), max(switches), sum(switches)))
    return results


if __name__ == "__main__":
    print("row streams, exact change laws and single-matrix circuit scores", row_controls())
    paths, prefixes, mean = whole_posterior_trace()
    print("fully interleaved streams, ordered posterior checks and mean", paths, prefixes, mean)
    for side in (2, 3, 4):
        hosts, hypotheses, rates = planted_native_rates(side)
        if side == 3:
            assert rates[1] == mean
        print("side, exact feasible hosts, compatible plants, three hazard prices", side, hosts,
              hypotheses, [str(r) for r in rates])
    print("side-three sharp minimax trajectories and value", optimal_three())
    print("common priorities and uniform resampling on fixed paths", common_priorities_and_online_draws())
    print("growing interleaved causal selections with final plant verified", interleaved_samples())
