"""Exact measured joint laws, quantum causal cones and two literal correlated printers."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product

from arithmetic_routing_and_numbered_native_rows import IndexedNativePrint
from check_coded_inputs_for_the_physical_gap import proper_loss, xor_packet
from coded_inputs_for_the_physical_gap import connected_header
from quantum_queries_for_writing_the_physical_gap import parallel_parity, parallel_residue


def measured_words():
    sources = {}
    header = connected_header((1, 2, 3))
    packet = xor_packet(2)
    flags = list(product((0, 1), repeat=2))
    for a, b in flags:
        source = header + packet[a] + packet[b]
        assert min(proper_loss(source, x) for x in range(32)) == 2 * (a ^ b)
        sources[a, b] = source
    out = []
    for decorated in (False, True):
        tables = [IndexedNativePrint(sources[v], decorated) for v in flags]
        first = tables[0]
        totals = [0, 0]
        distinct = actual = 0
        for group in range(first.groups):
            g = [p.group(group) for p in tables]
            axis = None
            if g[0] != g[1]:
                axis = 1
                assert g[0] == g[2] and g[1] == g[3]
            elif g[0] != g[2]:
                axis = 0
                assert g[0] == g[1] and g[2] == g[3]
            else:
                assert g[0] == g[3]
                continue
            distinct += 1
            for slot in range(16):
                block = 16 * group + slot
                letters = [p.ordinary_clause(block) for p in tables]
                penalty = 3 * sum(a != b for a, b in zip(letters[0], letters[1 << (1-axis)]))
                totals[axis] += penalty
                if slot == 0:
                    checked = 0
                    for j in range(first.block_size):
                        index = block * first.block_size + j
                        rows = [p.row(index) for p in tables]
                        assert sorted((rows[0], rows[3])) == sorted((rows[1], rows[2]))
                        checked += rows[0] != rows[1 << (1-axis)]
                        actual += 4
                    assert checked == penalty
        for p in tables:
            assert p.anchor == first.anchor and p.rows == first.rows
        loss_gap = Fraction(3, 2**27)
        assert Fraction(min(totals), first.rows) > loss_gap
        out.append((first.groups, first.rows, distinct, tuple(totals), actual,
                    Fraction(min(totals), first.rows)))
    return out


# Three output rows measure wires 0, 1 and 3. The first node is a common
# preparation. Two pairs of local processors then exchange genuine quantum wires.
MEASURED = (0, 1, 3)
NODES = ((0, 1, 2, 3), (0, 1), (2, 3), (0, 2), (1, 3))
READS = (1, 1, 2, 1, 2)
BASE = tuple(-1 if i == 15 else int(i in (0, 5, 10)) for i in range(16))


def cone(node, *, forwards):
    wires = set(NODES[node])
    selected = {node}
    indices = range(node + 1, len(NODES)) if forwards else range(node - 1, -1, -1)
    for i in indices:
        if wires.intersection(NODES[i]):
            wires.update(NODES[i])
            selected.add(i)
    return tuple(sorted(selected)), sum(1 << j for j, wire in enumerate(MEASURED) if wire in wires)


def hadamard(state, wire):
    step = 1 << wire
    return tuple(state[i ^ step] - state[i] if i & step else state[i] + state[i ^ step]
                 for i in range(len(state)))


@cache
def phase_addresses(node, turn, n):
    return tuple((sum(((basis >> wire) & 1) << a for a, wire in enumerate(NODES[node]))
                  + 2 * node + turn) % n for basis in range(16))


def run_node(state, node, x, n):
    wires = NODES[node]
    for turn in range(READS[node]):
        state = hadamard(state, wires[turn % len(wires)])
        address = phase_addresses(node, turn, n)
        state = tuple(-v if (x >> address[i]) & 1 else v for i, v in enumerate(state))
        # A local CNOT permutes basis states without changing the common norm.
        first, last = wires[0], wires[-1]
        state = tuple(state[i ^ (1 << last)] if i & (1 << first) else state[i]
                      for i in range(16))
        state = hadamard(state, wires[-1 - turn % len(wires)])
    return state


def run(words, n, selected):
    state = BASE
    for i in selected:
        state = run_node(state, i, words[i], n)
    return state


def norm(state):
    return sum(v * v for v in state)


def delta2(left, right):
    assert norm(left) == norm(right)
    return Fraction(sum((a - b)**2 for a, b in zip(left, right)), norm(left))


def measure(state):
    counts = [0] * (1 << len(MEASURED))
    for basis, v in enumerate(state):
        label = sum(((basis >> wire) & 1) << j for j, wire in enumerate(MEASURED))
        counts[label] += v * v
    return counts


def potentials(d):
    # Integral dual potentials suffice for unit edge lengths on the output cube.
    values = [0]
    result = []

    def extend():
        site = len(values)
        if site == 1 << d:
            result.append(tuple(values))
            return
        earlier = [values[site ^ (1 << j)] for j in range(d) if site & (1 << j)]
        for v in range(max(earlier) - 1, min(earlier) + 2):
            values.append(v)
            extend()
            values.pop()

    extend()
    return result


def squared_fourier_energy(images, budget, n):
    length = len(images)
    den = norm(images[0])
    modes = [list(v) for v in images]
    for j in range(n):
        step = 1 << j
        for s in range(length):
            if s & step:
                continue
            a, b = modes[s], modes[s ^ step]
            modes[s] = [v + w for v, w in zip(a, b)]
            modes[s ^ step] = [v - w for v, w in zip(a, b)]
    energy = [norm(v) for v in modes]
    assert sum(energy) == length**2 * den
    assert all(not w for s, w in enumerate(energy) if s.bit_count() > budget)
    edge = sum(sum((v - w)**2 for v, w in zip(images[x], images[x ^ (1 << i)]))
               for x in range(length) for i in range(n))
    assert edge * length == 4 * sum(s.bit_count() * w for s, w in enumerate(energy))
    for pair in combinations(range(n), 2):
        hidden = sum(1 << i for i in pair)
        outside_variance = 0
        for x in range(length):
            if x & hidden:
                continue
            local = [images[x], images[x ^ hidden], images[x ^ (1 << pair[0])],
                     images[x ^ (1 << pair[1])]]
            means = list(map(sum, zip(*local)))
            outside_variance += sum((4 * a - b)**2 for word in local for a, b in zip(word, means))
        assert length * outside_variance == 16 * sum(w for s, w in enumerate(energy) if s & hidden)
    return sum(w > 0 for w in energy)


def quantum_hybrids(n):
    vertices = range(1 << n)
    stages = range(len(NODES))
    before = []
    after = []
    modes = 0
    for j in stages:
        history = cone(j, forwards=False)[0]
        past = [run((x,)*len(NODES), n, history[:-1]) for x in vertices]
        active = [run_node(v, j, x, n) for x, v in enumerate(past)]
        prior = sum(READS[i] for i in history[:-1])
        modes += squared_fourier_energy(past, prior, n)
        modes += squared_fourier_energy(active, prior + READS[j], n)
        before.append(past)
        after.append(active)
    dual = potentials(len(MEASURED))
    compared = edges = nonzero = 0
    for x in vertices:
        for i in range(n):
            y = x ^ (1 << i)
            if y < x:
                continue
            words = [y]*len(NODES)
            old = run(words, n, stages)
            law_y = measure(old)
            charged = Fraction(0)
            for j in stages:
                old_law = measure(old)
                words[j] = x
                new = run(words, n, stages)
                new_law = measure(new)
                reach = cone(j, forwards=True)[1]
                for outside in set(z & ~reach for z in range(len(old_law))):
                    assert sum(a - b for z,(a,b) in enumerate(zip(old_law, new_law))
                               if z & ~reach == outside) == 0
                tv = Fraction(sum(abs(a-b) for a,b in zip(old_law, new_law)), 2 * sum(old_law))
                changed_local = run_node(before[j][x], j, y, n)
                cost = delta2(changed_local, after[j][x])
                assert delta2(old, new) == cost and tv**2 <= cost
                charged += reach.bit_count() * tv
                compared += 1
                old = new
            law_x = measure(old)
            optimal = Fraction(max(sum(f*(a-b) for f,a,b in zip(phi, law_x, law_y)) for phi in dual),
                               sum(law_x))
            assert optimal <= charged
            nonzero += optimal > 0
            edges += 1
    assert nonzero
    return len(dual), edges, nonzero, compared, modes


def transcript_conditioned_vectors():
    n = 6
    vertices = range(1 << n)
    branch = [sum((i+1)*((x >> i) & 1) for i in range(n)) % 3 for x in vertices]
    masks = (0, 21, 42)
    states = [[run((x ^ mask,)*len(NODES), n, (0, 1)) for x in vertices] for mask in masks]
    den = norm(states[0][0])
    pairs = unmatched = cases = 0
    for sites in combinations(range(n), 3):
        hidden = sum(1 << i for i in sites)
        localized = [0, 0, 0]
        matched_deviation = [0, 0]
        for outside in vertices:
            if outside & hidden:
                continue
            completions = [x for x in vertices if x & ~hidden == outside]
            for s, images in enumerate(states):
                mean_sum = list(map(sum, zip(*(images[x] for x in completions))))
                deviation = {x: sum((8*v-u)**2 for v,u in zip(images[x], mean_sum))
                             for x in completions}
                localized[s] += sum(deviation.values())
                sides = defaultdict(list)
                for x in completions:
                    if branch[x] == s:
                        sides[x.bit_count() % 2].append(x)
                for side in (0, 1):
                    matched_deviation[side] += sum(deviation[x] for x in sides[side])
                for x,y in zip(sides[0], sides[1]):
                    assert 64 * den * delta2(images[x], images[y]) <= 2*(deviation[x]+deviation[y])
                    pairs += 1
                unmatched += abs(len(sides[0]) - len(sides[1]))
                cases += 1
        assert all(v <= sum(localized) for v in matched_deviation)
    assert 2*pairs + unmatched == len(vertices)*20 and pairs and unmatched
    return cases, pairs, unmatched


def tree_tests():
    tests = 0
    for n in range(1, 10):
        for word in product((0, 1), repeat=n):
            for k, b in ((1, 2), (2, 3), (3, 2)):
                mark, rounds = parallel_parity(word, k, b)
                assert mark == sum(word) % 2
                assert 2*k*b**rounds >= n and (not rounds or 2*k*b**(rounds-1) < n)
                forms = tuple(3*i - n for i in range(n))
                r, d = parallel_residue(word, forms, 5, k, b)
                assert r == sum(a*v for a,v in zip(forms, word)) % 5
                assert k*b**d >= n and (not d or k*b**(d-1) < n)
                tests += 2
    return tests


def coherent_parity_readout():
    tests = 0
    for n in range(2, 10):
        # Each site flips its GHZ phase conditional on its own input.
        for weight in range(n + 1):
            sign = (-1) ** weight
            state = tuple(1 if i == 0 else sign if i == (1 << n)-1 else 0
                          for i in range(1 << n))
            for j in range(n):
                state = hadamard(state, j)
            assert all(v*v == (4 if i.bit_count() % 2 == weight % 2 else 0)
                       for i, v in enumerate(state))
            for i in range(1 << n):
                for j in range(n):
                    if not i & (1 << j):
                        assert state[i]**2 + state[i ^ (1 << j)]**2 == 4
                        tests += 1
    return tests


if __name__ == "__main__":
    print("Exact queried trees:", tree_tests())
    print("Proper GHZ marginal atoms:", coherent_parity_readout())
    print("Quantum dual potentials, cube edges, unequal laws, hybrid transitions, Fourier modes:",
          [quantum_hybrids(n) for n in (4, 6)])
    print("Fixed exterior/branch vector tests, coupled pairs and unmatched endpoints:",
          transcript_conditioned_vectors())
    print("All printed groups, rows, changed groups, two packet distances, literal rows, joint cost:",
          measured_words())
