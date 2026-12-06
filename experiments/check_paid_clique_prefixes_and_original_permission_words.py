"""Optimal paired-prefix success and independent scoring of the original clique gate words."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random

from check_last_feasible_cliques_and_fixed_host_priorities import requirements
from check_named_clique_witnesses_on_ordinary_edge_permissions import exact_circuit, omit_two_ranks
from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from fair_coin_circuits_for_named_matching_witnesses import compile_by_rank
from named_clique_witnesses_on_ordinary_edge_permissions import CliqueCatalogue, positive_native_word


def values_on(circuit, keys):
    """Each bit column is a complete input. The four allowed gate types are decoded directly."""
    full = (1 << len(keys)) - 1
    wires = [sum(1 << j for j, x in enumerate(keys) if x >> i & 1) for i in range(circuit.inputs)]
    for table, args in circuit.gates:
        if not args:
            assert table in (0, 1)
            value = full if table else 0
        elif len(args) == 1:
            assert table == 1
            value = full ^ wires[args[0]]
        else:
            assert len(args) == 2 and table in (8, 14)
            a, b = (wires[i] for i in args)
            value = a & b if table == 8 else a | b
        wires.append(value)
    return wires


def output_word(wires, outs, position):
    return sum(((wires[o] >> position) & 1) << j for j, o in enumerate(outs))


def not_count(circuit):
    return sum(table == 1 and len(args) == 1 for table, args in circuit.gates)


def paired_prefixes(r, q):
    limit = 1 << q
    ranks, answers = [], []
    for mask in range(1 << (2*r)):
        d = sum(not (mask >> (2*i) & 1) for i in range(r))
        ranks.append(max(0, limit - 1 - d))
        answer = 1
        for i in range(r):
            which = 0 if mask >> (2*i) & 1 else 1
            if not mask >> (2*i+which) & 1:
                answer = 0
                break
            answer |= 1 << (1+2*i+which)
        answers.append(0 if d >= limit else answer)
    circuit, outputs, _, _ = compile_by_rank(2*r, 2*r+1, ranks, answers)
    assert not_count(circuit) <= q
    keys = range(len(answers))
    wires = values_on(circuit, keys)
    assert all(output_word(wires, outputs, i) == word for i, word in enumerate(answers))
    successes = hits = terminal = stages = 0
    for choices in product((0, 1), repeat=r):
        mask = (1 << (2*r)) - 1
        for i, erase in enumerate(choices):
            word = answers[mask]
            if word:
                assert word & 1 and word.bit_count() == r + 1
                for j in range(r):
                    ports = (word >> (2*j+1)) & 3
                    assert ports in (1, 2) and mask >> (2*j) & ports
                successes += 1
                hits += (word >> (1+2*i+erase)) & 1
            stages += 1
            mask ^= 1 << (2*i+erase)
        terminal += bool(answers[mask])
    wanted = Fraction(2 * sum(min(i, limit) * comb(r, i) for i in range(r+1)), r * (1 << r))
    assert Fraction(successes, stages) == wanted and successes == 2 * hits
    assert (successes == stages) == (limit >= r)
    assert (terminal == 1 << r) == (limit > r)
    return len(answers), stages, wanted


def permission_graph(rows, edge_count):
    """Evaluate each actual signed suffix at a selected edge and all private fillings."""
    largest = max(max(abs(a), abs(b), abs(c)) for a, b, c in rows)
    base = largest - 3 * edge_count
    packets = defaultdict(list)
    for row in rows:
        m = max(map(abs, row))
        if m > base:
            packets[(m-base-1)//3].append(row)
    graph = 0
    record = []
    for i in range(edge_count):
        block = packets[i]
        assert len(block) == len(set(map(frozenset, block))) == 8
        public, = {abs(v) for row in block for v in row if abs(v) <= base}
        sign_row, = [row for row in block if -public in row]
        names = [base+1+3*i+j for j in range(3)]
        assert set(names) == {abs(v) for row in block for v in row if abs(v) > base}
        legal = []
        for bits in product((0, 1), repeat=3):
            values = {public: 1, **dict(zip(names, bits))}
            if all(any(values[abs(v)] == (v > 0) for v in row) for row in block):
                legal.append(bits)
        assert legal in ([], [(0, 0, 0)])
        graph |= bool(legal) << i
        record.append((sign_row, names[0]))
    return graph, record


def loss(rows, word):
    return sum(word[abs(a)] != (a > 0) and word[abs(b)] != (b > 0)
               and word[abs(c)] != (c > 0) for a, b, c in rows)


def sample_masks(n):
    edges = list(combinations(range(n), 2))
    index = {e: 1 << i for i, e in enumerate(edges)}
    all_bits = (1 << len(edges)) - 1
    anchored = sum(index[e] for e in edges if e[0] == 0)
    paired = sum(index[e] for e in edges if e[1] < 5 and e not in ((1, 2), (3, 4)))
    sharp = all_bits ^ index[0, 1] if n == 5 else 6011
    return [0, all_bits, anchored, anchored | index[n-2, n-1], paired,
            paired ^ index[0, 2] ^ index[0, 3], sharp]


def original_received(n):
    k = (n+1)//2
    edges, words, needs = requirements(n, k)
    cat = CliqueCatalogue(n, k)
    constructor = exact_circuit if n == 5 else omit_two_ranks
    circuit, outs, _ = constructor(cat)
    paid = not_count(circuit)
    assert paid == 3
    E = len(edges)
    graph_mask = (1 << E) - 1
    named_law = Counter()
    answers = []
    for start in range(0, 1 << circuit.inputs, 1024):
        keys = range(start, min(start+1024, 1 << circuit.inputs))
        wires = values_on(circuit, keys)
        for j, key in enumerate(keys):
            g = key & graph_mask
            word = output_word(wires, outs, j)
            first = next((w for w, need in zip(words, needs) if g & need == need), 0)
            assert word in (0, first)
            answers.append(word)
            if first:
                named_law[g] += bool(word)
            else:
                assert not word
    histogram = Counter(named_law.values())
    if n == 6:
        assert histogram == {3: 26963, 4: 16}
    else:
        assert set(histogram) == {1}
    host = PermissionHost(n, k)
    full, reps = positive_native_word(circuit, host, outs)
    assert not_count(circuit) == paid
    counts = Counter()
    for sample, original in enumerate(sample_masks(n)):
        rows = [*host.clauses, *host.printed_permissions([(original >> j) & 1 for j in range(E)])]
        Random(95401+n*281+sample).shuffle(rows)
        for j in range(0, len(rows), 4079):
            rows[j] = tuple(reversed(rows[j]))
        graph, packet = permission_graph(rows, E)
        assert graph == original
        keys = [graph | (s << E) for s in range(1 << (circuit.inputs - E))]
        wires = values_on(circuit, keys)
        previous = set()
        for position, key in enumerate(keys):
            named = output_word(wires, outs, position)
            assert named == answers[key]
            if named in previous:
                continue
            previous.add(named)
            physical = bytes((wires[o] >> position) & 1 for o in full)
            if not named:
                assert not any(physical)
                counts["zero vectors"] += 1
                continue
            assert sum(physical[site] << i for i, site in enumerate(reps)) == named
            copied = set()
            for site, slot in enumerate(host.fields, 1):
                if slot < len(host.slot_labels):
                    parent = host.slot_labels[slot]
                    if 1 <= parent <= n:
                        assert physical[site] == (named >> (parent-1)) & 1
                        copied.add(parent)
            assert len(copied) == n and named.bit_count() == k and not loss(rows, physical)
            counts["complete words"] += 1
            counts["named bits"] += len(physical) - 1
            need = needs[words.index(named)]
            first_edge = (need & -need).bit_length() - 1
            row, sign = packet[first_edge]
            assert -sign in row and graph >> first_edge & 1
            location = rows.index(row)
            rows[location] = tuple(sign if v == -sign else v for v in row)
            changed, _ = permission_graph(rows, E)
            assert changed == graph ^ (1 << first_edge) and (changed & need) != need
            assert loss(rows, physical) == 1
            counts["literal clauses incl sign controls"] += 2 * len(rows)
            rows[location] = row
    print("physical parity, fair tapes on feasible inputs, output totals",
          n, sorted(histogram.items()), dict(counts), flush=True)


def prepaid_permission_complements():
    """Supply the opposite signs as four extra independent wires restricted to correct pairs."""
    n, k = 6, 3
    edges, words, needs = requirements(n, k)
    edge_bit = {e: 1 << j for j, e in enumerate(edges)}
    switches = [edge_bit[e] for e in ((0, 1), (0, 4), (1, 3), (3, 4))]
    common = 6011 & ~edge_bit[0, 5] & ~sum(switches)
    named = []
    for bit in switches:
        only, = [w for w, need in zip(words, needs) if (common | bit) & need == need]
        named.append(only)
    circuit = Circuit(8)
    still_available = circuit.gate(1, ())
    selected = [circuit.gate(0, ())] * n
    for i, word in enumerate(named):
        enabled = circuit.gate(8, (still_available, i))
        for v in range(n):
            if word >> v & 1:
                selected[v] = circuit.gate(14, (selected[v], enabled))
        still_available = circuit.gate(8, (still_available, 4+i))
    host = PermissionHost(n, k)
    full, _ = positive_native_word(circuit, host, selected)
    assert not not_count(circuit)
    keys = [i | ((15 ^ i) << 4) for i in range(16)]
    values = values_on(circuit, keys)
    clauses = 0
    for i in range(16):
        physical = bytes((values[o] >> i) & 1 for o in full)
        if not i:
            assert not any(physical)
            continue
        graph = common | sum(b for j, b in enumerate(switches) if i >> j & 1)
        word = output_word(values, selected, i)
        assert word == named[(i & -i).bit_length()-1]
        rows = [*host.clauses, *host.printed_permissions([int(bool(graph & (1 << j)))
                                                           for j in range(len(edges))])]
        assert not loss(rows, physical)
        clauses += len(rows)
    print("prepaid sign rails, charged NOTs, complete nonzero words, literal clauses",
          len(keys), not_count(circuit), 15, clauses, flush=True)


if __name__ == "__main__":
    totals = Counter()
    for r in range(1, 7):
        for q in range(4):
            keys, charged, optimum = paired_prefixes(r, q)
            totals.update(gate_inputs=keys, charged_prefixes=charged)
            if r == 4:
                print("four pairs, NOT budget and exact single-stage success", q, optimum, flush=True)
    print("positive paired-layout gate and path tests", dict(totals), flush=True)
    for n in (5, 6):
        original_received(n)
    prepaid_permission_complements()
