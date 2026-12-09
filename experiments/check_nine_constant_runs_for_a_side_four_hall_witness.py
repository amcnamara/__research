"""Check the complete nine-run Hall selector and compile its actual named outputs."""

from collections import Counter, defaultdict
from functools import cache
from gzip import decompress
from hashlib import sha256
from itertools import combinations
from pathlib import Path

from check_positive_permission_lattices_for_the_side_four_hall_clique import (
    FULL, positive_menus, word_catalogue,
)
from check_residue_and_shared_inverters_on_clique_permissions import layer_flags
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from graphic_nullity_gates_for_bipartite_matching_witnesses import GateList
from naming_hall_cliques_on_positive_cross_permissions import HallProgram, native_wires


def children(graph):
    remaining = graph
    while remaining:
        edge = remaining & -remaining
        remaining ^= edge
        yield graph ^ edge


def certified_selector():
    packed = Path(__file__).with_name('side_four_hall_nine_run_selector.bin.gz')
    selected = decompress(packed.read_bytes())
    assert len(selected) == FULL + 1
    assert sha256(selected).hexdigest() == 'aca9b657dda7ff622e53b3c13326cefec11033aac97bc6abc2ef071a5bdcd34d'
    words, needed = word_catalogue()
    menu = positive_menus(needed)
    index = {word: i for i, word in enumerate(words)}
    rank = bytearray(len(selected))
    covers = 0
    for graph, word in enumerate(selected):
        if not menu[graph]:
            assert word == 0
            continue
        assert word in index and menu[graph] & (1 << index[word])
        best = 1
        for lower in children(graph):
            if rank[lower]:
                covers += 1
                best = max(best, rank[lower] + (word != selected[lower]))
        rank[graph] = best
    histogram = Counter(rank)
    assert [histogram[i] for i in range(10)] == [37823, 10568, 6885, 3738, 2848, 2089, 1074, 400, 100, 11]
    assert max(rank) == 9 and covers == 182272
    chain = [0xffff, 0xfffe, 0xfff8, 0xfff0, 0xffe0, 0xffc0, 0xfec0, 0xfcc0, 0xecc0]
    assert [selected[g] for g in chain] == [55, 242, 236, 62, 110, 124, 236, 248, 206]
    assert all(lower & ~upper == 0 for upper, lower in zip(chain, chain[1:]))
    print('Positive covers, nonempty rank classes and a longest chain', covers, sorted(histogram.items()),
          [(hex(g), selected[g]) for g in chain], flush=True)
    return selected, rank


def compile_selector(selected, rank):
    circuit = GateList(16)

    @cache
    def inclusion(graph):
        if graph == 0:
            return circuit.one
        edge = graph & -graph
        return circuit.both(inclusion(graph ^ edge), edge.bit_length() - 1)

    starts = [defaultdict(list) for _ in range(10)]
    for graph, level in enumerate(rank):
        if level and all(rank[lower] < level for lower in children(graph)):
            starts[level][selected[graph]].append(inclusion(graph))
    per_level = [{word: circuit.fold(14, wires, 0) for word, wires in local.items()} for local in starts[1:]]
    thresholds = [circuit.one, *(circuit.fold(14, local.values(), 0) for local in per_level[1:])]
    flags = layer_flags(circuit, thresholds, list(range(9)))
    reports = defaultdict(list)
    for flag, local in zip(flags, per_level, strict=True):
        for word, enabled in local.items():
            reports[word].append(circuit.both(flag, enabled))
    present = {word: circuit.fold(14, wires, 0) for word, wires in reports.items()}
    vertices = tuple(tuple(circuit.fold(14, (wire for word, wire in present.items() if word >> i & 1 == bit), 0)
                           for bit in (1, 0)) for i in range(8))
    return HallProgram(circuit, vertices, 9, 0, 0)


def named_outputs(program, selected):
    circuit = program.circuit
    assert len(circuit.inversions) == circuit.ops.count(2) == 4
    batch = 256
    universe = (1 << batch) - 1
    for start in range(0, len(selected), batch):
        graphs = range(start, start + batch)
        inputs = [sum((g >> e & 1) << j for j, g in enumerate(graphs)) for e in range(16)]
        values = circuit.evaluate(inputs, universe)
        for i, (yes, no) in enumerate(program.vertices):
            expected_yes = sum((selected[g] >> i & 1) << j for j, g in enumerate(graphs))
            expected_no = sum((bool(selected[g]) and not (selected[g] >> i & 1)) << j for j, g in enumerate(graphs))
            assert values[yes] == expected_yes and values[no] == expected_no
    print('Circuit gates, shared inverters and named rail comparisons', len(circuit.ops), circuit.inversions,
          16 * len(selected), flush=True)


def original_rows(graph, isolates, selected, rank):
    program = compile_selector(selected, rank)
    host = PermissionHost(8 + isolates, 5)
    wires = native_wires(program, host)
    values = program.circuit.evaluate([graph >> e & 1 for e in range(16)], 1)
    bits = bytes(values[w] for w in wires)
    chosen = {i + 1 for i in range(8) if selected[graph] >> i & 1}
    assert bits == host.lift(chosen) + bytearray(3 * len(host.permissions))
    assert len(program.circuit.inversions) == 4
    permitted = [int(b < 8 and (a // 4 == b // 4 or graph >> (4 * a + b - 4) & 1))
                 for a, b in combinations(range(8 + isolates), 2)]
    private = list(host.printed_permissions(permitted))
    for block in (host.clauses, private):
        assert all(any(bits[abs(literal)] == (literal > 0) for literal in clause) for clause in block)
    print('Numbered input, isolates, selected vertices, named bits, satisfied clauses and word SHA-256',
          hex(graph), isolates, sorted(chosen), len(bits) - 1, len(host.clauses) + len(private),
          sha256(bits).hexdigest(), flush=True)


if __name__ == '__main__':
    word_table, run_table = certified_selector()
    named_outputs(compile_selector(word_table, run_table), word_table)
    for graph, isolates in [(FULL, 1), (0xfec0, 2)]:
        original_rows(graph, isolates, word_table, run_table)
