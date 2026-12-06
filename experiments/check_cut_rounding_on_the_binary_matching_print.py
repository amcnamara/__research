"""Price actual compact, exact-five and native words on a three-shore asymmetric example."""

from itertools import product
from random import Random

import networkx as nx

from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import complete_native
from check_unrestricted_faults_on_the_four_even_rainbow_triples import anchored_cost, cost
from compiling_cubic_exact_one_to_signed_rainbow_sat import regularize_five
from fixed_gauge_rainbow_sat_from_bounded_three_dimensional_matching import matching_image, regular_word
from five_use_sat_with_the_received_majority_rainbow_gauge import PORT, fixed_block, shifted
from inverting_the_fifteen_copy_fixed_phase_matching_print import low_loss_word
from rounding_unrestricted_binary_matching_words_on_the_received_sat_print import (
    repair_chart, repair_numbered_word, round_compact, round_labels,
)


SHORES = (
    ((5,9),(2,8),(7,10),(1,11),(0,6),(3,4)),
    ((1,7),(3,6),(8,9),(4,11),(0,2),(5,10)),
    ((7,8),(3,9),(0,11),(2,4),(1,10),(5,6)),
)
LABELS = ((1,1),(0,1),(1,1),(1,1),(1,2),(0,2),(0,1),(0,0),(1,2),(0,1),(0,2),(0,2))


def source(shores):
    columns = [{v: i for i, edge in enumerate(shore) for v in edge} for shore in shores]
    triples = tuple(tuple(col[v] for col in columns) for v in sorted(columns[0]))
    return matching_image(tuple(tuple(range(len(s))) for s in shores), triples)


def mixed_block(a, b, sheet):
    block = fixed_block(2)
    def compatible(u):
        return all((u[j] if t else u[1-j]) == c for j, (t,c) in enumerate((a,b)))
    k, level = min(product(range(2), range(3)), key=lambda p: sum(
        u[0] != u[1] and u[p[0]] == p[1] and not compatible(u) for u in block.root_names))
    level = (level+sheet) % 3
    bits = [0] + [int(u[k] == level) for u in block.phases]
    for j, (t,c) in enumerate((a,b)):
        bank = [int(pair[t] == (c+sheet) % 3) for pair in PORT]
        bits[10+12*j:22+12*j] = bank*2
    for u in block.root_names:
        if u[k] == level and any(bits[abs(x)] != (x > 0) for x in block.tasks[u]):
            for offset in range(3):
                v = shifted(u, offset)
                bits[block.root_names[v]] = 1
                for site in block.guard_sites[v]:
                    bits[site] = 1
    assert cost(block.rows, bits) == anchored_cost(a,b)
    return bits[1:]


def mixed_regular(image, copies):
    result = {}
    levels = []
    for s in range(3):
        word = {}
        for (u,v), names in zip(image.source, image.names, strict=True):
            for site, bit in zip(names, mixed_block(LABELS[u], LABELS[v], s), strict=True):
                assert word.setdefault(site, bit) == bit
        for site, bit in word.items():
            for index in range(5):
                result[copies[site,s,index]] = bit
        levels.append(word)
    return result, levels


def hide(rows, words, seed):
    names = sorted(words[0])
    rng = Random(seed)
    moved = names.copy()
    rng.shuffle(moved)
    switch = {v: rng.getrandbits(1) for v in names}
    rename = dict(zip(names, moved, strict=True))
    received = [tuple(rename[abs(x)]*(-1 if (x<0) ^ switch[abs(x)] else 1)
                      for x in reversed(r)) for r in rows]
    rng.shuffle(received)
    return received, [{rename[v]: b ^ switch[v] for v,b in word.items()} for word in words]


def asymmetric():
    graph = nx.Graph(e for shore in SHORES for e in shore)
    assert len(graph.edges) == 18 and nx.is_connected(graph) and not nx.is_bipartite(graph)
    assert sum(1 for _ in nx.algorithms.isomorphism.GraphMatcher(graph,graph).isomorphisms_iter()) == 1
    cuts = [(sum(b[u] == b[v] for u,v in graph.edges), b) for b in product(range(2), repeat=12)]
    h, optimum = min(cuts)
    assert h == 2 and sum(c == h for c,_ in cuts) == 2
    image = source(SHORES)
    compact = tuple(image.rows())
    rows, copies = regularize_five(compact)
    mixed, levels = mixed_regular(image,copies)
    scopes = dict(enumerate(image.source))
    cut = round_compact(scopes, dict(enumerate(image.names)), levels[0])
    naive = {v: cut.labels.get(v, (0,0))[0] for v in graph}
    assert sum(naive[u] == naive[v] for u,v in graph.edges) == 11
    assert len(cut.labels) == 6 and cut.weak_cost == 19 and 2*cut.old_cost <= 19
    assert cost(rows, mixed) == 285
    best, charged = regular_word(image, copies, optimum)
    assert charged == 60
    rng = Random(4629)
    damaged = {v: bit ^ (rng.randrange(40) == 0) for v,bit in mixed.items()}
    received, (trial, honest, perturbed) = hide(rows, (mixed, best, damaged), 14021)
    assert len(received) == 191700

    # The public repair sees only the signed list and the mixed physical bits.
    mixed_result = repair_numbered_word(received, trial)
    chart, _, prior_word, prior = low_loss_word(received)
    assert cost(received, prior_word) == prior == 180
    assert mixed_result.output_cost == 60
    for label, before, repaired in (
        ("mixed", trial, mixed_result),
        ("optimal", honest, repair_chart(chart, honest)),
        ("perturbed", perturbed, repair_chart(chart, perturbed)),
    ):
        initial = cost(received, before)
        assert 30*h <= repaired.output_cost == cost(received, repaired.word) <= initial
        assert 30*repaired.old_cost == repaired.output_cost <= repaired.unpadded_input_cost
        if label == "optimal":
            assert initial == repaired.output_cost == 60
        if label == "perturbed":
            assert (initial, repaired.unpadded_input_cost, repaired.output_cost) == (2836, 1784, 120)
        if label != "perturbed":
            native = [complete_native(received, repaired.word, d) for d in (False, True)]
            assert [n[2] for n in native] == [repaired.output_cost]*2
            print(label, "repaired full native words", native, flush=True)
        print(label, "given full / unpadded / repaired / old cut",
              initial, repaired.unpadded_input_cost, repaired.output_cost, repaired.old_cost, flush=True)
    print("asymmetric graph, h / simple unflipped cut / old public incumbent", h, 11, prior, flush=True)
    # Fair signs on entirely untouched vertices are independent, also on
    # parallel edges. Every deterministic one-coin tie goes to zero.
    parallel = {0:(0,1), 1:(0,1), 2:(0,2), 3:(1,3)}
    assert round_labels(parallel, {}) == ({0:0,1:1,2:1,3:0}, 0, 4)


def disconnected():
    k4 = (((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2)))
    shores = tuple(tuple(shore)+tuple((u+4,v+4) for u,v in shore) for shore in k4)
    image = source(shores)
    compact = tuple(image.rows())
    rows, copies = regularize_five(compact)
    better = (1,1,0,0)*2
    worse = (1,0,0,0)*2
    w0, _ = regular_word(image, copies, better)
    w1, _ = regular_word(image, copies, worse)
    part = {}
    for (u,v), names in zip(image.source, image.names, strict=True):
        assert (u//4) == (v//4)
        for name in names:
            assert part.setdefault(name,u//4) == u//4
    mixed = {site: (w0 if index == part[v] else w1)[site] for (v,_,index), site in copies.items()}
    received, (trial,) = hide(rows, (mixed,), 2197)
    answer = repair_numbered_word(received, trial)
    assert (answer.old_cost, answer.output_cost, cost(received, answer.word)) == (4,120,120)
    assert (answer.unpadded_input_cost, cost(received, trial)) == (168,168)
    print("two components, best globally aligned cut 5, separate cuts 4, ordinary",
          answer.unpadded_input_cost, answer.output_cost, flush=True)


def rings():
    # Retain five K4 edges per cell. Replace the other edge (0,1) by a
    # matching of links from role 0 in each cell to role 1 of its successor.
    bipartitions = tuple(product(range(2), repeat=4))
    transfer = [[min(sum(bits[u] == bits[v] for u,v in
                        ((2,3),(0,2),(1,3),(0,3),(1,2))) + (last == bits[1])
                     for bits in bipartitions if bits[0] == end)
                 for end in range(2)] for last in range(2)]
    paths = [[0, 10000], [10000, 0]]
    for size in range(1, 65):
        paths = [[min(paths[i][j]+transfer[j][k] for j in range(2))
                  for k in range(2)] for i in range(2)]
        assert min(paths[0][0],paths[1][1]) == size + size % 2
    size = 3
    shores = [[],[],[]]
    for i in range(size):
        v = 4*i
        shores[0].extend(((v,4*((i+1)%size)+1),(v+2,v+3)))
        shores[1].extend(((v,v+2),(v+1,v+3)))
        shores[2].extend(((v,v+3),(v+1,v+2)))
    image = source(shores)
    regular, copies = regularize_five(tuple(image.rows()))
    selected = tuple((i % 2) ^ int(j >= 2) for i in range(size) for j in range(4))
    word, expected = regular_word(image, copies, selected)
    received, (trial,) = hide(regular, (word,), 6216)
    repaired = repair_numbered_word(iter(received), trial)
    assert expected == cost(received, trial) == cost(received, repaired.word) == 120
    assert repaired.old_cost == 4
    print("64 ring lengths, three cells on", len(received), "literal rows, exact", expected, flush=True)


if __name__ == "__main__":
    asymmetric()
    disconnected()
    rings()
