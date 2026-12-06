"""Exact graph, gate, and full numbered-word checks for both half-clique parities."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from random import Random

from check_shared_negations_on_matching_products import negations, pack
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from fair_coin_circuits_for_named_matching_witnesses import compile_by_rank, toeplitz_label
from named_clique_witnesses_on_ordinary_edge_permissions import (
    CliqueCatalogue, bits_of, catalogue_isolator, edge_vectors, exact_rank_table, positive_native_word,
)


def read(values, wires, position):
    return sum(((values[wire] >> position) & 1) << i for i, wire in enumerate(wires))


def exact_circuit(catalogue):
    edges = len(catalogue.edges)
    answers = [catalogue.first(graph) for graph in range(1 << edges)]
    ranks = exact_rank_table(catalogue)
    circuit, outputs, levels, comparisons = compile_by_rank(edges, catalogue.vertices, ranks, answers)
    ambient = comb(catalogue.vertices-catalogue.target+2, 2)
    assert levels == ambient and len(negations(circuit)) == (ambient-1).bit_length()
    for start in range(0, len(answers), 1024):
        keys = list(range(start, min(len(answers), start+1024)))
        values = circuit.evaluate(pack(keys, edges), (1 << len(keys))-1)
        assert all(read(values, outputs, i) == answers[g] for i, g in enumerate(keys))
    return circuit, outputs, (len(answers), comparisons, levels, len(negations(circuit)), len(circuit.gates))


def cover_certificates():
    prime = 65537
    checks = 0
    for w in range(3, 12):
        for k in range(2, w+1):
            cat = CliqueCatalogue(w, k)
            vectors = edge_vectors(cat, prime)
            for cover in combinations(range(1, w+1), w-k):
                polynomial = [1]
                for c in cover:
                    following = [0]*(len(polynomial)+1)
                    for i, a in enumerate(polynomial):
                        following[i] -= c*a
                        following[i+1] += a
                    polynomial = following
                padded = [0, *polynomial, 0]
                form = [padded[i+1]*padded[j] - padded[i]*padded[j+1]
                        for i, j in combinations(range(w-k+2), 2)]
                for (u, v), vector in zip(cat.edges, vectors):
                    literal = (v-u)*prod((u+1-c)*(v+1-c) for c in cover)
                    paired = sum(x*y for x,y in zip(form, vector)) % prime
                    assert paired == literal % prime
                    assert (paired == 0) == (u+1 in cover or v+1 in cover)
                    checks += 1
    return checks


def all_free_edges(catalogue):
    fixed, free = catalogue.all_but_two_anchors()
    k = catalogue.target
    anchor = (1 << (k-2))-1
    checked = omit = 0
    for mask in range(1 << len(free)):
        graph = fixed | bits_of(e for i, e in enumerate(free) if mask >> i & 1)
        live = catalogue.live(graph)
        assert bool(live) == bool(mask)
        for a in live:
            chosen = catalogue.words[a]
            spare = [i for i in range(k-2, catalogue.vertices) if chosen >> i & 1]
            assert len(spare) >= 2
            erase = catalogue.edge_index[tuple(spare[:2])]
            smaller = graph ^ (1 << erase)
            assert catalogue.requirements[a] & smaller != catalogue.requirements[a]
            if mask.bit_count() > 1:
                other = next(e for e in free if e != erase and smaller >> e & 1)
                repair = anchor | bits_of(catalogue.edges[other])
                need = catalogue.requirements[catalogue.words.index(repair)]
                assert smaller & need == need
            omit += (chosen & anchor != anchor)
            checked += 1
    return 1 << len(free), checked, omit


def oblivious_pairs(catalogue):
    base, pairs = catalogue.paired_graph()
    r = len(pairs)
    edges = catalogue.edge_index
    baseline = catalogue.first(base)
    weighted = Fraction()
    tests = hit_checks = 0
    for t in range(r+1):
        for past in product((0, 1), repeat=t):
            erased = bits_of(edges[0, pairs[i][v]] for i, v in enumerate(past))
            graph = base ^ erased
            live = catalogue.live(graph)
            expected = []
            for future in product((0, 1), repeat=r-t):
                word = 1 | bits_of(pairs[i][1-v] for i, v in enumerate((*past, *future)))
                expected.append(word)
            assert sorted(expected) == sorted(catalogue.words[i] for i in live)
            if t < r:
                weighted += Fraction(baseline in expected, r*(1 << t))
                deletions = [graph ^ (1 << edges[0, v]) for v in pairs[t]]
                for i in live:
                    assert sum(g & catalogue.requirements[i] == catalogue.requirements[i]
                               for g in deletions) == 1
                    hit_checks += 1
            tests += 1
    assert weighted == 2*(1-Fraction(1, 1 << r))/r
    return tests, hit_checks, str(weighted)


def make_tapes(candidates, coin_bits, trials):
    rng = Random(37009)
    b = 1+(candidates-1).bit_length()
    tapes = []
    for _ in range(1 << coin_bits):
        hashes = []
        for _ in range(trials):
            diagonal = rng.getrandbits(2*b-1)
            offset = rng.getrandbits(b)
            hashes.append(tuple(toeplitz_label(b, diagonal, offset, i) for i in range(candidates)))
        tapes.append(hashes)
    return tapes


def expected_witness(live, words, tape):
    if not live:
        return 0
    b = 1+(len(words)-1).bit_length()
    scale = 1+(len(live)-1).bit_length()
    for labels in tape:
        group = [i for i in live if labels[i] < 1 << (b-scale)]
        if len(group) == 1:
            return words[group[0]]
    return 0


def check_fair_circuit(catalogue, h, trials):
    E = len(catalogue.edges)
    tapes = make_tapes(len(catalogue.words), h, trials)
    present = [catalogue.live(g) for g in range(1 << E)]
    expected = [expected_witness(options, catalogue.words, tape) for tape in tapes for options in present]
    circuit, outputs = catalogue_isolator(E, catalogue.requirements, catalogue.words,
                                          catalogue.vertices, tapes)
    wins = Counter()
    for start in range(0, len(expected), 512):
        keys = list(range(start, min(start+512, len(expected))))
        values = circuit.evaluate(pack(keys, E+h), (1 << len(keys))-1)
        for i, key in enumerate(keys):
            word = read(values, outputs, i)
            graph = key & ((1 << E)-1)
            assert word == expected[key]
            assert not word or any(word == catalogue.words[j] for j in present[graph])
            wins[graph] += bool(word)
    minimum = min(wins[i] for i, options in enumerate(present) if options)
    maximum_rank = (2*trials+1)*(1+(len(catalogue.words)-1).bit_length()+h) + 2*trials
    assert len(negations(circuit)) == maximum_rank.bit_length()
    return circuit, outputs, (len(expected), len(circuit.gates), len(negations(circuit)),
                               str(Fraction(minimum, len(tapes))))


def omit_two_ranks(catalogue):
    """Compress ten exact clique ranks to eight by omitting s and 4+s for two fair bits s."""
    E = len(catalogue.edges)
    base = exact_rank_table(catalogue)
    assert max(base) == 9
    original = [catalogue.first(g) for g in range(len(base))]
    ranks, words = [], []
    for seed in range(4):
        for a, word in zip(base, original):
            ranks.append(a-(a>seed)-(a>4+seed))
            words.append(0 if a in (seed, 4+seed) else word)
    circuit, outputs, levels, comparisons = compile_by_rank(E+2, catalogue.vertices, ranks, words)
    successes = Counter()
    for start in range(0, len(words), 1024):
        keys = list(range(start, min(start+1024, len(words))))
        values = circuit.evaluate(pack(keys, E+2), (1 << len(keys))-1)
        for i, key in enumerate(keys):
            word = read(values, outputs, i)
            assert word == words[key]
            successes[key & ((1 << E)-1)] += bool(word)
    histogram = Counter(successes[g] for g, word in enumerate(original) if word)
    assert min(histogram) == 3 and len(negations(circuit)) == 3 and levels == 8
    return circuit, outputs, (len(words), comparisons, len(circuit.gates), dict(histogram))


def physical_words(catalogue, circuit, outputs):
    w, k = catalogue.vertices, catalogue.target
    E = len(catalogue.edges)
    host = PermissionHost(w, k)
    prior = len(negations(circuit))
    full, representatives = positive_native_word(circuit, host, outputs)
    assert len(negations(circuit)) == prior
    paired, pairs = catalogue.paired_graph()
    branch = paired ^ (1 << catalogue.edge_index[0, pairs[0][0]])
    fixed, free = catalogue.all_but_two_anchors()
    samples = [paired, branch, fixed, fixed | (1 << free[0]), fixed | bits_of(free)]
    # One public ordering of the input names is changed independently of the graphs.
    order = list(range(w))
    Random(3947+w).shuffle(order)
    samples = [catalogue.edge_mask((order[u], order[v]) for i, (u,v) in enumerate(catalogue.edges)
                                   if g >> i & 1) for g in samples]
    keys = [g | (seed << E) for g in samples for seed in range(1 << (circuit.inputs-E))]
    values = circuit.evaluate(pack(keys, circuit.inputs), (1 << len(keys))-1)
    checks = abstain = literals = 0
    covered = set()
    for i, key in enumerate(keys):
        graph = key & ((1 << E)-1)
        chosen = read(values, outputs, i)
        if (graph, chosen) in covered:
            continue
        covered.add((graph, chosen))
        actual = bytearray((values[wire] >> i) & 1 for wire in full)
        assert chosen == bits_of(v for v, site in enumerate(representatives) if actual[site])
        if not chosen:
            assert not any(actual)
            abstain += 1
            continue
        selected = [v+1 for v in range(w) if chosen >> v & 1]
        ref = host.lift(selected) + bytearray(3*E)
        assert ref == actual and len(selected) == k
        rows = [*host.clauses, *host.printed_permissions([graph >> j & 1 for j in range(E)])]
        assert all(any(actual[abs(lit)] == (lit > 0) for lit in row) for row in rows)
        checks += 1
        literals += len(rows)
    assert all(not catalogue.live(g) or any(a == g and b for a, b in covered) for g in samples)
    return checks, abstain, len(full)-1, literals, len(set(representatives)), prior


if __name__ == "__main__":
    print("independent polynomial cover/edge evaluations", cover_certificates(), flush=True)
    for w in range(3, 7):
        for k in range(2, w+1):
            cat = CliqueCatalogue(w, k)
            circuit, outputs, check = exact_circuit(cat)
            print("exact w, k, graphs, cube covers, ranks, NOTs, gates", w, k, *check, flush=True)
            if w == 6 and k == 3:
                print("even physical words/abstentions/sites/clause replays/ports/NOTs",
                      physical_words(cat, circuit, outputs), flush=True)
    for w in range(5, 9):
        cat = CliqueCatalogue(w, (w+1)//2)
        print("all core masks, checked deletions, words omitting a core vertex", w, *all_free_edges(cat))
    for w in range(5, 15):
        cat = CliqueCatalogue(w, (w+1)//2)
        print("pair prefixes, named fair hits, single frozen clique mass", w, *oblivious_pairs(cat))
    for w, h, trials in ((4, 2, 5), (5, 3, 8)):
        cat = CliqueCatalogue(w, (w+1)//2)
        circuit, outputs, check = check_fair_circuit(cat, h, trials)
        print("paid circuit w, coin wires, trials, joint masks, gates, NOTs, worst success",
              w, h, trials, *check, flush=True)
        if w == 5:
            print("odd physical words/abstentions/sites/clause replays/ports/NOTs",
                  physical_words(cat, circuit, outputs), flush=True)
    cat = CliqueCatalogue(6, 3)
    circuit, outputs, check = omit_two_ranks(cat)
    print("side-six paid three-NOT circuit, joint words, comparisons, gates, valid tape counts", *check)
    print("side-six three-NOT complete words/abstentions/sites/clause replays/ports/NOTs",
          physical_words(cat, circuit, outputs), flush=True)
