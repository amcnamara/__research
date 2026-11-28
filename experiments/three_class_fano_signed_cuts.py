"""Recover coherent Fano words using the signed graph of summed orientation costs."""

import argparse
import json
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path

from cubic_source_contractions import find_pins, minimum_cut_word, signing
from high_load_fano_ports import PrintedSharing, diamond_rows, graph_components
from shared_fano_nae_exteriors import minimum_orientation, wire_packets


def cost_graph(model):
    labels = graph_components([(j.left, j.right) for j in model.joins])
    groups = defaultdict(list)
    for j in model.joins:
        groups[labels[j.left]].append(j)
    constant = 0
    weights = Counter()
    for joins in groups.values():
        roots = sorted({u for j in joins for u in (j.u, j.v)})
        if len(roots) > 3:
            raise ValueError("a sharing component touches more than three free core classes")
        scale = 8 // (1 << len(roots))
        for bits in product((0, 1), repeat=len(roots)):
            x = dict(zip(roots, bits))
            bad = [(j.left, j.right) for j in joins if x[j.u] ^ x[j.v] != j.parity]
            loss = minimum_orientation(bad)[1]
            constant += scale * loss
            for i, j in combinations(roots, 2):
                weights[i, j] += scale * loss * (1 if x[i] == x[j] else -1)
    return constant, {e: w for e, w in weights.items() if w}


def ground_word(vertices, weights):
    index = {site: i for i, site in enumerate(vertices)}
    edges = [(index[u], index[v], w) for (u, v), w in weights.items()]
    demands = [(u, v, int(w > 0)) for u, v, w in edges]
    n = len(vertices)
    pins = sorted(find_pins(n, demands))
    gauge = signing(set(range(n)) - set(pins), demands)
    best = None
    for bits in product((0, 1), repeat=len(pins)):
        fixed = dict(zip(pins, bits))
        offset = gauge | fixed
        polynomial = Counter()
        for i, j, w in edges:
            value = -w if offset[i] != offset[j] else w
            polynomial[()] += value
            if i not in fixed:
                polynomial[i,] -= 2 * value
            if j not in fixed:
                polynomial[j,] -= 2 * value
            if i not in fixed and j not in fixed:
                polynomial[i, j] += 4 * value
        score, switched = minimum_cut_word(n, polynomial)
        if best is None or score < best[0]:
            word = {s: fixed[i] if i in fixed else gauge[i] ^ switched[i]
                    for i, s in enumerate(vertices)}
            best = score, word
    return best[0], best[1], len(pins)


def optimize(model):
    score, weights = cost_graph(model)
    labels = graph_components(list(weights))
    by_component = defaultdict(dict)
    for edge, w in weights.items():
        by_component[labels[edge[0]]][edge] = w
    cores = dict.fromkeys(model.cores, 0)
    width = 0
    for pairs in by_component.values():
        sites = sorted({v for edge in pairs for v in edge})
        value, assignment, pins = ground_word(sites, pairs)
        score += value
        cores.update(assignment)
        width = max(width, pins)
    word, loss = model.complete(cores)
    assert 8 * loss == score
    return word, loss, width


def controls():
    edges = list(product(range(1, 4), range(4, 7)))
    rows = []
    for z, (i, j) in enumerate(edges, start=7):
        rows.extend([(z, i, j), (-z, i, j)])
    rows.append((1, 4, 2))
    model = PrintedSharing(diamond_rows(15, rows))
    assert len(rows) > 15
    assert optimize(model)[1:] == (0, 1)
    # On the positive Fano plane all seven triangles survive, with positive optimum.
    fano = [tuple(1+(i+j)%7 for j in (0, 1, 3)) for i in range(7)]
    other = PrintedSharing(diamond_rows(7, fano))
    assert optimize(other)[1:] == (1, 5)
    # These K4,4 identifications have coherent minimum two for either class parity.
    joins = [((0, 4+i), (1, 4+j), -1 if i < 2 else 1) for i, j in product(range(4), repeat=2)]
    for seed in (None, 27, 183):
        assert optimize(PrintedSharing(wire_packets(2, joins, seed)))[1:] == (2, 0)
    comparisons = 0
    for instance in (model, other):
        constant, pairs = cost_graph(instance)
        active = sorted({v for j in instance.joins for v in (j.u, j.v)})
        # Vary every participating bit on the seven-site example and a selected eight on K3,3.
        for bits in product(range(2), repeat=min(8, len(active))):
            cores = dict.fromkeys(instance.cores, 0)
            cores.update(zip(active, bits))
            energy = constant + sum(w * (1 if cores[i] == cores[j] else -1)
                                    for (i, j), w in pairs.items())
            assert energy == 8 * instance.complete(cores)[1]
            comparisons += 1
    return comparisons


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", type=Path, help="JSON signed triples on the printed Fano chain")
    args = parser.parse_args()
    if args.rows:
        word, loss, pins = optimize(PrintedSharing(json.loads(args.rows.read_text())))
        print(json.dumps({"coherent_loss": loss, "largest_deletion": pins, "word": word}))
    else:
        print(f"{controls()} effective energies agreed with reconstructed literal native losses.")
        print("K3,3 control: 19 ternary costs, 15 classes, one deletion, zero loss.")
        print("Fano-plane control: five deletions, one unavoidable native failure.")
        print("Three labeled and switched K4,4 controls recovered both unavoidable failures.")
