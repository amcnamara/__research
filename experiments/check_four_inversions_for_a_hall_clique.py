"""Small positive-input obstructions for the side-four Hall-clique witness."""

from collections import Counter
from itertools import combinations, permutations

from check_named_hall_cliques_on_positive_cross_permissions import (
    catalogue, deletion_game, has_perfect, literal_cases, read,
)
from check_shared_negations_on_matching_products import pack
from naming_hall_cliques_on_positive_cross_permissions import hall_clique
from shared_inversions_for_maximum_cardinality_matching import change_levels

FULL = 65535
THREE_COLUMNS = 0x7777
PENDANT = 0xF777

# Keys are ordinary eight-bit vertex reports. Values are raw positive cross masks.
THREE_COLUMN_CASES = {
    115: (26486, 30503, 30566, 30567, 30580, 30582, 30583),
    55: (26231, 29303, 30326, 30327, 30580, 30582, 30583),
    31: (10103, 26471, 26486, 26487, 30580, 30582, 30583),
}
PENDANT_CASES = {
    115: (29495, 30503, 30519, 30535, 30566, 30567, 63079, 63271,
          63283, 63287, 63303, 63335, 63351),
    121: (14195, 30549, 30577, 30579, 30580, 30581, 62837, 63283,
          63345, 63347, 63348, 63349, 63351),
    55: (22359, 29047, 30039, 30071, 30535, 30551, 61815, 62807,
         62837, 62839, 63303, 63319, 63351),
    59: (30069, 30535, 30549, 30551, 30577, 30581, 62837, 63303,
         63317, 63319, 63345, 63349, 63351),
    31: (26231, 29815, 30311, 30327, 30503, 30567, 62071, 63079,
         63095, 63334, 63335, 63348, 63350, 63351),
    # This full row needs the pendant edge. Its loss leaves the six-signature host.
    248: (THREE_COLUMNS, PENDANT),
}


def cells(mask):
    return (i for i in range(16) if mask >> i & 1)


def relabel(graph, rows, columns):
    return sum(1 << (4*rows[e//4]+columns[e%4]) for e in cells(graph))


def transpose(graph):
    return sum(1 << (4*(e%4)+e//4) for e in cells(graph))


def impossible(graphs, root, top_word, cap, prices, menus):
    """An unsupported word/level label cannot occur in any legal simultaneous assignment."""
    assert root in graphs and top_word in menus[root]
    assert all(menus[g] and not g & ~root for g in graphs)
    labels = {g: {(w, level) for w in menus[g] for level in range(prices[g], cap+1)}
              for g in graphs}
    assert prices[root] <= cap
    labels[root] = {(top_word, cap)}  # Raising the terminal level to the cap is permitted.
    arcs = [(a, b) for a, b in combinations(sorted(graphs), 2) if not a & ~b]
    initial = sum(map(len, labels.values()))
    while all(labels.values()):
        previous = sum(map(len, labels.values()))
        for a, b in arcs:
            allowed = [(x, y) for x in labels[a] for y in labels[b]
                       if x[1] + int(x[0] != y[0]) <= y[1]]
            labels[a].intersection_update(x for x, _ in allowed)
            labels[b].intersection_update(y for _, y in allowed)
        if previous == sum(map(len, labels.values())):
            raise AssertionError(f"case {root}, {top_word} still has compatible labels")
    return len(arcs), initial


def root_cases(root, cases, cap, prices, menus, supports):
    """Determine all root words reached by actual label permutations of the proof."""
    by_edges = {required: word for word, required in supports.items()}
    images = {w: set() for w in cases}
    for rows in permutations(range(4)):
        for cols in permutations(range(4)):
            if relabel(root, rows, cols) == root:
                for w in cases:
                    images[w].add(by_edges[relabel(supports[w], rows, cols)])
    assert set().union(*images.values()) == set(menus[root])
    assert sum(map(len, images.values())) == len(menus[root])
    return [(w, len(images[w]), *impossible(graphs, root, w, cap, prices, menus))
            for w, graphs in cases.items()]


def full_obstruction(menus, supports):
    """Verify every labelled aligned puncture and the common-word argument for every top."""
    assert len(menus[FULL]) == 56
    copies = set()
    for rows in permutations(range(4)):
        for cols in permutations(range(4)):
            image = relabel(PENDANT, rows, cols)
            copies.update((image, transpose(image)))
    assert len(copies) == 32
    adjacent = {e: {f for f in range(16) if e != f and (e//4 == f//4 or e%4 == f%4)}
                for e in range(16)}
    aligned = set()
    permitted = {}
    for e, others in adjacent.items():
        assert len(others) == 6
        first = FULL ^ (1 << e)
        common = set(menus[first])
        for f in others:
            pair = first ^ (1 << f)
            assert any(not image & ~pair for image in copies)
            aligned.add(pair)
            common.intersection_update(menus[pair])
        endpoints = (1 << (e//4)) | (1 << (4+e%4))
        assert common == {w for w in menus[FULL] if not w & endpoints}
        permitted[e] = common
    assert len(aligned) == 48
    compared = 0
    for top in menus[FULL]:
        required = set(cells(supports[top]))
        reached = {min(required)}
        while reached != required:
            expanded = reached | {f for e in reached for f in adjacent[e] & required}
            assert expanded != reached
            reached = expanded
        common = set.intersection(*(permitted[e] for e in reached))
        assert not common
        compared += len(required)
    return len(copies), len(aligned), len(menus[FULL]), compared


def zero_on_no(menus):
    program = hall_clique(4)
    circuit = program.circuit
    assert circuit.ops.count(2) == len(circuit.inversions) == 4
    counts = Counter()
    table = []
    for first in range(0, FULL+1, 256):
        graphs = list(range(first, first+256))
        values = circuit.evaluate(pack(graphs, 16), (1 << len(graphs))-1)
        for i, g in enumerate(graphs):
            w = read([rails[0] for rails in program.vertices], values, i)
            yes = not has_perfect(4, FULL ^ g)
            assert yes == bool(menus[g])
            if yes:
                assert w in menus[g]
            else:
                assert w == 0
            table.append(w)
            counts[yes] += 1
    levels = change_levels(table)
    graph = FULL
    chain = []
    while graph and table[graph]:
        if not chain or table[chain[-1]] != table[graph]:
            chain.append(graph)
        graph = next(h for e in cells(graph) for h in [graph ^ (1 << e)]
                     if levels[graph] == levels[h] + bool(table[h] & ~table[graph]))
    assert len(chain) == 1+levels[FULL] == 10
    return (len(circuit.ops), program.levels, counts[True], counts[False]), chain


if __name__ == '__main__':
    prices, menus = deletion_game(4, all_prices=True)
    assert prices[FULL] == 8 and deletion_game(3)[0] == 5
    supports = {word: required for required, word in catalogue(4)}
    print('three-column orbit sizes, comparable pairs and initial labels',
          root_cases(THREE_COLUMNS, THREE_COLUMN_CASES, 5, prices, menus, supports))
    prices[THREE_COLUMNS] = 6  # Proved for every selector by the preceding cases.
    print('pendant orbit sizes, comparable pairs and initial labels',
          root_cases(PENDANT, PENDANT_CASES, 6, prices, menus, supports))
    print('pendant relabellings, aligned pairs, top words and marked first deletions',
          full_obstruction(menus, supports))
    counts, chain = zero_on_no(menus)
    print('four-NOT array size, decoder levels and YES/NO totals', counts, flush=True)
    print('ten distinct positive outputs on a descending raw chain', chain)
    for isolates in (1, 2):
        print('native cases', isolates, literal_cases(4, isolates, chain), flush=True)
