"""Check literal four-site forests, sharp query counts and shared-name controls."""

from collections import Counter
from itertools import combinations
from random import Random

import networkx as nx


def span(masks):
    values = {0}
    for mask in masks:
        values |= {x ^ mask for x in values}
    return values


def chain(size):
    """Paired original ternary rows per mark, with a full 30-row star at each leaf."""
    pairs = [list(range(3*i, 3*i+4)) for i in range(size)]
    counts = Counter(x for p in pairs for x in p)
    leaves = sorted(x for x, c in counts.items() if c == 1)
    next_site = max(counts)+1
    targets = []
    for x in leaves:
        names = [x, *range(next_site, next_site+59)]
        next_site += 59
        targets.append(names)
    return pairs, targets


def forest_certificate(piece, queried):
    graph = nx.Graph()
    for pivot, sites in enumerate(piece + queried):
        for row in range(len(sites)//2):
            r = ("row", pivot, row)
            graph.add_edge(r, ("pivot", pivot))
            graph.add_edge(r, ("exterior", sites[2*row]))
            graph.add_edge(r, ("exterior", sites[2*row+1]))
    assert nx.is_forest(graph)
    rank = {}
    for component in nx.connected_components(graph):
        root = min(component)
        rank.update(nx.single_source_shortest_path_length(graph, root))
    children = []
    for x, y in graph.edges:
        assert abs(rank[x]-rank[y]) == 1
        children.append(max((x, y), key=rank.get))
    assert len(set(children)) == len(children) < len(graph.nodes)
    return graph.number_of_edges()


def projections():
    comparisons = edges = 0
    for n in range(1, 10):
        marks, queried = chain(n)
        leaves = [q[0] for q in queried]
        assert len(leaves) == 2*n+2
        edges += forest_certificate(marks, queried)
        masks = [sum(1 << x for x in names) for names in marks]
        full = span(masks)
        face = sum(1 << x for x in leaves)
        assert {x for x in full if x & ~face == 0} == {0, face}
        for i in leaves:
            assert all(x == 0 or x & ~(face ^ (1 << i)) for x in full)
            comparisons += len(full)
        # Reversing a selected central row exchanges the signs of exactly one
        # full-face equation. Test every central marking and empty residuals.
        for k in range(1 << n):
            active = [masks[i] for i in range(n) if k >> i & 1]
            observed = face | masks[0]
            local = {x for x in span(active) if x & ~observed == 0}
            expected = {0, masks[0]} if k & 1 else {0}
            # All remaining marks must be on or off together; their sum lies on
            # the observed face exactly when every remaining mark is present.
            if n > 1 and k | 1 == (1 << n)-1:
                remainder = face ^ masks[0]
                expected |= {x ^ remainder for x in expected}
            assert local == expected
            comparisons += 1
    return comparisons, edges


def deletion_and_overlap():
    center, a, b = 0b1111, 0b1110001, 0b1110000010
    # One old component separates into two disjoint pieces on deletion.
    assert a & b == 0 and center & a and center & b
    for mask in range(8):
        use = [r for i, r in enumerate((center, a, b)) if mask >> i & 1]
        assert {x for x in span(use) if not x & ~center} == ({0, center} if mask & 1 else {0})
    marks = (0b01111, 0b10111)
    for u in range(2):
        for v in range(2):
            words = [w for w in range(32) if (w & marks[0]).bit_count()%2 == u
                     and (w & marks[1]).bit_count()%2 == v]
            law = Counter(w >> 3 for w in words)
            assert law == {pair: 4 for pair in range(4) if pair.bit_count()%2 == u ^ v}
    # Repeating one measured address gives two fair but identical reports.
    assert Counter((x, x) for x in (0, 1)) == {(0, 0): 1, (1, 1): 1}
    return 8, 4


def actual_affine_laws():
    """Compare literal pushforwards to reference fibers, including aliased reads."""
    rng = Random(401827)
    atoms = agree = differ = 0
    for n in range(1, 8):
        for _ in range(140):
            width = rng.randrange(1, 5)
            rows = [rng.randrange(1 << n) for _ in range(rng.randrange(n+2))]
            channels = [rng.randrange(1 << n) for _ in range(width)]
            base = rng.randrange(1 << n)
            image = span(rows)
            projected_dual = set()
            for a in range(1 << width):
                lift = 0
                for i, channel in enumerate(channels):
                    if a >> i & 1:
                        lift ^= channel
                if lift in image:
                    projected_dual.add(a)

            def read(x):
                return sum(((x & c).bit_count()%2) << i for i, c in enumerate(channels))

            observed = Counter(read(x) for x in range(1 << n)
                               if all(((x ^ base) & row).bit_count()%2 == 0 for row in rows))
            for local in ([], sorted(projected_dual), [rng.randrange(1 << width) for _ in range(2)]):
                reference = [y for y in range(1 << width)
                             if all(((y ^ read(base)) & row).bit_count()%2 == 0 for row in local)]
                equal = all(observed[y]*len(reference) == int(y in reference)*observed.total()
                            for y in range(1 << width))
                assert equal == (span(local) == projected_dual)
                agree += int(equal)
                differ += int(not equal)
                atoms += 1 << width
    # Same dual across two different affine translates is insufficient.
    assert {(0, 0), (1, 1)}.isdisjoint({(0, 1), (1, 0)})
    return atoms, agree, differ


if __name__ == "__main__":
    print("Sharp leaf and center-deletion comparisons; literal forest edges", projections())
    print("Disjoint residual subsets and signed overlap laws", deletion_and_overlap())
    print("Normalized affine atoms, equal laws and different laws", actual_affine_laws())
