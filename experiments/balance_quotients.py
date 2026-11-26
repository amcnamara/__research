"""Check binary balance periods and vertex- and shore-quotient claims."""

from collections import Counter
from itertools import combinations, product
from random import Random


def span(vectors):
    space = {0}
    for v in vectors:
        space |= {u ^ v for u in space}
    return space


def enumerate_masks(n, arcs):
    even = {}
    balanced = set()
    for mask in range(1 << len(arcs)):
        div = [0] * n
        for j, (u, v) in enumerate(arcs):
            if mask >> j & 1:
                div[u] += 1
                div[v] -= 1
        if all(not (x % 2) for x in div):
            even[mask] = tuple(x // 2 for x in div)
            if not any(div):
                balanced.add(mask)
    return even, balanced


def matroid_blocks(even):
    """Recover circuits as the minimal nonempty even supports."""
    circuits = []
    edge_count = max(even).bit_length()
    partition = [{e} for e in range(edge_count)]
    for mask in sorted(set(even) - {0}, key=int.bit_count):
        if any(c & mask == c for c in circuits):
            continue
        circuits.append(mask)
        incident = [part for part in partition if any(mask & (1 << e) for e in part)]
        partition = [part for part in partition if part not in incident]
        partition.append(set().union(*incident))
    return [sum(1 << e for e in part) for part in partition]


def test_graph(n, arcs):
    even, balanced = enumerate_masks(n, arcs)
    periods = {p for p in balanced if all((p ^ f) in balanced for f in balanced)}
    assert periods == span(matroid_blocks(even))
    assert span(balanced) == set(even)
    ins = [[j for j, (_, v) in enumerate(arcs) if v == i] for i in range(n)]
    outs = [[j for j, (u, _) in enumerate(arcs) if u == i] for i in range(n)]
    assert all(len(i) == len(o) == 2 for i, o in zip(ins, outs))
    defects = 0
    for x, half_div in even.items():
        for i, ((a, b), (d, e)) in enumerate(zip(ins, outs)):
            first = ((x >> a) ^ (x >> b)) & 1
            second = ((x >> a) ^ (x >> d)) & 1
            assert ((first, second) == (0, 1)) == bool(half_div[i])
            defects += bool(half_div[i])
    for u, v in combinations(range(n), 2):
        false_after_merge = any(set(i for i, z in enumerate(d) if z) == {u, v}
                                for d in even.values())
        mincut = min(sum(1 for a, b in arcs if shore >> a & 1 and not (shore >> b & 1))
                     for shore in range(1 << n) if shore >> u & 1 and not (shore >> v & 1))
        assert false_after_merge == (mincut >= 2)
    return Counter(graphs=1, even=len(even), balanced=len(balanced),
                   exposed_vertex_defects=defects, pair_quotients=n*(n-1)//2)


def doubled_cycle(n):
    return [(i, (i+1) % n) for i in range(n) for _ in range(2)]


def check_doubled_cycles():
    words = 0
    for n in range(2, 10):
        q = (n-1).bit_length()
        images = set()
        for z in product(range(2), repeat=n):
            d = [z[i] - z[i-1] for i in range(n)]
            images.add(sum((v % 2) << i for i, v in enumerate(d)))
            weights = [sum(v for i, v in enumerate(d) if i >> j & 1) for j in range(q)]
            assert any(weights) == bool(any(d))
            words += 1
        assert images == {s for s in range(1 << n) if s.bit_count() % 2 == 0}
    return words


def digon_chain(r):
    arcs = []
    # Consecutive modules subdivide the two different forward arcs for their joints.
    for i in range(r):
        a, b = 2*i, 2*i+1
        via = [2*r+i-1 if i else None, 2*r+i if i+1 < r else None]
        for joint in via:
            if joint is None:
                arcs.append((a, b))
            else:
                arcs.extend([(a, joint), (joint, b)])
        arcs.extend([(b, a), (b, a)])
    return 3*r-1, arcs


def check_modules():
    for r in range(1, 4):
        n, arcs = digon_chain(r)
        even, balanced = enumerate_masks(n, arcs)
        assert len(even) == 8**r and len(balanced) == 6**r
        assert len(matroid_blocks(even)) == r
        actual = set(even.values())
        expected = {tuple(y for z in signs for y in (z, -z)) + (0,)*(r-1)
                    for signs in product((-1, 0, 1), repeat=r)}
        assert actual == expected
    return 3


def check_query_complete_subsets():
    # Preserving all translates of each defining hole suffices. Exhaust every
    # possible accepted set on the eight even masks of one digon module.
    n, arcs = digon_chain(1)
    even, feasible = enumerate_masks(n, arcs)
    points = sorted(even)
    incoming = [e for e, (_, v) in enumerate(arcs) if v == 0]
    outgoing = [e for e, (u, _) in enumerate(arcs) if u == 0]
    a, b = incoming
    d = outgoing[0]
    def query(x):
        return (((x >> a) ^ (x >> b)) & 1, ((x >> a) ^ (x >> d)) & 1)
    answers = {query(x) for x in feasible}
    periods = {t for t in points if {x ^ t for x in feasible} == feasible}
    complete = 0
    for selected in range(1 << len(points)):
        sample = {x for j, x in enumerate(points) if selected >> j & 1}
        if {query(x) for x in sample} == answers:
            assert sample <= feasible
            assert all(t in periods or {x ^ t for x in sample} != sample for t in points)
            complete += 1
    assert complete == 27
    return complete


def main():
    rng = Random(737)
    stats = Counter()
    for n in range(1, 7):
        for _ in range(24):
            # Two permutations give a two-in/two-out digraph, including parallel arcs and loops.
            permutations = [rng.sample(range(n), n) for _ in range(2)]
            arcs = [(i, permutation[i]) for permutation in permutations for i in range(n)]
            stats.update(test_graph(n, arcs))
    print('Eulerian graph checks', dict(stats))
    print('Doubled cycle even-bundle words:', check_doubled_cycles())
    print('Independent signed-defect module chains:', check_modules())
    print('Complete representatives among all 256 digon mask subsets:', check_query_complete_subsets())


if __name__ == '__main__':
    main()
