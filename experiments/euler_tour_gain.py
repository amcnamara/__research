"""Compare direct binary flows to every oriented Euler tour on small graphs."""
from random import Random


def add(a, b, sign=1):
    return tuple((x + sign*y) % 4 for x,y in zip(a,b))


def main():
    rng = Random(1711)
    tours = masks = 0
    for trial in range(104):
        n = 1 + trial % 5
        vertices = list(range(n))*2
        rng.shuffle(vertices)
        arcs = list(zip(vertices, vertices[1:]+vertices[:1]))
        k = 1 + trial % 3
        labels = [tuple(rng.randrange(2) for _ in range(k)) for _ in arcs]
        full = (1<<len(arcs))-1
        zero = (0,)*k
        total = zero
        for label in labels:
            total = add(total, label)
        feasible = set()
        for mask in range(full+1):
            net = [0]*n
            b = zero
            for e,(i,j) in enumerate(arcs):
                if mask >> e & 1:
                    net[i] += 1
                    net[j] -= 1
                    b = tuple(x^y for x,y in zip(b,labels[e]))
            if not any(net):
                feasible.add(tuple((x-2*y)%4 for x,y in zip(total,b)))
            masks += 1
        gains = set()
        def walk(v, remaining, gain):
            nonlocal tours
            if remaining == 0:
                assert v == 0
                gains.add(gain)
                tours += 1
            for e,(i,j) in enumerate(arcs):
                if not remaining >> e & 1:
                    continue
                rest = remaining ^ (1<<e)
                if i == v:
                    walk(j,rest,add(gain,labels[e]))
                if j == v:
                    walk(i,rest,add(gain,labels[e],-1))
        walk(0,full,zero)
        assert gains == feasible
    packing_checks()
    print(f"104 Eulerian tour graphs, {masks} binary masks, {tours} oriented Euler tours.")


def expand(space, charge):
    return space | {value ^ charge for value in space}


def inspect_packing(arcs, weights):
    n = 1 + max(v for arc in arcs for v in arc)
    limit = 1 << len(arcs)
    charges = [0] * limit
    balanced = set()
    image = {0}
    circuits = []
    for mask in range(limit):
        degree = [0] * n
        net = [0] * n
        adjacency = [set() for _ in range(n)]
        for i, (u, v) in enumerate(arcs):
            if mask & (1 << i):
                charges[mask] ^= weights[i]
                degree[u] += 1
                degree[v] += 1
                net[u] += 1
                net[v] -= 1
                adjacency[u].add(v)
                adjacency[v].add(u)
        if not any(net):
            balanced.add(mask)
        if any(d % 2 for d in degree):
            continue
        image.add(charges[mask])
        support = {v for v in range(n) if degree[v]}
        if not support or max(degree) > 2:
            continue
        seen = {next(iter(support))}
        while True:
            larger = seen.union(*(adjacency[v] for v in seen))
            if larger == seen:
                break
            seen = larger
        if seen == support:
            circuits.append(mask)

    all_charges = {charges[f] for f in balanced}
    ranks = [0, 0]
    families = 0

    def visit(packing, used, space, start):
        nonlocal families
        families += 1
        rank = len(packing)
        ranks[0] = max(ranks[0], rank)
        if all(c in balanced for c in packing):
            ranks[1] = max(ranks[1], rank)
        # Flipping all arcs of C preserves Eulerian balance iff C is directed
        # in the current orientation. A circuit has exactly two such readings.
        coherent = {f for f in balanced if all(f ^ c in balanced for c in packing)}
        assert coherent
        origin = min(coherent)
        complement = ((limit - 1) ^ used)
        residual = {charges[f] for f in balanced
                    if (origin ^ f) & ~complement == 0}
        predicted = {x ^ y for x in residual for y in space}
        assert predicted == {charges[f] for f in coherent}
        assert predicted <= all_charges <= image
        if len(space) == len(image):
            assert predicted == image
        for pos in range(start, len(circuits)):
            c = circuits[pos]
            if not c & used and charges[c] not in space:
                visit(packing + [c], used | c, expand(space, charges[c]), pos+1)

    visit([], 0, {0}, 0)
    return all_charges, ranks, families, balanced, charges


def packing_checks():
    rng = Random(2031)
    families = 0
    for trial in range(80):
        n = 1 + trial % 4
        vertices = list(range(n)) * 2
        rng.shuffle(vertices)
        arcs = list(zip(vertices, vertices[1:] + vertices[:1]))
        labels = [rng.randrange(8) for _ in arcs]
        families += inspect_packing(arcs, labels)[2]

    vertices = [1, 3, 0, 2] * 2
    arcs = list(zip(vertices, vertices[1:] + vertices[:1]))
    feasible, ranks, _, _, _ = inspect_packing(arcs, [2,1,5,1,6,6,3,4])
    assert feasible == set(range(8)) and ranks == [3, 1]

    arcs = [(1,0),(2,1),(0,2),(0,1),(1,2),(2,0)]
    feasible, ranks, _, balanced, charges = inspect_packing(arcs, [3,6,4,0,0,1])
    assert feasible == {0,1,3,5,6} and ranks[0] == 2
    for digon in (9, 18, 36):
        assert {charges[f] for f in balanced if f ^ digon in balanced} == {0,3,5,6}
    print(f"80 packing graphs, {families} independent circuit families; "
          "square rank 3 versus 1 and triangle target 1 verified.")


if __name__ == '__main__':
    main()
