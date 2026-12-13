"""Independent literal, transfer and rank checks on mixed coupled sign blocks."""

from collections import Counter
from itertools import product
from random import Random

from centroid_factors_of_refactored_sat_joins import FactoredJoin
from check_centroid_factors_of_refactored_sat_joins import Print, legal, matrix
from linear_couplings_of_hidden_quadratic_sat_factors import CoupledJoin, Couplings, prefix_tree
from semilinear_shift_grouping import bits, independent, linear


def printed(n, mode, flip=False, seed=1947):
    """No polar, grouping, basis, order or sign dictionary is returned to the solver."""
    rng = Random(seed)
    step = 3 if mode in ("cycle", "pair") else 2
    inputs = tuple(range(1, step*n+1))
    dim = 3*n if mode == "cycle" else 2*n if mode == "pair" else n
    outputs = tuple(range(len(inputs)+1, len(inputs)+dim+1))
    labels = inputs+outputs
    p = Print(labels)
    p.begin()
    for u, z in zip(inputs, outputs):
        p.parity([u, z])
    p.begin()
    change = matrix(len(inputs), rng)
    variables = [p.value([inputs[i] for i in bits(row)]) for row in change]
    residual = []
    if mode == "pair":
        a, b, c = variables[::3], variables[1::3], variables[2::3]
        # Each outgoing matrix has rank two, including the distinguished edge.
        outgoing = [(j, p.value([j, k])) for j, k in zip(a[:-1], c[:-1])]
        outgoing.append((p.value([a[-1], b[-1], c[-1]]), b[-1]))
        for i in range(n):
            u, v = outgoing[i-1]
            residual.extend([p.value([p.mul(a[i], b[i]), u]),
                             p.value([p.mul(-a[i], c[i]), v], int(flip and i == n-1))])
    elif mode == "cycle":
        a, b, c = variables[::3], variables[1::3], variables[2::3]
        for i in range(n):
            source = p.site()
            p.parity([source, b[i-1]], int(flip and i == 0))
            residual.extend([p.value([p.mul(a[i], b[i]), source]),
                             -p.mul(a[i], c[i]),
                             p.value([p.mul(b[i], c[i]), source])])
    else:
        a, b = variables[::2], variables[1::2]
        for i in range(n):
            if mode == "chain":
                foreign = a[i-1:i] if i else []
            elif mode == "dense":
                foreign = a[:i]+b[i+1:]
            elif mode == "single":
                foreign = a if i else []
            else:
                assert mode == "none"
                foreign = []
            residual.append(p.value([p.mul(a[i], b[i]), *foreign], int(flip and i == 0)))
    for x, z, row in zip(inputs, outputs, matrix(dim, rng)):
        p.parity([x, z, *(residual[i] for i in bits(row))])
    for rows in p.blocks:
        rng.shuffle(rows)
    return tuple(rng.sample(labels, len(labels))), p.blocks


def dense_count(n, flip=False):
    # For a prefix, state p is XOR of earlier a and s is XOR of remaining b.
    table = {(0, s): 1 for s in range(2)}
    for i in range(n):
        updated = Counter()
        for (p, s), count in table.items():
            for a, b in product(range(2), repeat=2):
                if a*b ^ p ^ s ^ b == int(i == 0 and flip):
                    updated[p ^ a, s ^ b] += count
        table = updated
    return table[0, 0] + table[1, 0]


def aggregate_control(n):
    # Guess A = XOR of all first coordinates. First row fixes ab=0,
    # later rows fix ab=A. The last index in the table is the actual XOR.
    total = 0
    for guess in range(2):
        table = [1, 0]
        for i in range(n):
            out = [0, 0]
            for a, b in product(range(2), repeat=2):
                if a*b == (guess if i else 0):
                    for r in range(2):
                        out[a ^ r] += table[r]
            table = out
        total += table[guess]
    return total


def inspect(n, mode, flip, target):
    labels, blocks = printed(n, mode, flip)
    joint = CoupledJoin(labels, blocks)
    net = joint.network
    assert net
    assert net.ranks == (3 if mode == "cycle" else 2 if mode == "pair" else 1,)*n
    if net.ranks == (1,)*n:
        word = joint.scalar_witness()
        assert not net.cache and all(legal(rows, word) for rows in blocks)
    assert joint.count() == target, (mode, n, flip, target, joint.count())
    prior = FactoredJoin(labels, blocks)
    if mode != "none":
        assert prior.ranks == (net.rank,)
    if net.rank <= 5:
        assert prior.count() == target
    if mode == "dense":
        assert net.linear_rank == n and joint.width <= 3
        order = net.order
        side = set(order[::2])
        other = sum(net.masks[i] for i in set(order)-side)
        alternating = independent(v & other for j in side for v in net.columns[j])
        assert len(alternating) == n//2
        assert all(any(net.arcs[i][j]) for i in range(n) for j in range(n) if i != j)
        hostile = Couplings(2*n, n, net.q, prefix_tree(order[::2]+order[1::2]))
        assert hostile.width >= 2*(n//2)
        if n <= 5:
            assert hostile.count() == target
    if mode == "chain":
        assert net.linear_rank == n-1 and joint.width <= 2
    if mode == "cycle":
        assert net.linear_rank == n and joint.width == 2
        assert all(len(net.cache[i]) == 2 for i, c in enumerate(net.cuts) if not c.children)
    if mode == "pair":
        assert net.linear_rank == 2*n and joint.width == 4
        assert all(sum(count for count, _ in net.cache[i].values()) == 8
                   for i, c in enumerate(net.cuts) if not c.children)
    if target:
        probes = range(target) if target < 64 else (0, target//2, target-1)
        seen = set()
        for index in probes:
            word = joint.unrank(index)
            assert all(legal(rows, word) for rows in blocks)
            seen.add(tuple(sorted(word.items())))
        assert len(seen) == len(probes)
    print(mode, n, "shift", int(flip), "clauses", sum(map(len, blocks)),
          "prior", max(prior.ranks), "rank", net.linear_rank, "width", joint.width,
          "roots", target, flush=True)
    return joint


def check_original():
    inspect(2, "none", False, 9)
    inspect(2, "chain", False, 7)
    for n in (3, 5, 10):
        inspect(n, "chain", False, (1 << (n+1))-1)
        inspect(n, "single", False, aggregate_control(n))
    for n in (3, 5, 10, 18):
        for flip in (False, True):
            inspect(n, "dense", flip, dense_count(n, flip))
    for n in (3, 5, 9):
        for flip in (False, True):
            inspect(n, "cycle", flip, 0 if flip else 2)
    for n in (2, 3, 6, 10):
        for flip in (False, True):
            inspect(n, "pair", flip, 0 if flip else 3 << (n-1))


def check_cells():
    rng = Random(2471)
    total = nodes = states = 0
    for n in (2, 3, 4):
        for trial in range(25):
            dims = [rng.choice((2,3)) for _ in range(n)]
            d, s = sum(dims), sum(dims)-n
            interaction = [rng.getrandbits(s) for _ in range(d)]
            target = rng.getrandbits(s)
            left, right = matrix(d, rng), matrix(s, rng)

            def q(x):
                y = linear(left, x)
                z = linear(interaction, y) ^ target
                j = 0
                for dim in dims:
                    z ^= (((y >> 1) & ((1 << (dim-1))-1)) if y & 1 else 0) << j
                    y >>= dim
                    j += dim-1
                return linear(right, z)

            leaves = rng.sample(range(n), n)
            tree = prefix_tree(leaves) if n != 4 or trial%2 else (
                tuple(leaves[:2]), tuple(leaves[2:]))
            net = Couplings(d, s, q, tree)
            roots = {v for v in range(1 << d) if not q(v)}
            assert net.count() == len(roots)
            total += len(roots)
            for k in range(net.count()):
                roots.remove(net.unrank_bits(k))
            assert not roots
            # Directly evaluate q on each partial input, without the merge recurrence.
            for k, cut in enumerate(net.cuts):
                nodes += 1
                columns = [u for i in cut.sites for u in net.inputs[i]]
                expected = Counter()
                for y in range(1 << len(columns)):
                    z = net.inverse(q(linear(columns, y)))
                    incoming = z & cut.mask
                    if len(independent((*cut.inside, incoming))) > len(cut.inside):
                        continue
                    expected[incoming, (z ^ net.inverse(q(0))) & ~cut.mask] += 1
                states += len(expected)
                assert expected == {key: mass for key, (mass, _) in net.cache[k].items()}
    print(f"75 changed bases, {nodes} cuts, {states} nonempty cells, {total} complete roots")

    for tree in ((0,0), (0,4), (0,1), (0,None)):
        try:
            Couplings(d, s, q, tree)
        except ValueError:
            continue
        raise AssertionError("invalid supplied tree")


if __name__ == "__main__":
    check_cells()
    check_original()
