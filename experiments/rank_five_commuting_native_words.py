"""Exact branching, atom selection and hyperplane signs on native NAE rows."""

from fractions import Fraction as F
from itertools import combinations, permutations, product

from three_coloring_rank_five_qutrit_measurements import basis_data


def add(a, b, factor=1):
    keys = a.keys() | b.keys()
    return {k: v for k in keys if (v := a.get(k, 0)+factor*b.get(k, 0))}


def scale(a, factor):
    return {k: v*factor for k, v in a.items() if factor*v}


def multiply(a, b):
    result = {}
    for (i, j), v in a.items():
        for (k, l), w in b.items():
            if j == k:
                result[i, l] = result.get((i, l), 0)+v*w
    return {k: v for k, v in result.items() if v}


def rank(matrices):
    basis = {}
    for m in matrices:
        v = dict(m)
        for k in sorted(basis):
            if k in v:
                v = add(v, basis[k], -v[k])
        if v:
            k = min(v)
            basis[k] = scale(v, F(1, v[k]))
    return len(basis)


def sign(x):
    assert x
    return 1 if x > 0 else -1


def fixture(copies, spectator_bits):
    # The three-dimensional blocks differ by basis signs. Additional classical
    # sectors choose y and either rotated xy ray; they need no z or mixed ray.
    ray_data = ((1,0,0), (0,1,0), (0,0,1), (1,1,0), (1,-1,0),
                (3,0,4), (4,0,-3), (5,0,12), (12,0,-5))
    dim = 3*copies+len(spectator_bits)
    identity = {(i, i): 1 for i in range(dim)}
    projections = []
    for ray_id, ray in enumerate(ray_data):
        matrix = {}
        for block in range(copies):
            vec = (ray[0], ray[1], (-1)**block*ray[2])
            norm = sum(x*x for x in vec)
            for i, x in enumerate(vec):
                for j, y in enumerate(vec):
                    if x*y:
                        matrix[3*block+i, 3*block+j] = F(x*y, norm)
        for k, bit in enumerate(spectator_bits, 3*copies):
            if ray_id in (1, 3+bit):
                matrix[k, k] = 1
        assert multiply(matrix, matrix) == matrix
        projections.append(matrix)
    # The shared site (index 2) is oriented to have positive projection P=I-Z.
    order = (6, 2, 5, 0, 7, 1, 4, 8, 3, 1)
    phases = (-1, -1, 1, 1, 1, -1, -1, 1, 1, 1)
    sites = [scale(add(scale(projections[i], 2), identity, -1), t)
             for i, t in zip(order, phases)]
    sites.append(identity)
    p = add(identity, projections[2], -1)
    assert p == scale(add(identity, sites[order.index(2)]), F(1, 2))
    assert rank(sites) == 5
    assert rank([identity, *(projections[i] for i in (0, 1, 2))]) == 3
    assert rank([identity, *(projections[i] for i in (3, 4, 2))]) == 3
    assert rank([identity, *projections[:5]]) == 4
    assert multiply(projections[0], projections[3]) != multiply(projections[3], projections[0])
    assert multiply(projections[5], projections[7]) != multiply(projections[7], projections[5])
    return sites, identity, p


def run(copies, spectators):
    sites, identity, p = fixture(copies, spectators)
    dim = len(identity)
    complement = add(identity, p, -1)
    x = {(3*i, 3*i+2): (-1)**i for i in range(copies)}
    d = lambda b: b.get((0, 2), 0)
    for a in sites:
        assert multiply(a, a) == identity
        assert multiply(multiply(p, a), complement) == scale(x, d(a))
    inside = [a for a in sites if not d(a)]
    assert rank(inside) == 4 and rank([multiply(p, a) for a in inside]) == 3
    # The vector state at the first copy of x ties on the two rotated xy rays.
    # The xy entry breaks those ties. The last term fixes both signs in each mixed basis.
    def evaluate(a):
        return a.get((0, 0), 0)+F(1, 7)*a.get((0, 1), 0)+9*d(a)
    assert sum(not a.get((0, 0), 0) for a in inside) >= 2
    word = [sign(evaluate(a)) for a in sites]
    gram = [[F(sum(v*b.get(k, 0) for k, v in a.items()), dim) for b in sites] for a in sites]
    pivots, coordinates = basis_data(gram)
    assert len(pivots) == 5
    assert all(evaluate(a) == sum(c*evaluate(sites[i]) for c, i in zip(coords, pivots))
               for a, coords in zip(sites, coordinates))
    eig = [{s: scale(add(identity, a, s), F(1, 2)) for s in (-1, 1)} for a in sites]
    signs = tuple(product((-1, 1), repeat=3))
    native = []
    mixed, pins, positive, ordered = 0, 0, 0, 0
    for ids in combinations(range(len(sites)), 3):
        if any(multiply(sites[i], sites[j]) != multiply(sites[j], sites[i])
               for i, j in combinations(ids, 2)):
            continue
        atoms = {}
        for outcome in signs:
            a, b, c = [eig[i][s] for i, s in zip(ids, outcome)]
            atom = multiply(multiply(a, b), c)
            if atom:
                atoms[outcome] = atom
        for twist in signs:
            if any(len({s*t for s, t in zip(outcome, twist)}) == 1 for outcome in atoms):
                continue
            native.append((ids, twist))
            for perm in permutations(range(3)):
                assert len({word[ids[j]]*twist[j] for j in perm}) == 2
                ordered += 1
        if len(atoms) != 3 or not any(d(sites[i]) for i in ids):
            continue
        mixed += 1
        assert rank(sites+list(atoms.values())) == 5
        coeff = [d(a) for a in atoms.values()]
        assert sum(coeff) == 0 and sorted(sign(c) for c in coeff if c) == [-1, 1]
        for a, b in combinations(atoms.values(), 2):
            assert not multiply(a, b)
            pa = multiply(multiply(p, a), p)
            pb = multiply(multiply(p, b), p)
            trace = sum(v for (i, j), v in multiply(pa, pb).items() if i == j)
            assert trace == -d(a)*d(b)*copies and trace >= 0
        chosen, = (outcome for outcome, atom in atoms.items() if d(atom) > 0)
        for site, target in zip(ids, chosen):
            if d(sites[site]):
                assert word[site] == sign(d(sites[site])) == target
                positive += 1
            else:
                assert not multiply(eig[site][-target], x)
                assert word[site] == target
                pins += 1
    # Independent exact Gram-only hyperplane search on these finite examples.
    for values in product((-2, -1, 1, 2), repeat=5):
        scores = [sum(a*b for a, b in zip(v, values)) for v in coordinates]
        if all(scores):
            candidate = [sign(t) for t in scores]
            if all(len({candidate[i]*t for i, t in zip(ids, twists)}) == 2 for ids, twists in native):
                break
    else:
        raise AssertionError("finite Gram-only search found no valid hyperplane")
    assert mixed and pins and positive and ordered == 6*len(native)
    print(f"dimension {dim}, rank(X) {copies}, {len(native)} perfect signed rows, "
          f"{ordered} ordered cases, {mixed} mixed three-atom contexts, {pins} inside pins.")


def commuting_compression():
    # A different five-dimensional representation: ran X has two distinguishable
    # inside eigenpatterns. Its equal superposition ties on two independent sites.
    identity = {(i, i): 1 for i in range(5)}
    e = [{(i, i): 1} for i in range(3)]
    p = add(add(e[0], e[1]), e[2])
    outside = add(identity, p, -1)
    x = {(0, 3): 1, (1, 4): 1}
    blocks = [(e[0], add(p, e[0], -1), outside), (e[1], add(p, e[1], -1), outside),
              (e[0], e[1], add(identity, add(e[0], e[1]), -1))]
    for a, b in ((3, 4), (5, 12)):
        norm = a*a+b*b
        plus = {}
        for j in (0, 1):
            plus[j, j] = F(a*a, norm)
            plus[j+3, j+3] = F(b*b, norm)
            plus[j, j+3] = plus[j+3, j] = F(a*b, norm)
        blocks.append((plus, add(add(identity, e[2], -1), plus, -1), e[2]))
    sites = [add(scale(q, 2), identity, -1) for block in blocks for q in block]
    inner = [s for s in sites if not s.get((0, 3))]
    compressed = [multiply(p, s) for s in inner]
    assert rank(sites) == 5 and rank(inner) == 4 and rank(compressed) == 3
    assert all(multiply(a, b) == multiply(b, a) for a, b in combinations(compressed, 2))
    assert all(multiply(q, q) == q for block in blocks for q in block)
    for block in blocks:
        assert add(add(*block[:2]), block[2]) == identity
        assert all(not multiply(a, b) for a, b in combinations(block, 2))
    assert [sum(s.get((j, j), 0) for j in (0, 1)) for s in sites[6:9]] == [0, 0, -2]
    # Both patterns have probability 1/2 in the superposition. Extend each
    # by the common off-diagonal functional, and check every target context.
    for j in (0, 1):
        value = lambda s: s.get((j, j), 0)+9*s.get((0, 3), 0)
        for offset in range(0, len(sites), 3):
            signs = [sign(value(s)) for s in sites[offset:offset+3]]
            assert sorted(signs) == [-1, -1, 1]
            if offset >= 9:
                assert signs == [1, -1, -1] and not multiply(e[2], x)
    print("dimension 5, commuting compression of rank 3, both pinned eigenpatterns extend.")


if __name__ == "__main__":
    run(1, [0])
    run(1, [0, 1])
    run(2, [0, 1])
    commuting_compression()
