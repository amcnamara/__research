"""Check the one-observation polynomial and actual shared labels of coupled pair CNFs."""

from collections import Counter
from functools import reduce
from itertools import combinations, product
from random import Random

from check_centroid_factors_of_refactored_sat_joins import Print, legal, matrix
from linear_couplings_of_hidden_quadratic_sat_factors import CoupledJoin
from one_observation_on_coupled_binary_pairs import ObservedPairs, PairLines, parity
from semilinear_shift_grouping import bits, linear


def direct(polynomial, weights):
    exact = 0
    for assignment in product(range(4), repeat=polynomial.n):
        if reduce(int.__xor__, (cols[v-1] for v, cols in zip(assignment, polynomial.triples)
                                if v), 0) != polynomial.rhs:
            continue
        factors = (values[v-1] if v else reduce(int.__xor__, values)
                   for v, values in zip(assignment, weights))
        exact ^= reduce(polynomial.mul, factors, 1)
    return exact


def check_polynomial():
    random = Random(1426)
    evaluations = boxes = 0
    stats = Counter()
    for n in range(1, 6):
        for _ in range(28):
            triples = []
            for i in range(n):
                a, b = random.getrandbits(n+1), random.getrandbits(n+1)
                triples.append((a, b, a ^ b ^ (1 << i)))
            p = PairLines(triples, random.getrandbits(n+1))
            for weights in ([[random.randrange(p.ff.order) for _ in range(3)] for _ in range(n)],
                            [[1,1,1]]*n):
                assert (value := p.eval(weights)) == direct(p, weights)
                if value:
                    root = p.extract(weights)
                    assert reduce(int.__xor__, (t[i-1] for i,t in zip(root, triples)
                                                if i), 0) == p.rhs
                evaluations += 1
            feasible = any(reduce(int.__xor__, (t[v-1] if v else 0
                                                for t,v in zip(triples, z)), 0) == p.rhs
                           for z in product(range(4), repeat=n))
            nonzero = False
            for indices in product(range(3), repeat=n):
                cols = [t[i] for i,t in zip(indices, triples)]
                multiplicity = sum(linear(cols, w) == p.rhs for w in range(1 << n))
                unit = [[int(i == j) for j in range(3)] for i in indices]
                assert p.eval(unit) == multiplicity % 2
                nonzero |= multiplicity == 1
                boxes += 1
            assert nonzero == feasible
            stats[feasible] += 1
    print("checked line boxes", boxes, "weighted evaluations", evaluations, "systems", stats)


def signed_observation(n, grid, flip=False, seed=741):
    """Hide the polar bases and return a single XOR of original labels."""
    rng = Random(seed)
    x = tuple(range(1,2*n+1))
    z = tuple(range(2*n+1,3*n+1))
    boundary = x+z
    p = Print(boundary)
    p.begin()
    for a, b in zip(x, z):
        p.parity([a,b])
    p.begin()
    change = matrix(2*n, rng)
    coords = [p.value([x[j] for j in bits(row)]) for row in change]
    first, second = coords[::2], coords[1::2]
    residual = []
    for i, (a,b) in enumerate(zip(first, second)):
        if grid:
            side = int(n**.5)
            assert n == side*side
            neighbors = [j for j in range(n) if abs(i//side-j//side)+abs(i%side-j%side) == 1]
            values = [-first[j] for j in neighbors]
            shift = 1 ^ int(flip and i == 0)
        else:
            values = [first[(i+1)%n]]
            shift = 0
        residual.append(p.value([p.mul(a,b), *values], shift))
    for a, b, row in zip(x, z, matrix(n, rng)):
        p.parity([a,b,*(residual[i] for i in bits(row))])
    for rows in p.blocks:
        rng.shuffle(rows)
    observed = reduce(int.__xor__, change[::2])
    return tuple(rng.sample(boundary, len(boundary))), p.blocks, tuple(x[j] for j in bits(observed))


def check_signed():
    rng = Random(1067)
    for n in (3,5,11,19):
        names, blocks, obs = signed_observation(n, False)
        read = CoupledJoin(names, blocks)
        assert read.count() == (1 << n)+1
        for sign in range(2):
            query = ObservedPairs(read, obs, sign)
            assert query.lines.eval([[1,1,1]]*n) == sign
            words = [query.witness(rng) for _ in range(3)]
            print("cycle trials", n, sign, [w is not None for w in words])
            assert any(w is not None for w in words)
            for word in words:
                if word is not None:
                    assert all(legal(rows,word) for rows in blocks)
                    assert sum(word[x] for x in obs)%2 == sign
        print(f"cycle {n} pairs, {sum(map(len,blocks))} clauses, {len(obs)}-name XOR,"
              f" both signs found, zero-slice dimension {n}",flush=True)

    for n in (9,16,25):
        for flip in (False, True):
            names, blocks, obs = signed_observation(n, True, flip)
            read = CoupledJoin(names, blocks)
            for sign in (0,1):
                query = ObservedPairs(read, obs, sign ^ (n & 1))
                assert query.lines.eval([[1,1,1]]*n) == 1-sign
                received = [query.witness(rng) for _ in range(3)]
                assert any(w is not None for w in received) == (sign == 0 or flip)
                for w in received:
                    if w is not None:
                        assert all(legal(rows, w) for rows in blocks)
                        assert sum(w[v] for v in obs)%2 == sign ^ (n & 1)
            assert not read.network.cache
            print(f"grid {n} pairs, flip {int(flip)}, {sum(map(len,blocks))} triples, "
                  f"{len(obs)}-name XOR, measured cut width {read.width}",flush=True)


def coloring_gate(vertices, edges):
    """Expose the final validity flag as one original boundary name."""
    p = Print([4*vertices])
    p.begin()
    flags = []
    for i in range(vertices):
        x, y = 4*i+1, 4*i+2
        p.gate((x,x+2), lambda a,b: not (a and b))
        p.gate((y,y+2), lambda a,b: not (a and b))
        flags.append(-p.mul(x,y))
    for i,j in edges:
        left = p.value([4*i+1,4*j+1])
        right = p.value([4*i+2,4*j+2])
        flags.append(-p.mul(-left,-right))
    while len(flags)>1:
        flags.append(p.mul(flags.pop(),flags.pop()))
    return tuple(range(1,p.next+1)), p.blocks, flags[0]


def check_hard_interface():
    for n in (3,4):
        edges = list(combinations(range(n),2))
        labels, blocks, target = coloring_gate(n,edges)
        read = CoupledJoin(labels,blocks)
        assert read.ranks == (1,)*(2*n) and read.width == 0
        assert read.count() == 3**(2*n)
        flags = Counter(read.unrank(i)[target] for i in range(read.count()))
        assert bool(flags[1]) == (n == 3)
        try:
            ObservedPairs(read,[target],1)
        except ValueError as exc:
            assert "radical" in str(exc)
        else:
            raise AssertionError("accepted a nonlinear gate tap")
        print("color flag", n, target, len(blocks[0]), flags, flush=True)


if __name__ == "__main__":
    check_polynomial()
    check_signed()
    check_hard_interface()
