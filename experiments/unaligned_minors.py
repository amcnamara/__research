"""Check the two-block example and the sharp four-transition return lemma."""
from itertools import product


def parity(value):
    return value.bit_count() % 2


def encode(value, masks):
    return sum(parity(value & mask) << i for i, mask in enumerate(masks))


def tetrahedron(value):
    return encode(value, range(1, 7))


def codeword(left, right):
    return tetrahedron(left) | (tetrahedron(right) << 6)


def syndrome(value):
    return encode(value, (1, 2, 26, 4, 28, 6, 8, 16, 24, 1, 9, 17))


def target(value):
    left = encode(value, (26, 10, 0, 30, 0, 0))
    right = encode(value, (25, 16, 0, 5, 0, 0))
    return left | (right << 6)


def cutword(value):
    # The columns at sites 1,2,4 form the identity, leaving sites 3,5,6 free.
    basis = (0b000111, 0b011001, 0b101010)
    result = 0
    for block in range(2):
        for i, row in enumerate(basis):
            if value & (1 << (3 * block + i)):
                result ^= row << (6 * block)
    return result


def check_two_blocks():
    code = {codeword(left, right) for left in range(8) for right in range(8)}
    cuts = {cutword(x) for x in range(64)}
    assert len(cuts) == len(code) == 64
    assert all(parity(x & y) == 0 for x in cuts for y in code)
    syndromes = {syndrome(z) for z in range(32)}
    assert len(syndromes) == 32 and len(syndromes & code) == 16
    for z in range(32):
        e, rhs = syndrome(z), target(z)
        detected = any((k & ~e) == 0 and parity(k & rhs) for k in code)
        assert detected == bool(z)
        for x in cuts:
            assert ((e & (rhs ^ x)) == 0) == (z == 0)
    print("31 certificate tests and all 2,048 assignments of the 12-clause core passed")


def return_cuts():
    # States coloured 0,1,2,3 form P, U\P, the complement of U\cup Q, and Q.
    edges = [(s, t) for s in range(8) for t in range(8) if s != t]
    cuts = set()
    for labels in product(range(4), repeat=7):
        colour = (-1,) + labels
        mask = 0
        for i, (s, t) in enumerate(edges):
            if (s == 0 and colour[t] != 0 or t == 0 and colour[s] != 3
                    or colour[s] == 0 and colour[t] >= 2
                    or 0 <= colour[s] <= 1 and colour[t] == 3):
                mask |= 1 << i
        cuts.add(mask)
    return edges, cuts


def check_four_step_returns():
    from recurrent_k4 import PAIR_MASKS, SUPPORTED, inconsistent

    edges, cuts = return_cuts()
    # A small symmetry group suffices to speed up the Python run. Reversal
    # preserves the family since (s,v) -> (s+v,v) is linear.
    permutations = [(0, 1, 2), (0, 2, 1), (1, 0, 2),
                    (1, 2, 0), (2, 0, 1), (2, 1, 0)]
    representatives = set()
    while cuts:
        mask = cuts.pop()
        representatives.add(mask)
        for perm in permutations:
            states = [sum(((v >> old) & 1) << new for new, old in enumerate(perm))
                      for v in range(8)]
            for reversal in (False, True):
                image = 0
                for i, (s, t) in enumerate(edges):
                    if mask & (1 << i):
                        edge = (states[t], states[s]) if reversal else (states[s], states[t])
                        image |= 1 << edges.index(edge)
                cuts.discard(image)

    for mask in representatives:
        required = [(v | (s << 3), v) for i, (s, t) in enumerate(edges)
                    if mask & (1 << i) for v in (s ^ t,)]
        rows = [[r for r in range(64) if all(parity(r & u) for u, v in required
                 if v.bit_count() == 1 and edge & v)] for edge in PAIR_MASKS]
        for z in product(*rows):
            equations = []
            for u, v in required:
                possible = SUPPORTED[v, encode(u, z)]
                if not possible:
                    break
                if len(possible) == 1:
                    w = possible[0]
                    coeff = sum((u | 64) << (7*i) for i in range(3) if w & (1 << i))
                    equations.append((coeff << 1) | 1)
            else:
                assert inconsistent(equations)
    print(f"four-transition upper bound passed for {len(representatives)} cut orbits")

    z, r = (62, 12, 50), (64, 58, 72)
    graph = {}
    for s, t in edges:
        v = s ^ t
        u = v | (s << 3)
        extra, label = encode(u, z), encode(u | 64, r)
        graph[s, t] = all(not parity(w & label) for w in SUPPORTED[v, extra])
    for length in range(2, 5):
        cycles = [route for middle in product(range(1, 8), repeat=length-1)
                  for route in [(0,) + middle + (0,)]
                  if all(graph.get(pair, False) for pair in zip(route, route[1:]))]
        assert bool(cycles) == (length == 4)
    print(f"sharp example has a shortest return {cycles[0]}")


if __name__ == "__main__":
    check_two_blocks()
    check_four_step_returns()
