"""Sparse exact partial traces and reversible, conjugated share-flow controls."""

from collections import Counter, defaultdict
from itertools import combinations, product


def parity(x):
    return x.bit_count() % 2


def repeat(word, n, length):
    run = (1 << length)-1
    return sum(run << (i*length) for i in range(n) if word >> i & 1)


def restrictions(left, right, observed):
    # Numerators of Tr_outside |left><right| for equal-size flat superpositions.
    by_exterior = defaultdict(list)
    for x in left:
        by_exterior[x & ~observed].append(x & observed)
    out = Counter()
    for y in right:
        for a in by_exterior.get(y & ~observed, ()):
            out[a, y & observed] += 1
    return out


def local_rdms(fibers, n, order):
    zero, one = fibers
    assert len(zero) == len(one) and set(zero).isdisjoint(one)
    tested = 0
    for h in range(order):
        for sites in combinations(range(n), h):
            observed = sum(1 << i for i in sites)
            rho = restrictions(zero, zero, observed)
            assert rho == restrictions(one, one, observed) and sum(rho.values()) == len(zero)
            assert all(a == b for a, b in rho)
            assert not restrictions(zero, one, observed) and not restrictions(one, zero, observed)
            tested += 1
    return tested


def compressed_operator(fibers, xmask, zmask):
    # Numerators of the 2x2 compression of X(xmask) Z(zmask).
    return [[sum((-1)**parity(y & zmask) for y in v if y ^ xmask in u)
             for v in fibers] for u in fibers]


def repetition_controls():
    for length in (3, 5):
        satisfying = []
        for x in range(1 << length):
            good = True
            for v in range(length-2):
                triple = (x >> v) & 7
                # Signed rows forbid the three nonconstant antipodal classes.
                good &= all((triple ^ neg) not in (0, 7) for neg in (1, 2, 4))
            if good:
                satisfying.append(x)
        assert satisfying == [0, (1 << length)-1]
    k, length = 4, 5
    fibers = [set(repeat(x, k, length) for x in range(1 << k) if parity(x) == old)
              for old in range(2)]
    tested = local_rdms(fibers, k*length, k)
    marked = sum(1 << (length*i) for i in range(k))
    assert compressed_operator(fibers, 0, marked) == [[8, 0], [0, -8]]
    assert compressed_operator(fibers, (1 << length)-1, 0) == [[0, 8], [8, 0]]
    bare = [set(x for x in range(1 << k) if parity(x) == old) for old in range(2)]
    assert restrictions(bare[0], bare[1], 1)
    return tested


EDGES = list(combinations(range(4), 2))
EDGE_BIT = {e: 5+i for i, e in enumerate(EDGES)}
SEEDS = (0, 2, 4, *(EDGE_BIT[e] for e in EDGES if e[0] != 0), 12)
ZERO = (*(EDGE_BIT[e] for e in EDGES if e[0] == 0), 11)
WIDTH = 13


def xor_tree(z):
    # Name a logical flow relative to the reference. Satisfy every nonroot
    # node, also on invalid old inputs where the root charge must fail.
    r = (z >> 4) & 1
    for v in (1, 2, 3):
        charge = (z >> v & 1) ^ r
        for e in EDGES:
            if v in e and e[0] != 0:
                charge ^= (z >> EDGE_BIT[e] & 1) ^ r
        z ^= (charge ^ r) << EDGE_BIT[0, v]
    return z


def gate(z):
    # A private AND inside an incident-edge XOR circuit at term node 1.
    r = z >> 4 & 1
    a = (z >> EDGE_BIT[0,1] & 1) ^ r
    b = (z >> EDGE_BIT[1,2] & 1) ^ r
    return z ^ ((r ^ (a & b)) << 11)


def shares(z):
    return z ^ ((z & 1) << 1) ^ ((z & 4) << 1)


def encode(z):
    return gate(xor_tree(shares(z)))


def decode(z):
    return shares(xor_tree(gate(z)))


def truth_support(tables, potential_targets=0):
    used = potential_targets
    for i in range(WIDTH):
        if any(b != tables[x ^ (1 << i)] for x, b in enumerate(tables)):
            used |= 1 << i
    return used.bit_count()


def signed_flow_control():
    # Two old bits X=Y, two XOR shares apiece. The four K4 unary terms
    # are precisely the share expansion of X+Y; one nonlinear local gate
    # and one free helper are carried as finite auxiliary-wire controls.
    full = 1 << WIDTH
    perm = [encode(z) for z in range(full)]
    inv = [decode(z) for z in range(full)]
    assert len(set(perm)) == full and all(inv[perm[z]] == z for z in range(full))
    fibers = [set(), set()]
    failed_roots = 0
    zero_mask = sum(1 << i for i in ZERO)
    for start, word in enumerate(perm):
        if start & zero_mask:
            continue
        a, b = (start >> 1 & 1), (start >> 3 & 1)
        assert (parity(word & 3), parity(word & 12)) == (a, b)
        r = word >> 4 & 1
        defects = []
        for v in range(4):
            actual = sum((word >> EDGE_BIT[e] & 1) ^ r for e in EDGES if v in e) % 2
            expected = (word >> v & 1) ^ r
            if actual != expected:
                defects.append(v)
        assert defects == ([] if a == b else [0])
        if defects:
            failed_roots += 1
        else:
            fibers[a].add(word)
    assert list(map(len, fibers)) == [1 << len(SEEDS)]*2
    assert failed_roots == 2 << len(SEEDS)

    # Each conjugated seed-X is an explicitly evaluated permutation.
    # The old equality check and zero-ancilla Zs are diagonal.
    flips, supports = [], []
    for seed in SEEDS:
        targets = [perm[x ^ (1 << seed)] for x in inv]
        delta = [z^t for z, t in enumerate(targets)]
        touched = 0
        for d in delta:
            touched |= d
        supports.append(truth_support(delta, touched))
        assert all(targets[targets[z]] == z for z in range(full))
        assert all({targets[z] for z in atoms} == atoms for atoms in fibers)
        flips.append(targets)
    for t, u in combinations(flips, 2):
        assert all(t[u[z]] == u[t[z]] for z in range(full))
    diagonals = [[parity(x & ((1 << 1) | (1 << 3))) for x in inv],
                 *[[(x >> i) & 1 for x in inv] for i in ZERO]]
    for diag in diagonals:
        supports.append(truth_support(diag))
        assert all(not diag[z] for atoms in fibers for z in atoms)
        assert all(diag[t[z]] == diag[z] for t in flips for z in range(full))

    # Spectral multiplicities of the entire conjugate Hamiltonian. Holding
    # old/zero registers fixed gives a seed cube; its X flips diagonalize
    # in its Walsh characters with energies equal to their Hamming weight.
    spectrum = Counter()
    for a, b in product(range(2), repeat=2):
        for zero_syndrome in range(1 << len(ZERO)):
            for character in range(1 << len(SEEDS)):
                spectrum[(a != b) + zero_syndrome.bit_count() + character.bit_count()] += 1
    assert sum(spectrum.values()) == full and spectrum[0] == 2 and min(e for e in spectrum if e) == 1
    copied = [set(repeat(w, WIDTH, 3) for w in part) for part in fibers]
    checks = local_rdms(copied, 3*WIDTH, 2)
    logical = (1 << 0) | (1 << 3)
    norm = 1 << len(SEEDS)
    assert compressed_operator(copied, 0, logical) == [[norm, 0], [0, -norm]]
    return checks, spectrum[0], max(supports), failed_roots


def main():
    k4 = repetition_controls()
    k2, ground, support, invalid = signed_flow_control()
    print(f"Complete reduced-state and cross-block comparisons: k=4, {k4}; k=2 share-flow, {k2}.")
    print(f"Reversible 13-qubit conjugation tested on all {1 << WIDTH} basis states; "
          f"ground dimension={ground}, gap=1, largest unrepeated term support={support}, "
          f"invalid seed inputs with only a root defect={invalid}.")


if __name__ == "__main__":
    main()
