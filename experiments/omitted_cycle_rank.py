"""Exact active Ising sampling and normalizers with edge-disjoint cycle spaces."""

from fractions import Fraction
from math import lcm, prod
from random import Random


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def cycle_basis(edges, selected):
    """Eliminate incidence columns, keeping a fundamental cycle for each dependency."""
    pivots = {}
    cycles = []
    for i in indices(selected):
        u, v = edges[i]
        boundary = (1 << u) ^ (1 << v)
        support = 1 << i
        while boundary:
            pivot = boundary.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = boundary, support
                break
            old_boundary, old_support = pivots[pivot]
            boundary ^= old_boundary
            support ^= old_support
        else:
            cycles.append(support)
    return cycles


def extend_basis(pivots, vector):
    while vector:
        pivot = vector.bit_length() - 1
        if pivot not in pivots:
            pivots[pivot] = vector
            return True
        vector ^= pivots[pivot]
    return False


def span(basis):
    values = [0]
    for vector in basis:
        values += [v ^ vector for v in values]
    return values


def monomial(mask, rho):
    return prod((rho[i] for i in indices(mask)), start=Fraction(1))


def components(n, edges, selected):
    """Compute components independently of incidence-column elimination."""
    parent = list(range(n))

    def root(vertex):
        while parent[vertex] != vertex:
            parent[vertex] = parent[parent[vertex]]
            vertex = parent[vertex]
        return vertex

    for i in indices(selected):
        u, v = edges[i]
        parent[root(u)] = root(v)
    return [root(vertex) for vertex in range(n)]


def weighted_index(weights, rng):
    denominator = lcm(*(weight.denominator for weight in weights))
    integers = [int(weight * denominator) for weight in weights]
    ticket = rng.randrange(sum(integers))
    for i, weight in enumerate(integers):
        if ticket < weight:
            return i
        ticket -= weight
    raise AssertionError("unreachable weighted ticket")


class CyclePacking:
    def __init__(self, n, edges, blocks):
        self.n = n
        self.edges = tuple(edges)
        self.all_edges = (1 << len(edges)) - 1
        self.blocks = tuple(blocks)
        covered = 0
        pivots = {}
        self.local_words = []
        for block in self.blocks:
            if block < 0 or block & ~self.all_edges or block & covered:
                raise ValueError("blocks must be disjoint subsets of indexed edges")
            covered |= block
            basis = cycle_basis(edges, block)
            for vector in basis:
                extend_basis(pivots, vector)
            self.local_words.append(span(basis))
        self.uncovered = self.all_edges ^ covered
        full_basis = cycle_basis(edges, self.all_edges)
        self.complement = [v for v in full_basis if extend_basis(pivots, v)]

    def coset_normalizer(self, rho):
        """Return E_mu[2^beta(A)] using only local spans and the quotient span."""
        total = Fraction(0)
        for rep in span(self.complement):
            value = monomial(rep & self.uncovered, rho)
            for block, words in zip(self.blocks, self.local_words):
                local_rep = rep & block
                value *= sum(monomial(local_rep ^ word, rho) for word in words)
            total += value
        return total

    def local_normalizer(self, rho):
        return prod((sum(monomial(word, rho) for word in words)
                     for words in self.local_words), start=Fraction(1))

    def local_rank(self, retained):
        return sum(len(cycle_basis(self.edges, block & retained)) for block in self.blocks)

    def proposal_bonds(self, rho, rng):
        # Sampling a contained even word realizes the local 2^beta tilt.
        forced = 0
        for words in self.local_words:
            weights = [monomial(word, rho) for word in words]
            forced |= words[weighted_index(weights, rng)]
        retained = forced
        for i in indices(self.all_edges ^ forced):
            if rng.randrange(rho[i].denominator) < rho[i].numerator:
                retained |= 1 << i
        return retained

    def active_draw(self, rho, rng):
        """Sample exact FK bonds by rejection, then return the recolored spin word."""
        while True:
            retained = self.proposal_bonds(rho, rng)
            labels = components(self.n, self.edges, retained)
            rank = retained.bit_count() - self.n + len(set(labels))
            delta = rank - self.local_rank(retained)
            if rng.randrange(1 << (len(self.complement) - delta)) == 0:
                colors = {label: rng.randrange(2) for label in sorted(set(labels))}
                return sum(colors[label] << i for i, label in enumerate(labels))


def disagreements(edges, word):
    return sum(((((word >> u) ^ (word >> v)) & 1) << i)
               for i, (u, v) in enumerate(edges))


def second_moment(target, proposal):
    return sum(p * p / q for p, q in zip(target, proposal) if p)


def check_instance(n, edges, blocks, rho):
    packing = CyclePacking(n, edges, blocks)
    b = len(packing.complement)
    max_tilt = 1 << b
    z_local = packing.local_normalizer(rho)
    z_full = packing.coset_normalizer(rho)
    t = [(1 - p) / (1 + p) for p in rho]
    cuts = [disagreements(edges, word) for word in range(1 << n)]
    spin_weights = [monomial(cut, t) for cut in cuts]
    z_spin = (1 << n) * z_full / prod(1 + p for p in rho)
    assert z_spin == sum(spin_weights)
    target_spin = [weight / z_spin for weight in spin_weights]
    proposal_spin = [Fraction(0)] * (1 << n)
    accepted_spin = proposal_spin.copy()
    target_bonds, proposal_bonds = [], []
    acceptance = z_full / (max_tilt * z_local)
    assert Fraction(1, max_tilt) <= acceptance <= 1
    if b:
        max_size = max([1, *(block.bit_count() for block in blocks)])
        min_empty = min(t)**max_size
        independent_pieces = (b + max_size - 1) // max_size
        assert acceptance <= (1 - min_empty / 2)**independent_pieces

    for retained in range(1 << len(edges)):
        mu = prod((p if retained >> i & 1 else 1 - p for i, p in enumerate(rho)),
                  start=Fraction(1))
        labels = components(n, edges, retained)
        count = len(set(labels))
        rank = retained.bit_count() - n + count
        local_rank = packing.local_rank(retained)
        # The implemented proposal conditions on a contained even word in each block.
        witness_count = prod(sum(word & ~retained == 0 for word in words)
                             for words in packing.local_words)
        assert witness_count == 1 << local_rank
        delta = rank - local_rank
        assert 0 <= delta <= b
        q = mu * witness_count / z_local
        p = mu * (1 << rank) / z_full
        accepted = q / (1 << (b - delta)) / acceptance
        assert accepted == p
        target_bonds.append(p)
        proposal_bonds.append(q)
        for word, cut in enumerate(cuts):
            if retained & cut == 0:
                proposal_spin[word] += q / (1 << count)
                accepted_spin[word] += accepted / (1 << count)

    assert sum(proposal_bonds) == sum(target_bonds) == sum(proposal_spin) == 1
    assert accepted_spin == target_spin
    c_bond = second_moment(target_bonds, proposal_bonds)
    c_spin = second_moment(target_spin, proposal_spin)
    assert 1 <= c_spin <= c_bond <= Fraction((max_tilt + 1)**2, 4 * max_tilt)
    rng = Random(731)
    for _ in range(10):
        assert target_spin[packing.active_draw(rho, rng)] > 0
    return b


def check_petals(k):
    # k triangle blocks in series and a return chord. Only the return cycle is omitted.
    edges, blocks = [], []
    for j in range(k):
        outer = k + 1 + j
        edges.extend(((j, j + 1), (j, outer), (outer, j + 1)))
        blocks.append(7 << (3 * j))
    edges.append((k, 0))
    packing = CyclePacking(2 * k + 1, edges, blocks)
    assert len(packing.complement) == 1
    p = Fraction(2, 5)
    rho = [p] * len(edges)
    assert packing.local_normalizer(rho) == (1 + p**3)**k
    assert packing.coset_normalizer(rho) == (1 + p**3)**k + p * (p + p**2)**k
    draw = packing.active_draw(rho, Random(419))
    assert 0 <= draw < 1 << packing.n


def main():
    examples = [
        (3, [(0, 1), (0, 1), (1, 2), (2, 0)], [0b11]),
        (5, [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0), (2, 3), (1, 4)],
         [0b111, 0b111000]),
        (7, [(0, 1), (0, 1), (1, 2), (2, 0), (3, 4), (4, 4), (3, 4)],
         [0b100011]),
        (5, [(0, 1), (1, 2), (3, 4)], []),
        (4, [(0, 1), (0, 1), (1, 2), (1, 2), (2, 2)], [0b11, 0b11100]),
        (2, [(0, 0), (1, 1), (0, 1)], []),
        (2, [], []),
    ]
    instances = masks = words = 0
    ranks = set()
    for n, edges, blocks in examples:
        for rho in ([Fraction(2, 5)] * len(edges),
                    [Fraction(i % 5 + 1, i % 5 + 3) for i in range(len(edges))]):
            ranks.add(check_instance(n, edges, blocks, rho))
            instances += 1
            masks += 1 << len(edges)
            words += 1 << n
    print(f"{instances} exact weighted instances, {masks} bond masks, {words} spin words, "
          f"omitted ranks {sorted(ranks)}")
    check_petals(128)
    print("128 linked triangle petals and one return edge: rank 129, two cosets checked")


if __name__ == "__main__":
    main()
