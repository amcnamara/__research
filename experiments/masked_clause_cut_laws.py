"""Exact controls for the masked pair of multiplication boxes."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random


def parity(value):
    return value.bit_count() % 2


class Torus:
    def __init__(self, k):
        self.k = k
        self.vertices = set(product(range(k), repeat=2))
        self.edges = []
        self.stars = defaultdict(list)
        self.neighbors = defaultdict(set)
        for i, j in sorted(self.vertices):
            for dest in (((i + 1) % k, j), (i, (j + 1) % k)):
                edge = len(self.edges)
                self.edges.append(((i, j), dest))
                for v, w in (((i, j), dest), (dest, (i, j))):
                    self.stars[v].append(edge)
                    self.neighbors[v].add(w)

    def closure(self, hosts):
        rows = {v[0] for v in hosts}
        cols = {v[1] for v in hosts}
        intact = {v for v in self.vertices if v[0] not in rows or v[1] not in cols}
        component = set(intact)
        stack = list(component)
        while stack:
            for w in self.neighbors[stack.pop()] - hosts - component:
                component.add(w)
                stack.append(w)
        result = self.vertices - component
        assert hosts <= result <= set(product(rows, cols))
        return result

    def row(self, vertex):
        return sum(1 << e for e in self.stars[vertex])


def row_basis(vectors):
    rows = {}
    for value in vectors:
        while value:
            pivot = value.bit_length() - 1
            if pivot not in rows:
                rows[pivot] = value
                break
            value ^= rows[pivot]
    for pivot in sorted(rows):
        for other in rows.keys() - {pivot}:
            if rows[other] >> pivot & 1:
                rows[other] ^= rows[pivot]
    return tuple(rows[i] for i in sorted(rows))


def observable_equations(torus, charges, domains, hosts):
    """Eliminate hidden columns; compare exact projected affine laws."""
    seen = sorted({e for v in hosts for e in torus.stars[v]})
    hidden = sorted(set(range(len(torus.edges))) - set(seen))
    order = seen + hidden
    rows = []
    for v in domains:
        bits = torus.row(v)
        rows.append(charges[v] + sum(((bits >> e) & 1) << (i+1)
                                     for i, e in enumerate(order)))
    visible = [r for r in row_basis(rows) if r < 1 << (len(seen)+1)]
    assert 1 not in visible
    return tuple(visible)


def shared(secret, k):
    return tuple(word for word in range(1 << k) if parity(word) == secret)


def charges_for(torus, a, b, h=None):
    return {(i, j): ((a >> i & 1) & (b >> j & 1)) ^ int(
        h is not None and i == j and (h >> i & 1))
        for i, j in torus.vertices}


def star_tables():
    tests = 0
    for diagonal in (False, True):
        shares = 2 + int(diagonal)
        for flipped in product(range(2), repeat=2):
            atoms = []
            for word in product(range(2), repeat=shares+4):
                a, b = (word[i] ^ flipped[i] for i in range(2))
                if (sum(word[shares:]) % 2) == ((a & b) ^ (word[2] if diagonal else 0)):
                    atoms.append(word)
            size = len(atoms)
            assert size == 2 ** (shares+3)
            flags = [1 << i for i in range(size)]
            def check_sum(parts):
                union = parts[0]
                for f in parts[1:]:
                    z = union | f
                    for mid, left, right in ((union, 0, z), (f, 0, z),
                                             (0, union, f), (z, union, f)):
                        assert not ((mid ^ left) & (mid ^ right))
                    union = z
                return union
            assert check_sum(flags) == (1 << size) - 1
            for j in range(len(atoms[0])):
                event = [f for a, f in zip(atoms, flags) if a[j]]
                assert check_sum(event) == sum(event)
            tests += 4 * (size-1 + len(atoms[0])*(size//2-1))
    for a, b, z in product(range(2), repeat=3):
        passed = all(m in (u, v) for m, u, v in ((a, 0, z), (b, 0, z),
                                                  (0, a, b), (z, a, b)))
        assert passed == (a + b == z)
    return tests


def check_shares_and_products(torus):
    k = torus.k
    projection_tests = 0
    for s in range(k):
        for seen in combinations(range(k), s):
            mask = sum(1 << i for i in seen)
            for secret in (0, 1):
                counts = Counter(w & mask for w in shared(secret, k))
                assert len(counts) == 2**s and set(counts.values()) == {2**(k-1-s)}
                projection_tests += len(counts)
    choices = 0
    for a, b, c, h in product(range(1 << k), repeat=4):
        first = parity(a) * parity(b) ^ parity(h)
        second = parity(h) * parity(c)
        # Compute sums of all printed vertex charges independently by bit rows.
        raw_first = sum(parity((b if (a >> i & 1) else 0) ^ (h & (1 << i)))
                        for i in range(k)) % 2
        raw_second = sum(parity(c if (h >> i & 1) else 0) for i in range(k)) % 2
        assert (raw_first, raw_second) == (first, second)
        if parity(a) * parity(b) * parity(c):
            assert first + second == 1
        choices += 1
    return projection_tests, choices


def check_projection(torus):
    # Uniform laws on affine fibers are equal iff their complete row spaces agree.
    all_sites = sorted(torus.vertices)
    rng = Random(532)
    trial_count = 0
    for size in range(4):
        for ids in combinations(all_sites, size):
            hosts = set(ids)
            assert torus.closure(hosts) == hosts
            a, b = (rng.randrange(1 << torus.k) for _ in range(2))
            h = rng.choice(shared(parity(a)*parity(b), torus.k))
            charges = charges_for(torus, a, b, h)
            assert sum(charges.values()) % 2 == 0
            expected = observable_equations(torus, charges, hosts, hosts)
            assert observable_equations(torus, charges, all_sites, hosts) == expected
            # Two corrected charges anywhere off the hosts leave their whole view fixed.
            for v in rng.sample(sorted(torus.vertices-hosts), 2):
                charges[v] ^= 1
            assert observable_equations(torus, charges, all_sites, hosts) == expected
            trial_count += 2
    return trial_count


def check_nested_and_gram():
    torus = Torus(7)
    center = (3, 3)
    ring = torus.neighbors[center]
    assert torus.closure(ring) == ring | {center}
    charges = {v: int(v == center) for v in torus.vertices}  # Impossible globally.
    nested = 0
    for n in range(len(ring)+1):
        for h in combinations(ring, n):
            h = set(h)
            small = torus.closure(h)
            large = torus.closure(ring)
            assert small <= large
            assert (observable_equations(torus, charges, large, h)
                    == observable_equations(torus, charges, small, h))
            nested += 1
    # Exact star-pair Boolean product moments versus the Fourier Gram.
    counts = 0
    for q, r in product(range(2), repeat=2):
        x = shared(q, 4)
        y = shared(r, 4)
        for a, b in product(range(8), repeat=2):
            event_a = set(x[:a+1])
            event_b = set(y[:b+1])
            for i, j in product(range(4), repeat=2):
                cross = sum(((u >> i) & 1) == ((v >> j) & 1)
                            for u, v in product(event_a, event_b))
                fa = sum(1-2*((u >> i) & 1) for u in event_a)
                fb = sum(1-2*((v >> j) & 1) for v in event_b)
                assert 2*cross == len(event_a)*len(event_b)+fa*fb
                counts += 1
        modes = (0, 1, 2, 4, 8, 3, 5, 9)
        assert all(sum((-1)**parity((a ^ b) & w) for w in x)==8*(a==b)
                   for a,b in product(modes, repeat=2))
    return nested, counts


if __name__ == '__main__':
    graph = Torus(4)
    print('Native triangle tests in the local truth tables:', star_tables())
    print('Hidden-share marginals and complete share-word charge comparisons:',
          check_shares_and_products(graph))
    print('Projected affine flow laws including relocated defects:', check_projection(graph))
    print('Nested isolated-star laws and Fourier product comparisons:',
          check_nested_and_gram())
