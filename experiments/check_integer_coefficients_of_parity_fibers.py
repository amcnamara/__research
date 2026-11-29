"""Compare exact Boolean interpolation with the signed size of parity fibers."""

from itertools import combinations, product
from random import Random

from partial_native_pins_from_sampler_supports import basis, outside


def coefficients(columns, syndrome):
    """One signed nullity calculation per requested monomial."""
    result = []
    for mask in range(1 << len(columns)):
        selected = [column for i, column in enumerate(columns) if mask >> i & 1]
        # Keep the input parity in the last bit of each extended column.
        pivots = basis((column << 1) | 1 for column in selected)
        even = not outside(syndrome << 1, pivots)
        odd = not outside((syndrome << 1) | 1, pivots)
        ways = 1 << (len(selected) - len(pivots))
        result.append((-1)**(len(selected) % 2) * ways * (int(even)-int(odd)))
    return result


def interpolate(columns, syndrome):
    evaluations = [0]
    for column in columns:
        evaluations += [x ^ column for x in evaluations]
    values = [int(x == syndrome) for x in evaluations]
    for i in range(len(columns)):
        for mask in range(len(values)):
            if mask >> i & 1:
                values[mask] -= values[mask ^ (1 << i)]
    return values


def verify(columns, rows, syndrome):
    values = interpolate(columns, syndrome)
    assert coefficients(columns, syndrome) == values
    if not any(values):
        assert outside(syndrome, basis(columns))
        return len(values)
    rank = len(basis(columns))
    width = max(sum((c & u).bit_count() % 2 for c in columns) for u in range(1 << rows))
    assert max(map(abs, values)) == 1 << (width - rank)
    for modulus in (2, 4, 8, 16, 32, 3, 5, 6, 9):
        degree = max(mask.bit_count() for mask, x in enumerate(values) if x % modulus)
        expected = width if modulus & (modulus-1) else min(width, rank+modulus.bit_length()-2)
        assert degree == expected
    return len(values)


def graph_coefficient(vertices, edges, mask, syndrome):
    adjacent = [[] for _ in range(vertices)]
    for i, (u, v) in enumerate(edges):
        if mask >> i & 1:
            adjacent[u].append(v)
            adjacent[v].append(u)
    colors = {}
    components = charge_on_side = 0
    for root in range(vertices):
        if root in colors:
            continue
        components += 1
        colors[root] = 0
        stack = [root]
        charge = 0
        while stack:
            v = stack.pop()
            bit = (syndrome >> v) & 1
            charge ^= bit
            charge_on_side ^= bit & colors[v]
            for u in adjacent[v]:
                if u not in colors:
                    colors[u] = 1-colors[v]
                    stack.append(u)
                elif colors[u] == colors[v]:
                    return 0
        if charge:
            return 0
    nullity = mask.bit_count()-vertices+components
    return (-1)**((mask.bit_count()+charge_on_side) % 2) * (1 << nullity)


def graph_checks(vertices, edges):
    columns = [(1 << u) ^ (1 << v) for u, v in edges]
    entries = 0
    degree_profiles = set()
    for syndrome in range(1 << vertices):
        entries += verify(columns, vertices, syndrome)
        values = interpolate(columns, syndrome)
        assert all(x == graph_coefficient(vertices, edges, mask, syndrome)
                   for mask, x in enumerate(values))
        if any(values):
            degree_profiles.add(tuple(max(i.bit_count() for i, x in enumerate(values) if x % p)
                                      for p in (2, 4, 8, 16, 32, 3)))
    return entries, sorted(degree_profiles)


def adaptive_corner_control():
    def transcript(word):
        if word[0] == 0:
            return ((0, 0), (1, word[1]))
        if word[2] == 1:
            return ((0, 1), (2, 1))
        return ((0, 1), (2, 0), (3, word[3]))

    words = list(product((0, 1), repeat=4))
    leaves = {transcript(word) for word in words}
    identities = local_sums = 0
    for word in words:
        guards = 0
        for leaf in leaves:
            pins = dict(leaf)
            guard = int(all(word[site] == value for site, value in leaf))
            assert guard == (transcript(word) == leaf)
            guards += guard
            free = [site for site in range(4) if site not in pins]
            local = 0
            for suffix in product((0, 1), repeat=len(free)):
                reduced = int(all(word[site] == value for site, value in zip(free, suffix)))
                full = pins | dict(zip(free, suffix))
                assert guard * reduced == int(all(word[i] == full[i] for i in range(4)))
                local += reduced
                identities += 1
            assert local == 1
            local_sums += 1
        assert guards == 1
    return sorted(map(len, leaves)), identities, local_sums


if __name__ == "__main__":
    entries = sum(verify(columns, 2, syndrome) for columns in product(range(4), repeat=4)
                  for syndrome in range(4))
    rng = Random(12711)
    for _ in range(64):
        columns = [rng.randrange(16) for _ in range(rng.randrange(1, 9))]
        entries += sum(verify(columns, 4, syndrome) for syndrome in range(16))
    print("Integer coefficients checked on binary matrices", entries)
    bipartite = [(u,v) for u in range(3) for v in range(3,6)]
    prism = list(combinations(range(3), 2)) + list(combinations(range(3,6), 2))
    prism += [(u,u+3) for u in range(3)]
    print("K3,3", graph_checks(6, bipartite))
    print("Triangular prism", graph_checks(6, prism))
    print("Disconnected graph with loop, isolated vertex and parallel edges",
          graph_checks(6, [(0,1),(0,1),(1,2),(2,0),(3,4),(3,3)]))
    print("Adaptive leaf depths, guarded input identities, local sums", adaptive_corner_control())
