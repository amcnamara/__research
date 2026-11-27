"""Exact controls for decoding parity signs on full abelian group tables."""

from collections import Counter
from itertools import product
from random import Random


class Group:
    def __init__(self, moduli):
        self.moduli = moduli
        self.coords = list(product(*(range(q) for q in moduli)))
        lookup = {x: i for i, x in enumerate(self.coords)}
        self.n = len(self.coords)
        self.sites = range(self.n)
        self.add = [[lookup[tuple((a + b) % q for a, b, q in zip(x, y, moduli))]
                     for y in self.coords] for x in self.coords]
        self.neg = [lookup[tuple(-a % q for a, q in zip(x, moduli))] for x in self.coords]
        self.even = [i for i, q in enumerate(moduli) if not q % 2]
        self.involutions = [
            lookup[tuple(q // 2 if i == axis else 0 for i, q in enumerate(moduli))]
            for axis in self.even
        ]

    def sector(self, i, j, alpha):
        x, y = self.coords[i], self.coords[j]
        return sum(b * ((x[k] + y[k]) // self.moduli[k])
                   for k, b in zip(self.even, alpha)) % 2


def majority(weight, total):
    return int(2 * weight > total)


def sample(group, alpha, factors):
    a, b, c = factors
    return [[a[i] ^ b[j] ^ c[group.add[i][j]] ^ group.sector(i, j, alpha)
             for j in group.sites] for i in group.sites]


def syndrome(group, table):
    add, sites = group.add, group.sites
    return tuple(majority(sum(table[i][j] ^ table[add[i][h]][j]
                              ^ table[i][add[j][h]] ^ table[add[i][h]][add[j][h]]
                              for i in sites for j in sites), group.n**2)
                 for h in group.involutions)


def normalize(group, table, t):
    add, sites = group.add, group.sites
    anchors = [(r, add[t][group.neg[r]]) for r in sites]
    return [[majority(sum(table[r][s] ^ table[add[r][x]][s]
                          ^ table[r][add[s][y]] ^ table[add[r][x]][add[s][y]]
                          for r, s in anchors), group.n)
             for y in sites] for x in sites]


def complete_coboundary(group, F):
    n, sites, add = group.n, group.sites, group.add
    retained = []
    for x in sites:
        bad = sum(F[x][u] ^ F[x][v] ^ F[u][w] ^ F[add[x][u]][w]
                  for u in sites for v in sites for w in [add[v][group.neg[u]]])
        if 36 * bad <= 5 * n**2:
            retained.append(x)
    keep = set(retained)
    pivots = {}
    for x in retained:
        for y in retained:
            h = add[x][y]
            if h not in keep:
                continue
            rhs = majority(sum(F[x][z] ^ F[y][add[x][z]] ^ F[h][z] for z in sites), n)
            mask = (1 << x) ^ (1 << y) ^ (1 << h)
            while mask:
                i = mask.bit_length() - 1
                if i not in pivots:
                    pivots[i] = mask, rhs
                    break
                row, value = pivots[i]
                mask, rhs = mask ^ row, rhs ^ value
            if not mask and rhs:
                return None, keep
    answer = 0
    for i, (row, rhs) in sorted(pivots.items()):
        if (row & answer).bit_count() % 2 != rhs:
            answer |= 1 << i
    return [(answer >> x) & 1 for x in sites], keep


def distance(S, T):
    return sum(x != y for row_s, row_t in zip(S, T) for x, y in zip(row_s, row_t))


def trial(group, S, t):
    """One tested sum anchor. Phase coset and all row/column anchors are inferred."""
    sites, add = group.sites, group.add
    alpha = syndrome(group, S)
    table = [[S[i][j] ^ group.sector(i, j, alpha) for j in sites] for i in sites]
    h, _ = complete_coboundary(group, normalize(group, table, t))
    if h is None:
        return None
    best = None
    for r in sites:
        s = add[t][group.neg[r]]
        a = [table[i][s] ^ h[add[i][group.neg[r]]] for i in sites]
        b = [table[r][j] ^ h[add[j][group.neg[s]]] for j in sites]
        c = [h[add[k][group.neg[t]]] for k in sites]
        for constant in (0, 1):
            T = sample(group, alpha, (a, b, [x ^ constant for x in c]))
            errors = distance(T, S)
            if best is None or errors < best[0]:
                best = errors, T
    return best


def linewise(group, S):
    sites, add = group.sites, group.add
    alpha = syndrome(group, S)
    table = [[S[i][j] ^ group.sector(i, j, alpha) for j in sites] for i in sites]
    c, kept = complete_coboundary(group, normalize(group, table, 0))
    assert kept == set(sites)
    matrix = [[table[i][j] ^ c[add[i][j]] for j in sites] for i in sites]
    a = [majority(sum(matrix[i][j] ^ matrix[0][j] for j in sites), group.n) for i in sites]
    b = [majority(sum(matrix[i][j] ^ a[i] for i in sites), group.n) for j in sites]
    return sample(group, alpha, (a, b, c))


def square_marginals(group):
    """Count individual query locations with a fixed canonical choice of half."""
    sites, add, neg = group.sites, group.add, group.neg
    doubles = {add[i][i]: i for i in sites}
    reps = {}
    for x in sites:
        coset = frozenset(add[x][h] for h in doubles)
        reps[x] = min(coset)
    counts = [Counter() for _ in range(4)]
    for x, i, z in product(sites, repeat=3):
        anchor = add[i][reps[add[x][neg[i]]]]
        e = doubles[add[anchor][neg[x]]]
        s = add[x][neg[z]]
        cells = [(z, s), (add[z][e], s), (z, add[s][e]), (add[z][e], add[s][e])]
        assert add[add[x][e]][e] == anchor
        for count, cell in zip(counts, cells):
            count[cell] += 1
    for count in counts:
        assert len(count) == group.n**2 and set(count.values()) == {group.n}


def square_trial(group, S, row_seed, col_seed):
    """Enumerate the quotient offsets for one pair of seeds and the detected sector."""
    sites, add, neg = group.sites, group.add, group.neg
    alpha = syndrome(group, S)
    received = [[S[i][j] ^ group.sector(i, j, alpha) for j in sites] for i in sites]
    halves = {add[i][i]: i for i in sites}
    rep = [min(add[x][h] for h in halves) for x in sites]
    parts = []
    for part, (seed, z) in enumerate(((row_seed, col_seed), (col_seed, row_seed),
                                      (add[row_seed][col_seed], row_seed))):
        relative = []
        for x in sites:
            anchor = add[seed][rep[add[x][neg[seed]]]]
            step = halves[add[anchor][neg[x]]]
            left = z
            right = add[x][neg[z]]
            bit = 0
            for r, s in ((left, right), (add[left][step], right),
                         (left, add[right][step]), (add[left][step], add[right][step])):
                i, j = ((add[r][s], neg[s]), (neg[s], add[r][s]), (r, s))[part]
                bit ^= received[i][j]
            relative.append(bit)
        gauges = []
        toggle = {v: j for j, v in enumerate(sorted(set(rep)))}
        for mask in range(1 << len(toggle)):
            gauges.append([v ^ ((mask >> toggle[rep[x]]) & 1) for x, v in enumerate(relative)])
        parts.append(gauges)
    return min(distance(S, sample(group, alpha, factors)) for factors in product(*parts))


def main():
    rng = Random(61)
    total_sectors = 0
    for moduli in ((4,), (2, 2), (4, 2), (6,), (3, 3)):
        group = Group(moduli)
        square_marginals(group)
        for alpha in product((0, 1), repeat=len(group.even)):
            factors = [[rng.randrange(2) for _ in group.sites] for _ in range(3)]
            S = sample(group, alpha, factors)
            assert syndrome(group, S) == alpha
            assert trial(group, S, 0)[0] == 0
            total_sectors += 1

    group = Group((12,))
    factors = [[rng.randrange(2) for _ in group.sites] for _ in range(3)]
    T = sample(group, (1,), factors)
    for i in group.sites:
        S = [row[:] for row in T]
        S[i][(5 * i + 2) % group.n] ^= 1
        distance_to_input, recovered = min((trial(group, S, t) for t in group.sites),
                                            key=lambda entry: entry[0])
        assert distance_to_input == 1 and recovered == T

    group = Group((6,))
    factors = [[rng.randrange(2) for _ in group.sites] for _ in range(3)]
    original = sample(group, (1,), factors)
    noisy = [row[:] for row in original]
    noisy[1][5] ^= 1
    assert min(square_trial(group, noisy, i, j) for i in group.sites for j in group.sites) == 1

    group = Group((24,))
    factors = [[rng.randrange(2) for _ in group.sites] for _ in range(3)]
    T = sample(group, (1,), factors)
    S = [row[:] for row in T]
    for i in group.sites:
        S[i][i] ^= 1
    assert linewise(group, S) == T

    group = Group((2, 2, 2, 2, 2, 2))
    factors = [[rng.randrange(2) for _ in group.sites] for _ in range(3)]
    alpha = (1, 0, 1, 1, 0, 1)
    T = sample(group, alpha, factors)
    S = [row[:] for row in T]
    for i in range(8):
        S[i][group.add[7][group.neg[i]]] ^= 1
    assert 288 * distance(S, T) < group.n**2
    assert syndrome(group, S) == alpha
    best, recovered = trial(group, S, 0)
    assert best == 8 and recovered == T

    # An adversary scrambles most of one normalized row; the reliability
    # statistic rejects that offset and the remaining constraints stay feasible.
    f = [rng.randrange(2) for _ in group.sites]
    F = [[f[x] ^ f[y] ^ f[group.add[x][y]] for y in group.sites] for x in group.sites]
    for y in range(32):
        F[3][y] ^= 1
    h, retained = complete_coboundary(group, F)
    assert retained == set(group.sites) - {3}
    assert all(h[x] ^ h[y] ^ h[group.add[x][y]] == F[x][y]
               for x in retained for y in retained if group.add[x][y] in retained)
    print(f"{total_sectors} exact phase sectors; 5 square-marginal counts; "
          "one cyclic coset-square recovery; 12 noisy cyclic recoveries; 24 corrupted rows and columns; 64-site six-carry recovery with 8 flips; "
          "one corrupted offset removed")


if __name__ == "__main__":
    main()
