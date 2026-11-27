"""Exact finite controls for the signed parity and finite-field clause lift."""

from collections import defaultdict
from itertools import product


def multiply(i, j, size):
    polynomial = {4: 0b111, 8: 0b1011}[size]
    value = 0
    while j:
        if j & 1:
            value ^= i
        j >>= 1
        i <<= 1
        if i & size:
            i ^= polynomial
    return value


def lift(nae, size, colors):
    counts = defaultdict(int)
    out = []
    for support, signs in nae:
        assert tuple(sorted(support)) == support
        even = signs ^ (7 if signs.bit_count() % 2 else 0)
        slot = counts[support]
        counts[support] += 2
        assert slot+2 <= colors
        for i, j, k in product(range(size), repeat=3):
            color = (multiply(i, j, size) ^ k) & (colors-1)
            if color in (slot, slot+1):
                sites = tuple(v*size + a for v, a in zip(support, (i, j, k)))
                out.append((sites, even ^ (7 if color == slot+1 else 0)))
    assert len({s for s, _ in out}) == len(out)
    assert len(out) == 2 * len(nae) * size**3 // colors
    return out


def plant(rows, word):
    planted = []
    edges = defaultdict(list)
    for scope, signs in rows:
        actual = sum(((word >> i) & 1) << j for j, i in enumerate(scope))
        pattern = actual ^ 2
        if (pattern ^ signs).bit_count() % 2:
            pattern ^= 7
        planted.append((scope, pattern))
        i, j = scope[:2]
        diff = 1 ^ (pattern & 1) ^ ((pattern >> 1) & 1)
        edges[i].append((j, diff))
        edges[j].append((i, diff))
    answer = {}
    for root in edges:
        if root in answer:
            continue
        answer[root] = 0
        todo = [root]
        while todo:
            i = todo.pop()
            for j, diff in edges[i]:
                choice = answer[i] ^ diff
                if j in answer:
                    assert answer[j] == choice
                else:
                    answer[j] = choice
                    todo.append(j)
    solution = sum(v << i for i, v in answer.items())
    assert score(planted, solution)[0] == 0
    return planted


def score(rows, assignment):
    lost = defects = 0
    for scope, signs in rows:
        literals = sum(((assignment >> v) & 1) << j for j, v in enumerate(scope)) ^ signs
        lost += literals == 0
        defects += literals.bit_count() % 2 == 0
    return lost, defects


def product_control():
    size = 4
    masks = range(1 << size)
    fibers = [[] for _ in range(2)]
    for i, j, k in product(range(size), repeat=3):
        fibers[(multiply(i, j, size) ^ k) & 1].append((i,j,k))
    checked = 0
    for a,b,c in product(masks, repeat=3):
        independent_sum = (size-2*a.bit_count())*(size-2*b.bit_count())*(size-2*c.bit_count())
        for fiber in fibers:
            color_sum = sum(1-2*(((a>>i) ^ (b>>j) ^ (c>>k)) & 1) for i,j,k in fiber)
            delta = 2*color_sum - independent_sum
            assert size * delta**2 <= size**6
            checked += 1
    return checked


def exact_tripartite_costs(rows, size, parity=False):
    # Fix groups A and B, then optimize each bit in C independently.
    tables = [[[[[0, 0] for _ in range(2)] for _ in range(2)]
               for _ in range(size)] for _ in range(size)]
    for (i, bj, ck), signs in rows:
        rejected = (0, 3, 5, 6) if parity else (0,)
        for literal_word in rejected:
            bits = signs ^ literal_word
            tables[i][ck-2*size][bits&1][(bits>>2)&1][(bits>>1)&1] |= 1 << (bj-size)
    minimum = len(rows)
    all_bits = (1 << size)-1
    for b in range(1 << size):
        costs = [[[[ (pairs[0] & (all_bits ^ b)).bit_count() + (pairs[1] & b).bit_count()
                    for pairs in by_z] for by_z in by_x] for by_x in by_k] for by_k in tables]
        for a in range(1 << size):
            profiles = [costs[i][k][(a>>i)&1] for k in range(size) for i in range(size)]
            loss = sum(min(map(sum, zip(*profiles[s:s+size]))) for s in range(0, size**2, size))
            minimum = min(minimum, loss)
    return minimum


def query_support():
    # Simulate two coherent whole-sign-row queries with an eight-path Hadamard mixer.
    n = 6
    supports = [(0, 1, 2), (1, 4, 5), (2, 3, 4), (0, 3, 5)]
    rows = [(s, p) for p in (0, 7) for s in supports]
    traces = []
    for hidden in range(1 << n):
        signs = [s for _, s in plant(rows, hidden)]
        amplitudes = [1] * 8
        for step in range(2):
            phases = [1-2*((signs[(j+step)%8] & ((3*j+step)%8)).bit_count() & 1)
                      for j in range(8)]
            amplitudes = [sum(a * p * (1-2*((j & k).bit_count() & 1))
                              for j, (a,p) in enumerate(zip(amplitudes,phases)))
                          for k in range(8)]
        traces.append(amplitudes)
    tested = 0
    for column in zip(*traces):
        nonzero = []
        for mask in range(1 << n):
            coeff = sum(a*(1-2*((h & mask).bit_count() & 1)) for h,a in enumerate(column))
            if coeff:
                nonzero.append(mask)
                assert mask.bit_count() in (0, 2, 4)
            tested += 1
        assert max(a*a for a in column)*(1 << n) <= len(nonzero)*sum(a*a for a in column)
    return tested


if __name__ == '__main__':
    print('GF(4) three-factor discrepancy comparisons:', product_control())
    paired = [((0, 1, 2), a) for a in range(8)] + [((0, 2, 3), a) for a in (0, 7)]
    profiles = [plant(paired, h) for h in range(16)]
    for w in range(16):
        defects = score(paired, w)[1]
        assert defects == len(paired)//2
        assert 4*sum(score(p, w)[0] for p in profiles) == 16*defects
    print('Planted signing/word comparisons:', 16**2)
    base = [((0, 1, 2), signs) for signs in (0, 3, 5, 6)]
    size = 8
    rows = lift(base, size, 8)
    assert all(plant(rows, h) for h in (0, 0xFFFF, 0x4C8A13))
    true_min = exact_tripartite_costs(rows, size)
    # The complete eight-color host pairs adjacent colors, hence its signed parity tensor
    # is the Hadamard character in the first two indices times a sign of the last index.
    best_correlation = max(sum(abs(sum(
        (1 - 2*((a >> i) & 1)) * (1-2*(multiply(i,j,size)&1))
        for i in range(size))) for j in range(size)) for a in range(1 << size))
    defect_min = (len(rows) - best_correlation*size)//2
    assert true_min == 42 and defect_min == exact_tripartite_costs(rows, size, parity=True) == 176
    print('Coherent hidden-sign amplitude coefficients:', query_support())
    print(f'{len(rows)} distinct GF(8) scopes; exact minimum OR loss {true_min}, '
          f'minimum odd-equation defect {defect_min}')
