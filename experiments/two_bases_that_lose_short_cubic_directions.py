"""A full-rank obstruction to freezing two independent decoder halves."""
from collections import Counter
from itertools import combinations
from math import comb

from fair_selector_mass_on_the_cubic_graph import cubic, linear, run
from paired_decoder_columns_with_interleaved_permissions import words
from sidon_interfaces import rank


def crossed(n):
    """Column and membership in a supplied partition into two bases."""
    if n == 1:
        return [(1, 0), (1, 1)]
    assert not n % 2
    d = n//2
    return [((1 << (i+d)) | (a << i), a)
            for i in range(d) for a in (0, 1)] + crossed(d)


def pivots(columns):
    basis = {}
    take = []
    for j, v in enumerate(columns):
        w = v
        while w and w.bit_length() in basis:
            w ^= basis[w.bit_length()]
        if w:
            basis[w.bit_length()] = w
            take.append(j)
    return take


def layers(n):
    tagged = crossed(n)
    assert all(rank(x for x, a in tagged if a == i) == n for i in (0, 1))
    columns = [x for x, _ in tagged]
    ranks = []
    while columns:
        basis = set(pivots(columns))
        ranks.append(len(basis))
        columns = [c for i, c in enumerate(columns) if i not in basis]
    assert ranks == [n >> j for j in range(n.bit_length())]+[1]
    return ranks


def instance(n):
    assert n > 1
    columns = [x for x, _ in crossed(n)]
    g = [(0, 1)]*(2*n)
    for i in range(n//2):
        g[2*i] = (1 << (2*i+1), 0)
        g[2*i+1] = (sum(1 << j for j in range(n, 2*n) if columns[j] >> i & 1), 0)
    return g, columns


def flip_and_slice(n, mask, flips, frozen):
    # Free slots carry physical bits in reoriented coordinates. Every other
    # slot is computed using the frozen *original* control.
    g, columns = instance(n)

    def out(u):
        x = 0
        for i in reversed(range(2*n)):
            guard = ((x & g[i][0]).bit_count() ^ g[i][1]) & 1
            if mask >> i & 1:
                v = (u >> i & 1) ^ ((flips >> i & 1) & guard)
            else:
                v = (frozen >> i & 1) & guard
            x |= v << i
        return linear(columns, x)

    c = out(0)
    return [out(1 << j) ^ c for j in range(2*n) if mask >> j & 1]


def partitions(n):
    full, top = (1 << (2*n))-1, (1 << n)-1
    both, reoriented, fail = 0, 0, 0
    for flips in range(1 << n):
        # Reorienting free lower flags only changes the offset.
        raw = flip_and_slice(n, full, flips, 0)
        for chosen in combinations(range(2*n), n):
            mask = sum(1 << j for j in chosen)
            if rank(raw[j] for j in chosen) < n or rank(raw[j] for j in range(2*n)
                                                        if not mask >> j & 1) < n:
                continue
            if flips:
                reoriented += 1
                continue
            both += 1
            assert all(((mask >> (2*i)) & 3) in (1, 2) for i in range(n//2))
            complement = full ^ mask
            residual_on = top & complement
            table = flip_and_slice(n, mask, 0, residual_on)
            assert rank(table) == n//2
            kernel = []
            for j in range(n//2, n):
                extra = next(w for w in words((1 << (n//2))-1)
                             if linear(table, w) == table[j])
                kernel.append(extra | (1 << j))
            assert rank(kernel) == n//2 and all(w.bit_count() <= 3 for w in kernel)
            fail += 1
            # The rank loss is visible across the whole distribution of frozen controls.
            dist = Counter(rank(flip_and_slice(n, mask, 0, u)) for u in words(residual_on))
            assert dist == Counter({n-j: comb(n//2, j) for j in range(n//2+1)})
    assert not reoriented and fail == both == 1 << n
    print("rank, ordered splits, changed upper orientation, obstruction", n, both, reoriented, fail)


def weights(b):
    g, columns = instance(2*b)
    measure = Counter(linear(columns, run(g, w)[0]) for w in range(1 << len(g)))
    for label in range(1 << (2*b)):
        scaled = 1
        for j in range(b):
            pair = ((label >> j) & 1) + 2*((label >> (b+j)) & 1)
            scaled *= (5, 2, 1, 0)[pair]
        assert measure[label] == scaled << b
    assert sum(v*v for v in measure.values()) == 120**b
    graph = cubic(b)
    print("width, hits, largest, denominator", b, sum(measure[v] for v in graph),
          max(measure[v] for v in graph), sum(measure.values()))


if __name__ == "__main__":
    for width in (2, 4, 8, 16, 32, 128, 512):
        print("basis, pass ranks", width, layers(width))
    for width in (2, 4, 8):
        partitions(width)
    for b in (2, 4):
        weights(b)
