"""Exact cut, projected identity, and strip controls for the grid gate-budget bound."""

from collections import Counter
from itertools import permutations


def set_bits(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def checkerboard(side):
    """List (white, black) sites of the open grid, once per edge."""
    edges = []
    for u in range(side * side):
        row, col = divmod(u, side)
        for v in (u + 1 if col + 1 < side else -1,
                  u + side if row + 1 < side else -1):
            if v >= 0:
                edges.append((u, v) if (row + col) % 2 else (v, u))
    return edges


def outputs(x, edges):
    y = x
    for white, black in edges:
        y ^= ((x >> white) & 1) << black
    return y


def columns(n, edges):
    result = [1 << u for u in range(n)] * 2
    for white, black in edges:
        result[white] |= 1 << black
    return result


def subset_ranks(cols):
    """Binary column rank for every submask, adding and rolling back one pivot."""
    ranks = bytearray(1 << len(cols))
    pivots = [0] * max(col.bit_length() for col in cols)

    def visit(start, mask, dim):
        ranks[mask] = dim
        for i in range(start, len(cols)):
            col = cols[i]
            while col:
                p = col.bit_length() - 1
                if not pivots[p]:
                    break
                col ^= pivots[p]
            if col:
                pivots[p] = col
            visit(i + 1, mask | (1 << i), dim + bool(col))
            if col:
                pivots[p] = 0

    visit(0, 0, 0)
    return ranks


def cut_dimensions(n, edges):
    ranks = subset_ranks(columns(n, edges))
    full = len(ranks) - 1
    return bytearray(r + ranks[full ^ mask] - n for mask, r in enumerate(ranks))


def best_order_width(dims):
    best = bytearray(len(dims))
    for mask in range(1, len(dims)):
        best[mask] = max(dims[mask], min(best[mask ^ (1 << i)] for i in set_bits(mask)))
    return best[-1]


def literal_rank(words, mask, prime):
    """Eliminate the literal 0/1 flattening after dropping empty rows and columns."""
    left = sorted({w & mask for w in words})
    right = sorted({w & ~mask for w in words})
    pivots = {}
    for row in left:
        entries = [int((row | col) in words) for col in right]
        for j in range(len(right)):
            if not entries[j]:
                continue
            if j not in pivots:
                inverse = pow(entries[j], -1, prime)
                pivots[j] = [(v * inverse) % prime for v in entries]
                break
            factor = entries[j]
            entries = [(v - factor * p) % prime for v, p in zip(entries, pivots[j])]
    return len(pivots)


def check_literal_cuts():
    n = 4
    edges = checkerboard(2)
    dims = cut_dimensions(n, edges)
    checks = 0
    for rhs in range(1 << n):
        valid = {x | ((outputs(x, edges) ^ rhs) << n) for x in range(1 << n)}
        for cut, dim in enumerate(dims):
            for prime in (2, 3):
                assert literal_rank(valid, cut, prime) == 1 << dim
                checks += 1
    return checks


def check_strips():
    widths = {}
    checks = 0
    for side in (2, 3):
        n = side * side
        edges = checkerboard(side)
        for width in range(1, side + 1):
            cross = [(a, b) for a, b in edges if (a % side) // width != (b % side) // width]
            kept = [edge for edge in edges if edge not in cross]
            assert len(cross) == side * ((side - 1) // width)
            for x in range(1 << n):
                recoded = outputs(x, edges)
                for a, b in cross:
                    recoded ^= ((x >> a) & 1) << b
                assert recoded == outputs(x, kept)
                checks += 1
            widths[side, width] = best_order_width(cut_dimensions(n, kept))
        assert best_order_width(cut_dimensions(n, [])) == 1
    assert widths == {(2, 1): 1, (2, 2): 2, (3, 1): 1, (3, 2): 2, (3, 3): 3}
    return widths, checks


def scramble(word, write, perm):
    """A bijection on each unwritten fiber, with a nonlinear external control."""
    written_mask = sum(1 << i for i in write)
    external = word & ~written_mask
    local = sum(((word >> i) & 1) << j for j, i in enumerate(write))
    control = (external & (external >> 1)).bit_count() + 2 * external.bit_count()
    image = (perm[local] ^ control) % len(perm)
    return external | sum(((image >> j) & 1) << i for j, i in enumerate(write))


def check_projected_identities():
    n = 9
    edges = checkerboard(3)
    low = (1 << n) - 1
    full = (1 << (2 * n)) - 1
    base = [x | (outputs(x, edges) << n) for x in range(1 << n)]
    maps = [(pair, perm) for pair in ((0, n + 8), (1, 7), (n, n + 4))
            for perm in permutations(range(4))]
    # The 3-bit permutation controlled on its other two internal bits is nonlinear.
    maps.append(((0, 5, n + 8), (0, 1, 2, 3, 4, 5, 7, 6)))
    orders = [range(2 * n), [v for i in range(n) for v in (i, n + i)],
              [(7 * i) % (2 * n) for i in range(2 * n)]]
    cuts = {0}
    for order in orders:
        mask = 0
        for i in order:
            mask |= 1 << i
            cuts.add(mask)

    identities = splices = atoms = 0
    for write, perm in maps:
        written = sum(1 << i for i in write)
        wx = written & low
        wy = written >> n
        touched_rows = wx | wy
        for a, b in edges:
            if wx & (1 << a):
                touched_rows |= 1 << b
        # Also delete an untouched row from some tiles to exercise exterior summation.
        keep = low & ~touched_rows & ~(1 << 6)
        pins = low & ~(wx | keep)
        visible = keep | (keep << n)
        actual = {scramble(w, write, perm) for w in base}
        assert len(actual) == len(base)
        projected = Counter(w & visible for w in actual if not w & pins)
        lifts = {}
        for x in range(1 << n):
            if x & ~keep:
                continue
            w = x | (outputs(x, edges) << n)
            lifts[w & visible] = scramble(w, write, perm)
        assert projected == {w: 1 << wx.bit_count() for w in lifts}
        atoms += len(projected)

        local_sites = list(set_bits(keep))
        local_index = {v: i for i, v in enumerate(local_sites)}
        local_edges = [(local_index[a], local_index[b]) for a, b in edges
                       if a in local_index and b in local_index]
        local_dims = cut_dimensions(len(local_sites), local_edges)
        wires = local_sites + [n + v for v in local_sites]
        for cut in sorted(cuts):
            local_cut = sum(((cut >> v) & 1) << i for i, v in enumerate(wires))
            reps = {}
            for local, extended in lifts.items():
                left = local & cut
                syndrome = (outputs(left & low, edges) ^ (left >> n)) & keep
                reps.setdefault(syndrome, extended)
            assert len(reps) == 1 << local_dims[local_cut]
            for i, u in reps.items():
                for j, v in reps.items():
                    splice = (u & cut) | (v & (full ^ cut))
                    assert (splice in actual) == (i == j)
                    splices += 1
            identities += 1
    return len(maps), identities, splices, atoms


if __name__ == "__main__":
    print("Literal affine flattening ranks over F2 and F3:", check_literal_cuts())
    widths, actions = check_strips()
    print("Minimum maximal cut exponent by (side, strip width):", widths)
    print("Whole strip CNOT controls:", actions)
    print("Controlled maps, lifted identities, individual entries, projected atoms:",
          *check_projected_identities())
