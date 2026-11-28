"""Creation/deletion filtrations of terminal tables over the binary field."""

from itertools import combinations

from isolated_words_from_private_linear_fibers import basis
from which_terminal_tables_survive_symmetric_rank_two_elimination import realizable


def operators(n):
    moves = []
    for i in range(n):
        bit = 1 << i
        empty = sum(1 << s for s in range(1 << n) if not s & bit)
        occupied = empty << bit
        moves.append(lambda v, e=empty, b=bit: (v & e) << b)
        moves.append(lambda v, e=occupied, b=bit: (v & e) >> b)
    return moves


def filtration(n, state):
    active = [state] if state else []
    dims = [len(active)]
    moves = operators(n)
    while len(active) < 1 << n:
        larger = basis([*active, *(move(v) for move in moves for v in active)])
        if len(larger) == len(active):
            break
        active = larger
        dims.append(len(active))
    return dims


def tensor(n, a, b):
    return sum(a << ((1 << n)*j) for j in range(b.bit_length()) if b >> j & 1)


def main():
    exact = realizable(3)
    for f in range(1, 256):
        assert filtration(3, f) == ([1, 4, 7, 8] if f in exact else [1, 7, 8])
    eq = 129
    counts = [1]
    v = 1
    for k in range(1, 4):
        v = tensor(3*(k-1), v, eq)
        more = [0]*(len(counts)+2)
        for i, a in enumerate(counts):
            for j, b in enumerate([1, 6, 1]):
                more[i+j] += a*b
        counts = more
        assert filtration(3*k, v) == [sum(counts[:d+1]) for d in range(len(counts))]
        assert sum(counts) == 8**k
    for w in range(1, 8):
        slices = [0, 0]
        for h in range(8):
            code = sum(7 << (3*i) for i in range(3) if h >> i & 1)
            slices[(h & w).bit_count() % 2] |= 1 << code
        assert slices[0] ^ slices[1] == v
        assert filtration(9, slices[0]) == filtration(9, slices[1])
    majority = sum(1 << t for t in range(8) if t.bit_count() >= 2)
    assert majority in exact
    sparse_masks = 0
    for mask in range(1 << 9):
        triples = [(mask >> (3*i)) & 7 for i in range(3)]
        errors = [t not in (0, 7) for t in triples]
        syndrome = sum((((t ^ (t >> 1)) & 3) << (2*i)) for i, t in enumerate(triples))
        assert sum((a & syndrome).bit_count() % 2 == 0 for a in range(64)) == (32 if any(errors) else 64)
        for cap in range(sum(errors), 4):
            pairs = (entry for k in range(cap+1) for entry in combinations(errors, k))
            assert sum(all(entry) for entry in pairs) % 2 == (not any(errors))
            sparse_masks += 1
        for witness in range(8):
            decoded = sum((t.bit_count() >= 2) << i for i, t in enumerate(triples))
            reply = sum(((majority >> t) & 1) for i, t in enumerate(triples) if witness >> i & 1)
            assert (reply & 1) == ((decoded & witness).bit_count() & 1)
    print(f'{sparse_masks} sparse-mask promises, all 64 linear validators and all 8 majority replies.')
    print('All 255 nonzero three-site filtration profiles and the exact 3-, 6-, 9-site copy powers.')
    print('All seven nonconstant three-bit parities have equal filtered dimensions at either pinned output.')


if __name__ == '__main__':
    main()
