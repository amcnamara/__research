"""Compare the two orders on the terminal Hall face and read the actual 33rd run."""

from base64 import b64decode
from json import loads
from zlib import decompress
from itertools import combinations
from random import Random

from check_hall_runs_on_ordered_triangular_blocks import worst_chain
from check_the_seventeenth_hall_run_on_eleven_per_shore import (
    ROOT, compile_padded, labels, native, permits, reference, set_bits,
)
from check_the_hidden_meets_in_a_terminal_hall_switch import (
    B, EXCEPTION, GRID, HORIZONTAL, R, VERTICAL, admitted, check_slice,
    compare, down, ideal, top,
)

# Two paths and 22 maximal switch continuations. The old grid order is
# unchanged. A pair stores level and signed label. Switches are 256 and 257.
REPLAYS = loads(decompress(b64decode(
    'eNrtW9Fu6yAM/ZWqz60Ut2Ul91eqPnRb9zppT1ea9u+3TdsEjA0GksB291JZEOMEOPhgu5/L94/X8wcs/yw+l9vL7+EAsF'
    'ps1NNxtThAcxX3nZjYmi9GW9sfL/Jy031Mu1ro7ilSWO9bPFiEGBrANXntXCvlGd34gKb7AL1a3BQuwnpnD2f23YThlXx6'
    'w1OMxL8203nRPH5d3rnbTJuft5ngsZnufS3SjWw0RZC3Zti3NtQaoN8a0Gwfy5/QaojdPhA3Z75Ft9mav/Dy1u0188s0oa'
    '2UpNHQb80N70jXbxqQhHvjbU+8w2L2XZO3xfpD1zN71DyiU5V60Okmte1GkWTA/H5mJU4jZEM9X9zcpueBj9dnhI8tELux'
    '9ybexkF96LY9g9GI2+Rm3MZ6DuDx4IFnhZxI1G2coiL1YR1MdcRBxKIUJpB78BSAyRnDZDifKcnZqa2NEqxjEjavMrW0fq'
    'lbIY1ICvnUsBtl3VFLxkEkwsAD6ZQLuU8PcgPe1rQBMFASbgWZQIFsFz4hULb6jQVKEt2SsoS1iG5dn5QQwNr5FkzItwiH'
    'Qk5wqBF7pOGB+wogEZ1XUxEvyAZKMwpQWuxRUsnPXYzkC9+YeDXVEi+WZPkaaebG063RHUpTNU5OccyL2t3k9sUrElC2Vf'
    'pwmSGRG2PHRofumkHi00wVHpK+ABhYp1CSQL0SW3mkFKVelSBF7aqmXr+RrhjmRcay6ASDT1/E0ebhXaOCoElHiUL+xHNp'
    'txspjHj5Vd+pCHJAXk1IgFSAD7lfSbmZ9HNiblo0Ud5ZpLmS3e1jVaTpMkGuotB4Sg1yBdiSmaUxEim8uhUO49KKdn7xSg'
    'vysJHvJiKcB2+h/5LBf7jzFxvnorlUkGzlPTt1nKskVvaNm1dkgWG3kQmWgdUOR44KNmXY/TE5a0kVB55AqdQGOrmDiBt4'
    '4nhWPvHKAAQ8SwDBtAaSH5KsIRom2Xg9Ia129IiWcUb7A1pCcHg0/HbLxLGK4mOTSq4oHkXkD0WqIV7G8O3KyFW6BZdc6R'
    'FjUwl0KfAGZaJYJXGiyxVs/caxcuJYbsQpMKf4gu2NSIVE+gWKFG7BRIwN4QQXbvUsxhXouqDIihLKybvWuuVtg3a5nIh1'
    'Aka35i9pyjuEs4eGM4jjtOj497OyoCPSs/CtWvBx5vPrRM0VlQN0kut0NIqmUVR4S+8Zu+gGme0+qhDB70ImqNjKF5lxix'
    'RszYOTkxYFsqJ5kLxOCA0EdRKuAgGtDL6VmPfjtEigzMS3YNYLPo+TwvVaZPf3K9iCSgq2lBKXZgVyjMJR23iUzJAAGR0l'
    'JwlKEmiXP1lYIe9qa6JdevKyrBCr0nWQrkpg8uKUalF1ibioUXvDKfGS3y5f6zrD9QSKX0/46ZBUYuXfQsi/Nabf4GdwIP'
    'm1wwgkKjJjAlHF7jFF8US6xfyfJFm77cCEK5mVBbRi/nYlCAPLXyFQ/usLNQWiYKMApZJQV0mgnJuMK/xMmXf1XybepRf4'
    '1PoULvEeabdIWQpM9A95hA1hWUrsfTrNj7i2rVxKDjaM5S0BjbD5OUpSpAUrYrtFClImR8bXP8Dwqxc=')))
X, Y = 256, 257
TRIO = VERTICAL, HORIZONTAL[1], HORIZONTAL[2]


def verify(slices):
    for enabled, data in slices.items():
        check_slice({g: (level, w if w < X else 0)
                     for g, (level, w) in data.items()}, enabled.bit_count())
        for level, w in data.values():
            if w >= X:
                assert w in (X, Y) and (enabled >> (w-X)) & 1
        # Both the level and the exact switch identity matter.
        for z, other in slices.items():
            if not z & ~enabled:
                compare(data, other)


def decode(key):
    return {int(k): {p: (level, w) for p, (level, w) in zip(GRID, rows, strict=True)}
            for k, rows in REPLAYS[key].items()}


def fixed(c):
    # Shift the earlier upper family up by one for the second switch.
    return {g: (level+1, w or X) for g, (level, w) in top(c).items()}


def orders():
    assert EXCEPTION == (B, R)
    overlap = down(TRIO)
    paths = [decode('order1'), decode('order2')]
    expected = {g: (10 if g in overlap else 11,
                    Y if g == EXCEPTION or g in overlap else X) for g in GRID}
    for path, left in zip(paths, (2, 1), strict=True):
        assert set(path) == {3, left, 0} and path[3] == expected
        verify(path)
        print('Enabled sets 3,', left, 'and 0. Final signed words',
              [w for _, w in path[0].values()])
    assert paths[0][0] != paths[1][0]
    # All three incident intersections of the exceptional corner are cheap.
    # In the fixed family they give the new neighboring certificate instead
    # of a direct bound at that corner.
    cases = [ideal(mask) for mask in range(4096) if admitted(ideal(mask))]
    blocked = {c for c in cases if overlap <= c}
    kept = set(cases) - blocked
    covers = {ideal(int(k, 16)): decode(k) for k in REPLAYS if k.startswith('0x')}
    assert len(kept) == 168 and len(blocked) == 4 and len(covers) == 22
    assert set(covers) == {c for c in kept if not any(c < d for d in kept)}
    for c in kept:
        witness = next(value for group, value in covers.items() if c <= group)
        assert set(witness) == {0, 1, 2, 3}
        verify({**witness, 3: fixed(c)})
    for c in blocked:
        data = fixed(c)
        assert data[EXCEPTION] == (12, -103)
        assert all(data[q] == (10, X) for q in TRIO)
        verify({3: data})
    print('Two-switch tables, covered cases and exclusions',
          len(covers), len(kept), len(blocked))


def paid(words, ranks, t):
    program, positive, negative, size = compile_padded(words, ranks, t)
    top = (ROOT, ROOT, *(1,)*t)
    chain = [top]
    for i, g in enumerate(top):
        seq = list(worst_chain(g, words, ranks)) if i < 2 else [1, 0]
        for h in seq[1:]:
            chain.append((*chain[-1][:i], h, *chain[-1][i+1:]))
    assert len(chain) == 29+t and not any(chain[-1])
    rng = Random(634013 + t)
    samples = chain + [tuple(rng.getrandbits(16) & g for g in top) for _ in range(384)]
    for j in range(t):
        spike = tuple(int(i == j) for i in range(t))
        samples.extend([(0, 0, *spike), (ROOT, ROOT, *spike)])
    order = [(j, e) for j, g in enumerate(top) for e in set_bits(g)]
    assert len(order) == 28+t == program.inputs
    raw = [sum(((gs[i] >> e) & 1) << j for j, gs in enumerate(samples)) for i, e in order]
    trace = program.evaluate(raw, (1 << len(samples))-1)

    def read(wires, j):
        return sum(((trace[w] >> j) & 1) << i for i, w in enumerate(wires))

    outputs, signatures = [], []
    for j, gs in enumerate(samples):
        actual = read(positive, j)
        assert actual == reference(gs, words)
        opposite = ((1 << len(positive))-1) ^ actual if actual else 0
        assert read(negative, j) == opposite
        if actual:
            assert actual.bit_count() == 9+t
            assert all(permits(gs, a, b) for a, b in combinations(set_bits(actual), 2))
        outputs.append(actual)
        signatures.append(read(program.inversions, j))
    starts = [j for j in range(len(chain)) if outputs[j] and
              (j == 0 or outputs[j-1] != outputs[j])]
    assert len(starts) == 14+t and len({signatures[j] for j in starts}) == 14+t
    assert len(program.inversions) == program.ops.count(2) == (13+t).bit_length()
    print('Side, inputs, unsigned and signed gates, inverters, cases and runs',
          8+t, len(order), size, len(program.ops), len(program.inversions),
          len(samples), len(starts), flush=True)
    j = starts[-1]
    assert chain[j-1][-2:] == (1, 1) and chain[j][-2:] == (0, 1)
    return [(chain[h], outputs[h]) for h in (j-1, j)]


if __name__ == '__main__':
    orders()
    words, ranks = labels()
    assert ranks[ROOT] == 7
    paid(words, ranks, 18)
    native(paid(words, ranks, 19))
