"""One common SAT variable orients all the two-point flags.
No reserve variable stays free. Only O(v) triples avoid the test.
"""

from math import comb

from paying_for_both_affine_operands_of_one_sat_test import bits, missed, pieces
from two_genuine_negative_rows_for_a_whole_sat_proof import Permissions, public


def scope(v, t):
    return 255 << (public(v, t) - 7)


def stress(v):
    solver = Permissions(v)
    cover = {(1, i, i + 1) for i in range(2, v, 2)}
    if v % 2 == 0:
        cover.add((1, v - 1, v))
    assert len(cover) == v // 2
    assert set().union(*map(set, cover)) == set(range(1, v + 1))
    spare = [(2, 3, i) for i in [4, 5, 6]]
    skip = cover | set(spare)
    active = sum(scope(v, t) for t in cover)
    switches = scope(v, spare[2])
    blocked = sum(scope(v, t) for t in skip)
    full = (1 << (8 * comb(v, 3))) - 1
    used = 0
    flags = []
    controls = []
    for a, rows in pieces(v):
        first = missed(v, a)
        second = missed(v, a ^ ((1 << v) - 1))
        flag = active & ~(first | second)
        assert flag.bit_count() == 6 * len(cover)
        assert all((f & ~flag).bit_count() >= 2 for f in flags)
        common = switches & ~(first | second)
        assert common.bit_count() == 6
        parityFix = common & -common
        group = []
        for row in rows:
            x = 1 << public(v, row)
            y = 1 << public(v, tuple(-j for j in row))
            if x & blocked:
                assert y & blocked
                continue
            assert first & x and second & y
            assert not (x | y) & used
            used |= x | y
            bad = flag | x | y
            if bad.bit_count() % 2 != len(flags) % 2:
                bad |= parityFix
            assert bad & first == x and bad & second == y
            group.append((bad, x, y))
        if not group:
            continue
        flags.append(flag)
        bad, x, y = group[0]
        solver.check(set(bits(bad)), False)
        solver.check(set(bits(bad ^ x)), True)
        solver.check(set(bits(bad ^ y)), True)
        controls.append(len(group))
    assert used == full ^ blocked
    assert sum(controls) * 2 == 8 * (comb(v, 3) - len(skip))
    # Assert the exact projection of every flag at the smaller sizes.
    if v <= 10:
        counts = [0] * len(flags)
        for a in range(1 << v):
            f = missed(v, a)
            for i, F in enumerate(flags):
                counts[i] += not f & F
        assert set(counts) == {2}
    print(
        "anchor, variables, omitted triples, groups, repaired pairs",
        1,
        v,
        len(skip),
        len(flags),
        sum(controls),
    )


if __name__ == "__main__":
    for v in (9, 10, 17, 22):
        stress(v)
