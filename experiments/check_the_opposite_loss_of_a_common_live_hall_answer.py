"""Verify the exceptional pair in a half of the sixty retained terminals.

The high tests and payment inequalities are necessary conditions only.
Row membership is recomputed before testing any permitted omissions.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product

from check_a_virtual_answer_before_the_last_hall_puncture import (
    AXES, BITS, KEEP, LOSS, MASK, WORDS, COST, extends, set_one, triple_rows,
)
from omitted_hall_profiles_away_from_a_fixed_edge import omitted_masks


@cache
def charts(j, source):
    return tuple(tuple(frozenset(v for v in KEEP if extends(v, set_one(s, j, source)))
                       for s in triple_rows(t))
                 for t in combinations([i for i in AXES if i != j], 3))


def screen():
    assert len(KEEP) == 60
    for source, g in LOSS:
        assert COST[g] == 4 and g & ~MASK[source] == 0
    # The common tag appears on some other live axis, so it is legal at D.
    ordinary = {w: tuple(g for _, g in LOSS if w not in WORDS[g])
                for w in WORDS[508] if w.bit_count() == 4}
    assert ordinary == {30: (502, 381), 39: (506,), 46: (502,),
                        54: (381,), 58: (502,), 60: (381,)}
    print("Lost local four-sets at D", ordinary)
    excluded = tuple(omitted_masks())
    assert len(set(excluded)) == len(excluded) == 4886
    full = (1 << len(excluded)) - 1

    @cache
    def uncharged(row):
        mask = 0
        for v in row:
            index = sum((v[i]-1) << (4-i) for i in range(5))
            mask |= 1 << index
        return sum(1 << i for i, m in enumerate(excluded) if not mask & ~m)

    sizes, cases, sides, rivals = Counter(), Counter(), set(), Counter()
    for live in product(BITS, repeat=6):
        z = tuple(3-b for b in live)
        for j in AXES:
            # A live hit and a guarded surviving symbol determine a
            # constant slice. Two distinct live hits have a large overlap.
            rest = tuple(i for i in AXES if i != j)
            for source in BITS:
                half = {v for v in KEEP if v[j] == source}
                for i, k in combinations(rest, 2):
                    assert len([v for v in half if v[i] == live[i] and v[k] == live[k]]) >= 4
                # Half at i, fixed guard parent at j, further symbol k.
                # It always has at least four points, so a constant half
                # must realize the dominant label of the i-slice.
                for i, k in product(rest, repeat=2):
                    for bit in BITS:
                        if i != k or bit == live[i]:
                            assert sum(v[i] == live[i] and v[k] == bit for v in half) >= 4
                tests = charts(j, source)
                assert len(tests) == 10
                for test in tests:
                    assert len(test) == 8 and set().union(*test) == half
                    assert sum(map(len, test)) == len(half)
                    for pair in test:
                        sizes[len(pair)] += 1
                        if len(pair) != 2 or z not in pair:
                            continue
                        other, = pair - {z}
                        assert sum(a == b for a, b in zip(live, other)) == 1
                        assert z[:4].count(2) == 1 and z[:4] == other[:4]
                        assert source != live[j]
                        sides.add((live, j))
                        cases[j < 4, source] += 1
                        # Only the pair is switched. Away from it the
                        # common color is legal, or is forbidden and
                        # then the entire row must be uncharged.
                        refusals = 0
                        for candidates in tests:
                            assert sum(r.isdisjoint(pair) for r in candidates) >= 6
                            once = twice = 0
                            for r in candidates:
                                if r <= pair:
                                    ok = full
                                elif not r.isdisjoint(pair):
                                    ok = 0
                                else:
                                    ok = uncharged(r)
                                twice |= once & ok
                                once |= ok
                            refusals += not twice
                        assert refusals
                        rivals[refusals] += 1
    assert set(sizes) == {0, 2, 3, 4}
    assert len(sides) == 80 and cases == {(True, 1): 96, (False, 1): 16, (False, 2): 16}
    print("Sizes incl both source signs", dict(sorted(sizes.items())))
    print("Antipode pairs by first-four tag and source", cases, "distinct axes and signs", len(sides))
    print("Tests excluding all 4,886 omission profiles individually per pair", sorted(rivals.items()))


if __name__ == "__main__":
    screen()
