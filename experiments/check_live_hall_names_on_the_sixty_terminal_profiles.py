"""A charged loss forces near-unanimity on compatible terminal slices.

Check the retained half-slice geometry and the common label at a pair
of DIFFERENT live names. All choices of the labels and allowed prefix
payments are free. No proof search, SAT solver or precomputed table.
"""

from collections import Counter
from functools import cache, reduce
from itertools import combinations, product
from operator import and_

from check_a_virtual_answer_before_the_last_hall_puncture import (
    AXES, BITS, KEEP, LOSS, SHADES, triple_rows,
)
from check_one_hall_coordinate_before_dropping_a_guard import CODE, ENDS, P
from omitted_hall_profiles_away_from_a_fixed_edge import omitted_masks


def halves():
    stats = Counter()
    cases = 0
    for (i,a),(j,k) in product(product(AXES,BITS),SHADES):
        b = LOSS[k][0]
        if i == j and a != b:
            continue
        cases += 1
        vertices = {v for v in KEEP if v[i] == a and v[j] == b}
        free = sorted(set(AXES)-{i,j})
        for choice in product(BITS, repeat=len(free)):
            picked = [{v for v in vertices if v[q] == x}
                      for q,x in zip(free,choice,strict=True)]
            gaps = sum(not u & v for u,v in combinations(picked,2))
            # An omitted PPPP profile may break pairwise intersection.
            # One of the selected halves still meets every selected half.
            assert any(all(w & z for w in picked) for z in picked)
            assert len(vertices-set.union(*picked)) <= 1
            stats[gaps] += 1
    assert cases == 198 and stats == {0:3360,1:96}
    first = Counter("S" if c in "DEF" else c for v,c in zip(ENDS,CODE,strict=True)
                    if v[0] == P)
    assert first == {"S":27,"A":1}
    print("Compatible slices, missing pair intersections, prior first P", cases, stats, first)


def partitions(p=()):
    # Restricted growth strings label equivalence classes of actual
    # extracted live reports. Do not identify distinct names at one tag.
    if len(p) == 6:
        yield p
    else:
        for j in range(max(p,default=-1)+2):
            yield from partitions(p+(j,))


def bit(v):
    return 1 << sum((x-1) << (5-i) for i,x in enumerate(v))


@cache
def cylinder(fixed):
    return sum(bit(v) for v in KEEP if all(v[i] == a for i,a in fixed))


@cache
def tests(i,a):
    return tuple(tuple(cylinder(((i,a),)+tuple((j,s[j]) for j in t))
                       for s in triple_rows(t))
                 for t in combinations([k for k in AXES if k != i],3))


def mixed(signs,names):
    rows = [cylinder(((i,signs[i]),(j,signs[j]))) for i,j in combinations(AXES,2)
            if names[i] != names[j]]
    assert rows and all(rows)
    component = rows[0]
    while True:
        grown = component
        for row in rows:
            if row & component:
                grown |= row
        if component == grown:
            break
        component = grown
    assert all(not (row & ~component) for row in rows)
    return component


def obstruction():
    # Every actual unpaid set is contained in a maximal one, so it
    # suffices to test the latter for this monotone necessary condition.
    # Drop the excluded prefixes at bits 0,1. Give each other omitted
    # prefix both sixth-coordinate extensions, adjacent in this order.
    omitted = sorted(omitted_masks())
    assert len(omitted) == len(set(omitted)) == 4886
    masks = [sum(3 << (2*j) for j in range(2,32) if m >> j & 1) for m in omitted]
    all_sets = (1 << len(masks))-1

    @cache
    def no_payment(vertices):
        return sum(1 << j for j,x in enumerate(masks) if not vertices & ~x)

    groups = {s:tests(*s) for s in product(AXES,BITS)}
    sizes = Counter(x.bit_count() for panels in groups.values()
                    for panel in panels for x in panel)
    # 506 and 502 have the same parent symbol, so count only once here.
    assert min(s for s in sizes if s) >= 2
    ordinary = Counter()
    needed = Counter()
    inspected = 0
    for signs in product(BITS,repeat=6):
        for names in partitions():
            if max(names) == 0:
                continue
            inspected += 1
            vertices = mixed(signs,names)
            # Assume the common enabled color is ordinary. Each guard
            # symbol must have a nonempty ALL-switched cylinder by the
            # one-sided substitution theorem. Relax its payment demand.
            if not all(any(x and not x & vertices for panel in tree for x in panel)
                       for tree in groups.values()):
                continue
            shape = tuple(sorted(Counter(names).values()))
            ordinary[shape] += 1
            # For any source of the common answer's losing guard, a
            # high row meeting the mixed region must be wholly unpaid.
            for site,tree in groups.items():
                possible = []
                for panel in tree:
                    once = twice = 0
                    for x in panel:
                        ok = no_payment(x) if x & vertices else all_sets
                        twice |= once & ok
                        once |= ok
                    possible.append(twice)
                assert not reduce(and_,possible)
                depth = next(n for n in (1,2,3)
                             if any(not reduce(and_,c) for c in combinations(possible,n)))
                needed[shape,depth] += 1
                if (signs,names,site) == ((1,2,2,2,1,1),(0,0,0,0,1,1),(4,2)):
                    # Lex triples over positions 1,2,3,4,6.
                    assert depth == 3
                    assert not (possible[0] & possible[1] & possible[3])
                    assert all(x & y for x,y in combinations(possible,2))

    assert inspected == 12928 and ordinary == {(3,3):624,(2,4):16}
    assert needed == {((3,3),1):3744, ((3,3),2):3744, ((2,4),1):96,
                      ((2,4),2):80, ((2,4),3):16}
    print("Rows by number of retained extensions", sizes)
    print("Nonconstant choices, passing the switch test", inspected, ordinary)
    print("Fewest panels needed at the losing guard", needed)


if __name__ == "__main__":
    halves()
    obstruction()
