"""Check all small reversal patterns and the actual numbered field acquisition.

The scorer supplies each large Gram bit from an independent enumeration
of its proved feasible range. Only the final two-site check runs a dense
Gram screen. No token rows, sign chart or assignments enter the learner.
"""
from functools import cache
from itertools import product
from random import Random

from check_the_conflicts_of_paired_demand_rows import Paired
from check_overlapping_partial_token_rows_on_both_marks import inputs, projected_fields
from first_integer_on_partial_signed_gram_sums import learn, plans, recover
from shared_integer_from_numbered_cubic_tables import totals
from signed_directions_in_several_numbered_field_rows import verify


@cache
def feasible(m, d, mismatched):
    """Independent enumerate by totals on matched and mismatched sites."""
    N = 30*(m-d)+13
    b = 30*mismatched
    k = 15*m
    values = {i+j for i in range(N-b+1) for j in range(b+1)
              if k-30*d <= i+b-j <= k+13}
    floor = max(0, k-30*d-b, b-k-13)
    assert values == set(range(floor, N-floor+1))
    for r in (13, 14):
        assert any(x % 15 == r for x in values)
    return values


def small():
    count = seen = negative = 0
    for m in range(3, 12):
        for d in range(1, (m-1)//2+1):
            listed = set(plans(m, d))
            for mask, x in listed:
                assert mask.bit_count() == m-1-d and not x & ~mask
            for truth, r in product(range(1 << (m-1)), (13, 14)):
                def failed(mask, x):
                    nonlocal seen
                    assert (mask, x) in listed
                    seen += 1
                    j = ((truth ^ x) & mask).bit_count()
                    return r not in feasible(m, d, j)
                info = {}
                assert learn(m, d, failed, info) == truth
                z = m-1-d-2*((truth ^ info['crossing']) & ((1 << (m-1-d))-1)).bit_count()
                assert z in (d, d+1) and d <= m-1-d
                negative += m-1-d-2*(truth & ((1 << (m-1-d))-1)).bit_count() <= -d-3
                count += 1
    print('Every hidden orientation and both first integers', count, seen, negative, flush=True)
    # A covered point beyond both thresholds need not give a usable crossing
    # without testing its complement and walking through flips.
    m, d, bits = 9, 1, 127
    failed = lambda g: 14 not in feasible(m, d, (bits ^ g).bit_count())
    assert failed(0) and failed(bits)
    assert failed(0b0000001) and not failed(0b0000011)
    assert failed(bits ^ 0b0000001)
    print('Opposite boundary, both endpoints fail', m, d, bits, flush=True)


def compare(ids, fields, answer, h, first):
    m = (len(ids)-13)//30
    seen = {}
    info = {}

    def ok(supp, signs, w):
        assert w == first
        assert len(ids)-len(supp) == 30*info_d
        assert h <= 30*info_d < h+30
        mismatch = sum(v != answer[i] for i, v in zip(supp, signs, strict=True))
        # Align to the root. Flipping all signs preserves the range.
        if mismatch % 30:
            mismatch = len(supp)-mismatch
        assert mismatch % 30 == 0
        values = feasible(m, info_d, mismatch//30)
        possible = totals(len(supp), verify(fields, supp, signs))
        assert possible[0] == w and set(possible) & values
        seen[supp, signs] = w in values
        return seen[supp, signs]

    info_d = (h+29)//30
    out = recover(fields, ids, h, ok, info)
    assert info['probes'] == len(seen)
    assert len({answer[t]*v for t, v in zip(ids, out, strict=True)}) == 1
    assert set(seen.values()) == {True, False}
    final = totals(len(ids), verify(fields, ids, out))
    assert (not set(range(15*m, 15*m+14)) & set(final)) == (first == 14)
    return info


def shuffled():
    for m, h in [(3, 30), (5, 31), (6, 1), (7, 59), (8, 30), (9, 120)]:
        rng = Random(m+146433)
        p = [j for j in range(m) for _ in range(30+13*(j == 0))]
        rng.shuffle(p)
        ids = tuple(rng.sample(range(10**6), len(p)))
        signs = tuple(rng.choice((1,-1)) for _ in p)
        for b in (0, 1, 2):
            fields = {}
            for q in (3,5):
                rows = []
                for j in range(m):
                    e = {(i,):v for i,v,t in zip(ids, signs, p, strict=True) if t == j}
                    e[()] = sum(v < 0 for v in e.values()) + b*(j == 0)
                    rows.append(e)
                rng.shuffle(rows)
                fields[q] = rows
            charges = []
            for flips in [0, (1 << (m-1))-1, rng.randrange(1 << (m-1))]:
                answer = {i:(-v if j and flips >> (j-1) & 1 else v)
                          for i,v,j in zip(ids, signs, p, strict=True)}
                result = compare(ids, fields, answer, h, 14 if b == 1 else 13)
                charges.append(result['probes'])
            print('Shuffled fields, h, shift, probes', m, h, b, charges, flush=True)


def actual():
    p = Paired(0, 3, reverse=2)
    for beta in (0, 1):
        tables, ids, (perm, classes) = inputs(p, beta, 3129)
        fields = projected_fields(tables, ids, multiple=True)
        # Reconstruct the generator's true orientations only for the scorer.
        inv = {v: u for u, v in enumerate(perm[:2*p.n])}
        answer = {}
        for t, (a, b) in zip(ids, classes, strict=True):
            i, = [inv[u] for u in a if u in inv]
            j, = [inv[u] for u in b if u in inv]
            assert i ^ j == 1 and t in a
            s = i//2+1
            answer[t] = 2*((i%2) ^ int(s in p.reversed_sites))-1
        info = compare(ids, fields, answer, 30, 13+beta)
        print('Paired numbered projection', len(tables), ids[:3], beta, info, flush=True)
        del tables, perm, classes, inv

    # One modular pattern and one real pattern agreeing everywhere except
    # the chosen omission. Verify all omissions with real placements.
    for i in range(p.nsites):
        x = [0]*p.nsites
        for j, group in enumerate(p.sites):
            for site in [a for a in group if a != i][:15-int(j == 0)]:
                x[site] = 1
            assert (sum(x[v] ^ int(6+v in p.reversed_sites) for v in group)
                    + int(j == 0)) % 15 == 0
        assert x[i] == 0 and sum(x) == p.size-1
        x[i] = 1
        pos = p.assign(x)
        assert len(set(pos.values())) == len(pos) == 2*p.size
        for t, v in pos.items():
            a, s, j = t
            assert v in p.leaves[t] and x[v] == s
            assert not s or pos[a, 0, j] != p.shift[v]
    print('Proper-support control, every omitted site', p.nsites, flush=True)


def small_screen():
    from global_moment_test_for_a_prescribed_cubic_syndrome import gram_screen
    # Arithmetic control with two pinned sites and repeated labels only.
    tables = {(0,): ((1,),), (1,): ((0,),)}
    for r in (13, 14):
        terms = ((0, 1),)*(r+15)+((1, 1),)*(58-r)
        assert len(terms) == 73
        assert not gram_screen(tables, 3, {}, total=(terms, r))
        assert gram_screen(tables, 3, {}, total=(terms, r+15))


if __name__ == '__main__':
    small_screen()
    small()
    shuffled()
    actual()
