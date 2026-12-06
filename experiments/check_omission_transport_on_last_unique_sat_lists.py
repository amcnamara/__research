"""Direct signed-list controls for the decrease bound and its promised-circuit extension."""

from collections import Counter
from itertools import combinations
from math import comb

from check_named_clique_witnesses_on_ordinary_edge_permissions import read
from check_shared_negations_on_matching_products import negations, pack
from check_three_strata_at_the_last_unique_sat_lists import unique_word
from coupling_missing_addresses_in_punctured_sat_lists import (
    address_census, downward_transport, finite_partial_inverter, omission_weight_range,
    rise_bound, two_rises,
)
from hamming_weight_census_on_distinct_signed_sat_rows import saturated_rows
from optimal_positive_address_cuts_on_dense_sat_lists import (
    literal_leq, site_radius, stitched_witness_chain,
)
from sat_witness_inversions_on_permissions_and_binary_addresses import row_holds, write_fields
from three_positive_strata_on_dense_signed_sat_lists import compile_strata


def catalogue_controls():
    cases = 0
    for n in range(3, 32):
        literal = sorted(sum(a.bit_count() for a in scope) for scope in combinations(range(1, n+1), 3)
                         for _ in range(7))
        census = address_census(n)
        assert +census == Counter(literal)
        for r in range(comb(n-1, 2)):
            raw_range = sum(literal[-r:]) - sum(literal[:r]) if r else 0
            assert omission_weight_range(census, r) == raw_range
            cases += 1
    n, r = 31, 434
    width = omission_weight_range(address_census(n), r)
    assert width == 3612 and rise_bound(n, r) == 30
    assert min(site_radius(n, i)[1] for i in range(1, n+1)) == 354
    plan = compile_strata(n, r)
    assert plan.rails == 76 and len(negations(plan.final)) == 7
    for p in (6, 7, 8, 10, 16, 25, 36):
        for n in (2**p-1, 2**p-2):
            r = comb(n-1, 2)-1
            a = rise_bound(n, r)
            assert a <= 9*p-4 and (n+a).bit_length() <= p+1
    return cases, width, plan.rails


def holes_and_word(n, rows, word):
    b = comb(n-1, 2)
    negative = Counter()
    copies = Counter()
    signed = set()
    for row in rows:
        assert len({abs(v) for v in row}) == 3 and row_holds(row, word)
        signed.add(tuple(sorted(row, key=abs)))
        for v in row:
            copies[abs(v)] += 1
            if v < 0:
                negative[-v] += 1
    assert len(signed) == len(rows)
    decoded = sum(1 << (i-1) for i in range(1, n+1) if negative[i] <= 3*b)
    assert decoded == word
    if n <= 15:
        assert unique_word(n, rows) == word
    return Counter({i: 7*b-copies[i] for i in range(1, n+1)})


def transport_receipt(old, new):
    flows = downward_transport(old, new)
    sent, got = Counter(), Counter()
    for (a, b), amount in flows.items():
        assert a & b == b and amount > 0
        sent[a] += amount
        got[b] += amount
    assert sent == old and got == new
    return sum((a.bit_count()-b.bit_count())*amount for (a,b),amount in flows.items())


def lexical_trap():
    n, r = 31, 434
    word = 2**n-1
    catalogue = saturated_rows(n, word)
    removed = {(5,30,31), (2,30,31)}
    high = [row for row in catalogue if all(abs(x) >= 8 for x in row) and row not in removed]
    removed.update(high[:r-2])
    before = tuple(row for row in catalogue if row not in removed)
    after = tuple((5,30,31) if row == (1,30,31) else row for row in before)
    assert all(a == b or all(literal_leq(x,y) for x,y in zip(a,b)) for a,b in zip(before,after))
    old, new = (holes_and_word(n, rows, word) for rows in (before, after))
    assert sum(old.values()) == 3*r
    bad = sum(a & b != b for a,b in zip(sorted(old.elements()), sorted(new.elements())))
    assert bad == 2 and transport_receipt(old, new) == 1
    return len(before), sum(old.values()), bad


def chain_control(n, i, r):
    middle = two_rises(n, i, r)
    pair = (middle[0], middle[-1])
    word = None
    old_rows = old_holes = None
    peaks, steps = Counter(), Counter()
    falls = area = clauses = cases = 0
    def states():
        for node in stitched_witness_chain(n, i, r, pair):
            if node == pair[-1]:
                yield from middle[1:3]
            yield node
    for next_word, rows in states():
        holes = holes_and_word(n, rows, next_word)
        assert sum(holes.values()) == 3*r
        peaks |= holes
        if old_rows is not None:
            assert all(a == b or all(literal_leq(x,y) for x,y in zip(a,b)) for a,b in zip(old_rows,rows))
            area += transport_receipt(old_holes, holes)
            for j in range(n):
                if (next_word & ~word) >> j & 1:
                    steps[j] += 1
            falls += bool(word & ~next_word)
        old_rows, old_holes, word = rows, holes, next_word
        clauses += len(rows)
        cases += 1
    assert steps == {i-1: 2} and falls == n+2
    assert sum(peaks.values()) <= 3*r+area
    assert comb(n-1,2)*sum(steps.values()) <= 6*r+3*area
    assert sum(steps.values()) <= rise_bound(n,r)
    return cases, clauses, falls, area


def check_program(data, width, outputs, expected=None):
    c, outs, rank = finite_partial_inverter(data, width, outputs)
    if expected is not None:
        assert expected == rank
    assert len(negations(c)) == rank.bit_length()
    values = c.evaluate(pack([x for x,y in data], width), (1 << len(data))-1)
    assert [read(values, outs, j) for j in range(len(data))] == [y for x,y in data]


def partial_domains():
    cases = 0
    for sub in range(1, 256):
        data = [(x, 2*(x.bit_count()%2) + int(x in (0,3,7))) for x in range(8) if sub >> x & 1]
        check_program(data, 3, 2)
        cases += 1
    return cases


if __name__ == '__main__':
    print('literal omission censuses, final span, previous rails:', catalogue_controls(), flush=True)
    print('malicious ordered arrays, transported tokens, failed lexical pairs:', lexical_trap(), flush=True)
    print('two-rise arrays, literal clauses, descending steps, address gain:', flush=True)
    chain = list(stitched_witness_chain(7, 3, 14))
    check_program([(write_fields(rows,3), word) for word,rows in chain],
                  12*len(chain[0][1]), 7, 8)
    for n,i,r in ((15,3,90), (30,3,405), (31,7,434)):
        print(n, i, r, chain_control(n,i,r), flush=True)
    print('nonempty three-variable partial vector domains:', partial_domains(), flush=True)
