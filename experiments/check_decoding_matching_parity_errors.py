"""Exact projections, literal finite differences, and switched native witnesses."""

from collections import Counter
from itertools import combinations
from random import Random

from check_parity_scores_at_five_row_junctions import realize_source_word
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from decoding_matching_parity_errors import (
    lifted_pivots, projected_equations, projected_fiber, switched_packet_cycle,
)
from girth_in_the_truth_heat_bath_barrier import incidence_girth
from near_parity_signs_for_blind_row_bases import (
    cyclic_latin_scopes, latin_near_parity_fixture, row_neighbors, sign_from_matching,
)
from odd_bases_on_signed_source_clauses import odd_equation


def words(fiber):
    origin, directions = fiber
    result = [origin]
    for change in directions:
        result.extend([x ^ change for x in result])
    return set(result)


def switch(rows, mask):
    return tuple(tuple(-v if mask >> (abs(v)-1) & 1 else v for v in row) for row in rows)


def literal_equations(scopes, b, degree, index):
    """Independent truth-table differences on at most six actual binary variables."""
    n = max(map(abs, (v for row in scopes for v in row)))
    for i, neighbors in enumerate(row_neighbors(scopes)):
        for j in sorted(neighbors):
            if j <= i:
                continue
            left, right = (set(map(abs, scopes[k])) for k in (i, j))
            for site in ((0,) if degree == 2 else range(n+1)):
                support = sorted(left | right | ({site} if site else set()))
                left_mask, right_mask = (sum(1 << support.index(v) for v in row)
                                         for row in (left, right))
                flag = 1 << support.index(site) if site else 0
                table = [int((not site or bool(x & flag)) and
                             ((x & left_mask).bit_count() % 2 ^ b[i]) and
                             ((x & right_mask).bit_count() % 2 ^ b[j]))
                         for x in range(1 << len(support))]
                for bit in range(len(support)):
                    for x in range(len(table)):
                        if x >> bit & 1:
                            table[x] ^= table[x ^ (1 << bit)]
                equation = 0
                for x, coefficient in enumerate(table):
                    if coefficient:
                        assert x.bit_count() <= degree
                        monomial = sum(1 << (v-1) for t, v in enumerate(support) if x >> t & 1)
                        equation |= 1 << index[monomial]
                yield equation


def complete_projection(pivots, n, raw):
    result = (raw << 1) | 1
    for pivot, row in sorted(pivots.items()):
        if (result & row).bit_count() % 2:
            assert pivot > n
            result ^= 1 << pivot
    return result


def high_girth_controls():
    # The row intersection graph of the last control is the cubic
    # duad/syntheme incidence graph on the six elements.
    duads = tuple(combinations(range(6), 2))
    matchings = [triple for triple in combinations(duads, 3)
                 if len(set().union(*triple)) == 6]
    lines = [[] for _ in range(len(duads)+len(matchings))]
    label = 0
    for j, matching in enumerate(matchings, len(duads)):
        for duad in matching:
            label += 1
            lines[duads.index(duad)].append(label)
            lines[j].append(label)
    cycle = tuple((i+1, (i+1)%7+1, i+8) for i in range(7))
    star = ((1,2,3), (1,4,5), (1,6,7), (2,8,9), (6,10,11))
    rng = Random(70431)
    report = Counter()
    for scopes in (star, cycle, (*cycle, (1,15,16), (1,17,18)), tuple(map(tuple, lines))):
        n = max(v for row in scopes for v in row)
        assert incidence_girth(n, scopes) > 13
        near = row_neighbors(scopes)
        pairs = sum(map(len, near))//2
        extra = sum(max(0, int(j in near[i]) + int(k in near[i]) + int(k in near[j])-1)
                    for i, j, k in combinations(range(len(scopes)), 3))
        for b in ([1]*len(scopes), [rng.randrange(2) for _ in scopes]):
            for degree in (2, 3):
                index, pivots = lifted_pivots(scopes, b, degree)
                assert min(pivots) > n
                assert len(pivots) == (pairs if degree == 2 else (n-1)*pairs-extra)
                equations = tuple(literal_equations(scopes, b, degree, index))
                for raw in (0, (1 << n)-1, *(rng.getrandbits(n) for _ in range(6))):
                    lifted = complete_projection(pivots, n, raw)
                    assert (lifted >> 1) % (1 << n) == raw
                    assert all((lifted & eq).bit_count() % 2 == 0 for eq in equations)
                    report["independent row evaluations"] += len(equations)
                report["rank identities"] += 1
    sc = cycle
    rows = switch(sign_from_matching(sc, {0}, rng), 0x2153)
    masks = literal_masks(rows)
    equations = [odd_equation(row) for row in rows]
    near = row_neighbors(sc)
    for x in range(1 << 14):
        misses = {j for j, (a, b) in enumerate(equations) if (a & x).bit_count()%2 != b}
        report["actual matching words"] += int(all(not misses.intersection(near[j]) for j in misses))
        report["actual passing words"] += int(32*loss(masks, x) < 3*len(sc))
        report["uniform cube"] += 1
    assert 0 < report["actual matching words"] < report["uniform cube"]
    return dict(report)


def matching_masks(scopes):
    def descend(row, used, selected):
        if row == 5:
            yield selected
            return
        yield from descend(row+1, used, selected)
        for j in range(5*row, 5*row+5):
            _, b, c = scopes[j]
            if b not in used and c not in used:
                yield from descend(row+1, used | {b,c}, selected | (1 << j))
    return descend(0, set(), 0)


def latin_controls():
    scopes = cyclic_latin_scopes(5)
    gauge = {0, 31 | (31 << 5), 31 | (31 << 10), (31 << 5) | (31 << 10)}
    counts = Counter()
    for matched in matching_masks(scopes):
        rhs = [matched >> j & 1 for j in range(25)]
        fiber = projected_fiber(scopes, rhs)
        assert len(fiber[1]) == 2 and words(fiber) == gauge
        counts[matched.bit_count()] += 1
    assert tuple(counts[j] for j in range(6)) == (1,25,150,250,75,15)
    return dict(sorted(counts.items()))


def printed_controls():
    rng = Random(256470)
    checks = []
    fixture, _ = latin_near_parity_fixture()
    for scopes, signed in [(cyclic_latin_scopes(19), fixture),
                           *((switched_packet_cycle(q), None) for q in (5,7))]:
        n = max(v for row in scopes for v in row)
        if signed is None:
            # Only the zero-shift packets carry errors, on their diagonal.
            marked = {j for j in range(len(scopes)) if j//25 % 3 == 0 and j%25//5 == j%5}
            assert len(marked) == n//3
            signed = sign_from_matching(scopes, marked, rng)
        switched_by = rng.getrandbits(n)
        rows = switch(signed, switched_by)
        # Remove source orders, literal orders and color names from the elimination input.
        vperm = rng.sample(range(1,n+1), n)
        permuted = [tuple((1 if v>0 else -1)*vperm[abs(v)-1] for v in rng.sample(row,3))
                    for row in rows]
        rng.shuffle(permuted)
        rhs = [odd_equation(row)[1] for row in permuted]
        unsigned = [tuple(map(abs, row)) for row in permuted]
        equations, rank = projected_equations(unsigned, rhs, 2)
        assert len(equations) == n-2
        candidates = words(projected_fiber(unsigned, rhs))
        plant = sum(1 << (vperm[i]-1) for i in range(n) if switched_by >> i & 1)
        assert plant in candidates and len(candidates) == 4
        costs = sorted(loss(literal_masks(permuted), word) for word in candidates)
        assert costs[0] == 0 and 32*costs[-1] < 3*len(permuted)
        if signed is fixture:
            assert rank == 1531 and costs == [0,0,0,1]
        else:
            assert sum(costs) == n//3
        native = sum(realize_source_word(permuted, word, flag)
                     for word in candidates for flag in (False,True))
        checks.append((n, len(permuted), rank, costs, native))
    return checks


if __name__ == "__main__":
    print("girth and literal cubic projections", high_girth_controls(), flush=True)
    print("matching sizes on the five-by-five packet", latin_controls(), flush=True)
    print("switched, relabelled words and both native printings", printed_controls(), flush=True)
