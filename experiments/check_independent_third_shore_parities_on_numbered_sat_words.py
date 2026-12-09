"""Check the parity-rank receiver, its two matching comparators and the signed files."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
import sys

from check_compact_sat_words_from_four_row_cores import received_trace
from check_the_occurrences_and_words_of_the_signed_rainbow_reduction import boolean_score, complete_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from compiling_cubic_exact_one_to_signed_rainbow_sat import regularize_five
from fixed_gauge_rainbow_sat_from_bounded_three_dimensional_matching import matching_image
from inverting_the_fifteen_copy_fixed_phase_matching_print import low_loss_word
from rainbow_matchings_in_the_compact_sat_source import RainbowSource, buckets, printed_rows, projection, rainbow_word
from reading_mixed_matching_sat_by_the_total_shore_size import counted_selection
from three_shore_sat_matching_by_independent_color_parities import (
    compact_matching_word, parity_basis, ranked_matching, select_on_chart,
)


def cell(demand, swapped):
    """X, Y, Z names are local. The next cell supplies the outgoing edge's Y."""
    if demand:
        # Main X a,b,c and inner X d,h. Main Y v,w and inner ports p,e,f.
        a, b, c, d, h = range(5)
        v, w, p, e, f = range(5)
        edges = [(a, e, b), (b, f, a)]
        edges.extend((x, y, x) for x in (a, b, c) for y in (v, w))
        edges.extend((x, y, x) for x in (d, h) for y in (p, e, f) if (x, y) != (d, e))
        size, outgoing, incoming = 5, c, p
    else:
        # Two balanced K2,2 blocks joined by two edges.
        a, b, c, d = range(4)
        u, v, w, h = range(4)
        edges = [(x, y, x) for x in (a, b) for y in (u, v)]
        edges.extend((x, y, x) for x in (c, d) for y in (w, h))
        edges.extend(((a, w, b), (b, h, a)))
        size, outgoing, incoming = 4, d, u
    if not swapped:
        edges = [(x, y, x) for x, y, z in edges]
    return size, edges, outgoing, incoming


def switched_ring(k, negative):
    triples = []
    starts = []
    q = 0
    for i in range(2*k):
        need_one = i % 2 == 0
        size, inside, out, into = cell(need_one, need_one or negative)
        starts.append((q+out, q+into))
        triples.extend(tuple(q+v for v in edge) for edge in inside)
        q += size
    for i, (out, _) in enumerate(starts):
        _, into = starts[(i+1) % len(starts)]
        triples.append((out, into, out))
    return q, triples


def element_rows(triples):
    groups = defaultdict(list)
    for e, triple in enumerate(triples):
        for s, name in enumerate(triple):
            groups[s, name].append(e)
    return groups


def local_minima():
    tested = 0
    for need_one, swapped in product((False, True), repeat=2):
        q, edges, send, receive = cell(need_one, swapped)
        groups = element_rows(edges)
        masks = {(s, v): sum(1 << e for e in es) for (s, v), es in groups.items()}
        assert len(masks) == 3*q
        costs = []
        for inc, out in product(range(2), repeat=2):
            boundary = {(0, send): out, (1, receive): inc, (2, send): out}
            cost = min(sum((mask & bits).bit_count()+boundary.get(key, 0) != 1
                           for key, mask in masks.items()) for bits in range(1 << len(edges)))
            expect = (2-inc-out if need_one else inc+out) if swapped else int(inc != out)
            assert cost == expect
            costs.append(cost)
            tested += 1 << len(edges)
        print("local type, swap, boundary optima", need_one, swapped, costs)
    return tested


def cube_and_rings():
    cube = tuple(product((0, 1), repeat=3))
    tested = 0
    for mask in range(256):
        edges = [e for i, e in enumerate(cube) if mask >> i & 1]
        if any(len(es)>3 for es in element_rows(edges).values()):
            continue
        feasible = any(all(x != y for x, y in zip(a, b)) for a, b in combinations(edges, 2))
        result = ranked_matching(2, edges)
        assert (result.status == "perfect") == feasible
        tested += 1
    assert tested == 193
    for k in (1, 2, 3, 7, 32):
        both = [switched_ring(k, flag) for flag in (False, True)]
        assert [e[:2] for e in both[0][1]] == [e[:2] for e in both[1][1]]
        for negative, (q, ts) in enumerate(both):
            edges = set(range(len(ts)))
            groups = element_rows(ts)
            assert Counter(map(len, groups.values())) == {2: 6*k, 3: 21*k}
            for a, b in combinations(range(3), 2):
                match, allowed = projection(ts, edges, a, b)
                assert len(match) == q and allowed == edges
            colors, consistent = parity_basis(ts, edges, 0, 1)
            assert (len(colors), consistent) == (1, not negative)
            if not negative:
                for t in ts:
                    blocked = set.union(*(set(groups[j, t[j]]) for j in range(3)))
                    assert all(not set(es) <= blocked for (j, v), es in groups.items() if v != t[j])
            assert rainbow_word(ts, q) is None
            record = {}
            assert counted_selection(groups, {v:v[0] for v in groups}, record=record) is None
            assert record["slack"] == 5*k
            result = ranked_matching(q, ts)
            assert result.rank == 1 and (result.status == "perfect") == (not negative)
            assert result.trials <= 3
    print("all 193 bounded binary cube tables and both ring promises through 32 pairs")


def real_ranks():
    from sympy import Matrix

    for k, negative in product((1, 2, 3), (False, True)):
        q, triples = switched_ring(k, negative)
        groups = element_rows(triples)
        rows = [[int(e in groups[s, v]) for e in range(len(triples))]
                for s in range(3) for v in range(q)]
        total = Matrix(rows).rank()
        residual = [total-Matrix(rows[a*q:(a+1)*q]+rows[b*q:(b+1)*q]).rank()
                    for a, b in combinations(range(3), 2)]
        assert residual[0] == min(residual) == k*(1+negative)
    print("18 rational quotient ranks over three projections")


def cubic_case(q, seed):
    rng = Random(89000+seed)
    triples = [(i, (i+d)%q, i) for i in range(q) for d in (0, 1, 2)]
    indices = [i for i, (x, y, _) in enumerate(triples) if x<6 and x != y]
    colors = [triples[i][2] for i in indices]
    rng.shuffle(colors)
    for i, z in zip(indices, colors):
        x, y, _ = triples[i]
        triples[i] = x, y, z
    return transformed(printed_rows(q, triples), rng)[0]


def compact_cases(native=False):
    for q in (6, 8, 13, 25, 50):
        rows = cubic_case(q, 2)
        model = RainbowSource(rows)
        assert rainbow_word(model.triples, q) is None
        result, word = compact_matching_word(rows)
        assert result.rank <= 5 and result.trials <= 3**result.rank
        assert literal_score(rows, word) == 0
        prior = model.source.robust_word()
        print("compact q, rank, trials, raw flow and parity costs",
              q, result.rank, result.trials, literal_score(rows, prior.word), 0, flush=True)
        if q == 6 and native:
            for label, bits in (("flow", prior.word), ("parity", word)):
                for decorated in (False, True):
                    score = complete_native(rows, bits, decorated)
                    assert score[2] == (12 if label == "flow" else 0)
                    print("ordinary native", label, score, flush=True)
            scores = received_trace(model.source, Random(125181), core_weight=3, supplied_old=word)
            print("compact signed native rows, shared names and scores", scores, flush=True)


def physical(negative):
    q, ts = switched_ring(1, negative)
    rows, copies = regularize_five(matching_image((tuple(range(q)),)*3, ts).rows())
    assert len(rows) == 1519200
    del copies
    rows, naming = transformed(rows, Random(185250 + negative))
    del naming
    chart, _, incumbent, price = low_loss_word(rows)
    assert price == boolean_score(rows, incumbent)
    assert price == 90
    info = {}
    assert counted_selection(chart.scopes, chart.shores, record=info) is None
    assert info["slack"] == 5
    decision, selected = select_on_chart(chart)
    print("received NO flag, rank, trials, status, incumbent",
          negative, decision.rank, decision.trials, decision.status, price, flush=True)
    for d in (False, True):
        old = complete_native(rows, incumbent, d)
        assert old[2] == price
        print("prior full native", old, flush=True)
    if negative:
        assert selected is None and decision.status == "infeasible" and price >= 30
    else:
        word, new_price = chart.extend(selected)
        assert new_price == boolean_score(rows, word) == 0
        for d in (False, True):
            new = complete_native(rows, word, d)
            assert new[2] == 0
            print("parity full native", new, flush=True)


if __name__ == "__main__":
    chosen = set(sys.argv[1:] or ("finite", "compact", "positive", "negative"))
    if "finite" in chosen:
        print("complete cell words with receiver boundary", local_minima())
        cube_and_rings()
        real_ranks()
    if "compact" in chosen:
        compact_cases(native=True)
    if "positive" in chosen:
        physical(False)
    if "negative" in chosen:
        physical(True)
