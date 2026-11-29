"""Replay signed pin bounds, all restriction stages and the literal connected examples."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from graded_packings_for_projective_witness_scores import (
    graded_trace, joined_path_blocks, packed_rows, support_example, unary_choices,
)
from product_witness_field_queries import padding_score, projective_point, witness_score
from typical_projective_scores_of_three_cnf import score_with_error, ternary_padding_score
from weak_literal_advice import Field


def accepts(rows, bits):
    return all(any(bits[abs(v)-1] == (v > 0) for v in row) for row in rows)


def avoiding_pins(rows, sites, points):
    total = 0
    for marks in product((-1, 0, 1), repeat=sites):
        if all(any(marks[abs(v)-1] != (v < 0) for v in row) for row in rows):
            total += (points-2)**marks.count(-1)
    return F(total, points**sites)


def aligned_price_controls():
    rng = Random(3484724)
    comparisons = stages = 0
    for width, sites in ((2, 5), (3, 6)):
        scopes = list(combinations(range(1, sites+1), width))
        for points in (3, 4, 5, 9):
            for _ in range(15):
                chosen = rng.sample(scopes, rng.randrange(1, len(scopes)+1))
                rows = [tuple(v if rng.getrandbits(1) else -v for v in e) for e in chosen]
                rows.append(tuple(-v for v in rows[0]))
                packed = packed_rows(rows, width, points)
                for size in range(1, width+1):
                    for subset in combinations(range(1, sites+1), size):
                        degree = sum(set(subset) <= set(map(abs, e)) for e in packed.rows)
                        assert degree == packed.degrees[subset] <= points**(width-size)
                        comparisons += 1
                for row in rows:
                    scope = set(map(abs, row))
                    assert any(set(s) <= scope for size in range(1, width+1) for s in packed.saturated(size))
                current = packed.rows
                before = avoiding_pins(current, sites, points)
                for site in range(1, sites+1):
                    current = tuple(tuple(abs(v) if abs(v) == site else v for v in e) for e in current)
                    after = avoiding_pins(current, sites, points)
                    assert before <= after
                    before = after
                    stages += 1
                exponent = F(len(packed.rows), (2**width-1)*points**width)
                # The odd Taylor truncation is below exp(-x), even on these least restrictive signs.
                assert after <= 1-exponent+exponent**2/2-exponent**3/6
    return comparisons, stages


def literal_scores():
    score_count = function_count = 0
    for width, sites in ((2, 3), (3, 3)):
        if width == 2:
            tests = [((i, j), (-i, k), (-j, -k))
                     for i, j, k in ((1, 2, 3), (2, 3, 1), (3, 1, 2))]
            tests += [(), ((1,), (-1,)), ((1, 1), (2, -2), (-3,))]
        else:
            alphabet = list(product((0, 1), repeat=sites))
            corners = [tuple(-i if bit else i for i, bit in enumerate(a, 1)) for a in alphabet]
            tests = [tuple(r for i, r in enumerate(corners) if mask >> i & 1)
                     for mask in range(256)]
        for rows in tests:
            assignments = [w for w in product((0, 1), repeat=sites) if accepts(rows, w)]
            for q in (2, 3, 4):
                points = [(1, z) for z in range(q)]+[(0, 1)]
                field = Field(3 if q == 2 else 7) if q != 3 else None
                packed = [sum(b << i for i, b in enumerate(w)) for w in assignments]
                active = 0
                for weights in product(points, repeat=sites):
                    if field:
                        val = witness_score(field, packed, weights)
                    else:
                        val = 0
                        for w in assignments:
                            term = 1
                            for i, b in enumerate(w):
                                term = term*weights[i][b] % 3
                            val += term
                        val %= 3
                    active += int(val != 0)
                    score_count += 1
                bound = 12*(q+1)**2 if width == 2 else 224*(q+1)**3
                assert F(active, (q+1)**sites) <= 1-F(sites, bound)
                function_count += 1
    return score_count, function_count


def trace_controls():
    rng = Random(779985)
    checks = 0
    snapshots = set()
    for width, sites, count in ((2, 12, 60), (3, 16, 440), (4, 17, 1500)):
        rows = [tuple(v if rng.randrange(2) else -v for v in rng.sample(range(1, sites+1), width))
                for _ in range(count)]
        rows += [(1, 1), (-2, 2)]
        for _ in range(30):
            word = rng.getrandbits(sites)
            trace = graded_trace(sites, rows, 3, word)
            assert set(trace.fixed) <= trace.selected_sites
            for j, fixed in trace.fixed_before.items():
                bound = sum(len(p.rows) for h, p in trace.packings.items() if h > j)
                assert len(fixed)*3**j <= width*2**width*bound
            singles = unary_choices(trace, sites)
            for _ in range(8):
                bits = [trace.fixed.get(i, rng.randrange(2)) for i in range(1, sites+1)]
                inner = [row for row in trace.residual if all(abs(v) in trace.selected_sites for v in row)]
                factored = accepts(inner, bits) and all(bits[i-1] in allowed for i, allowed in singles.items())
                assert accepts(rows, bits) == accepts(trace.residual, bits) == factored
                checks += 1
    # Large top packing, saturated point with a large second packing, and a parked saturated pair.
    fixtures = [
        (72, [(i, i+1, i+2) for i in range(1, 73, 3)], (0,)),
        (513, [(1, 2*i, 2*i+1) for i in range(1, 257)], (0, 1)),
        (258, [(1, 2, i) for i in range(3, 259)], (0, 1, 2, 3)),
    ]
    for sites, rows, words in fixtures:
        for word in words:
            trace = graded_trace(sites, rows, 3, word)
            unary_choices(trace, sites)
            s3, s2 = (len(trace.packings[j].rows) for j in (3, 2))
            if 32*s3 >= sites:
                snapshots.add('ternary')
            elif 32*s2 >= 7*sites:
                snapshots.add('binary')
            else:
                snapshots.add('unary')
            if sites == 258:
                assert trace.packings[3].saturated(2) == ((1, 2),)
                assert trace.fixed_before[2] == set() and trace.fixed_before[1] == {1, 2}
                checks += len(unary_choices(trace, sites))
    assert snapshots == {'ternary', 'binary', 'unary'}
    for size in (1, 2, 3):
        fixed_names = tuple(range(1, size+1))
        width, points = 4, 3
        capacity = points**(width-size)
        tails = (width-size)*(capacity+2)
        rows = [fixed_names+tuple(range(size+1+j*(width-size), size+1+(j+1)*(width-size)))
                for j in range(capacity+2)]
        for word in (0, 1, (1 << (size+tails))-1):
            trace = graded_trace(size+tails, rows, points, word)
            assert fixed_names in trace.packings[4].saturated(size)
            assert set(fixed_names).isdisjoint(trace.fixed_before[5-size])
            assert set(fixed_names) <= trace.fixed_before[4-size]
            unary_choices(trace, size+tails)
            checks += len(rows)
    return checks


def block_controls():
    rng = Random(3951)
    totals = [0, 0, 0]
    for width, lengths in ((2, (2, 3)), (3, (3, 3)), (2, (4,)), (3, (5,))):
        rows, blocks = joined_path_blocks(width, lengths)
        sites = max(abs(v) for row in rows for v in row)
        satisfying = []
        for word in range(1 << sites):
            bits = [(word >> i) & 1 for i in range(sites)]
            product_law = True
            for path, pads in blocks:
                product_law &= not any(bits[i-1] for i in pads)
                for pos in range(len(path)-width+1):
                    values = [bits[i-1] for i in path[pos:pos+width]]
                    product_law &= not all(values) and (width == 2 or any(values))
            assert accepts(rows, bits) == product_law
            if product_law:
                satisfying.append(word)
            totals[0] += len(rows)
        for modulus in (3, 7):
            field = Field(modulus)
            for _ in range(60):
                weights = [projective_point(rng.randrange(field.q+1), field) for _ in range(sites)]
                val = 1
                for path, pads in blocks:
                    factors = [weights[i-1] for i in path+pads]+[(1, 0)]*(3-len(pads))
                    local = (ternary_padding_score if width == 3 else padding_score)(field, factors)
                    val = field.table[val][local]
                assert witness_score(field, satisfying, weights) == val
                totals[1] += 1
    for width, points in ((2, 257), (3, 257)):
        limit = points**width//1040
        rows, blocks = support_example(width, limit+3, points)
        sites = set(range(1, limit+4))
        assert set(v for path, pads in blocks for v in path+pads) == sites
        assert len(blocks) == 2 and all(len(p)+len(b) <= limit for p, b in blocks)
        neighbors = {i: set() for i in sites}
        counts = {i: 0 for i in sites}
        for row in rows:
            scope = set(map(abs, row))
            assert len(scope) == len(row) == width
            for i in scope:
                neighbors[i].update(scope)
                counts[i] += 1
        assert max(counts.values()) <= 8
        seen = {1}
        pending = [1]
        while pending:
            current = pending.pop()
            for nxt in neighbors[current]-seen:
                seen.add(nxt)
                pending.append(nxt)
        assert seen == sites
        totals[2] += len(rows)
    return tuple(totals)


def actual_scorer_thresholds():
    checked = []
    for modulus, width in ((3, 2), (7, 3)):
        field = Field(modulus)
        points = field.q+1
        boundary = (12 if width == 2 else 224)*points**width
        rows = (tuple(range(1, width+1)),)
        for bits in (1, 2):
            for sites in (bits*boundary-1, bits*boundary):
                # This fully pinned activity has literal score one, even when zero is the permitted rare error.
                value = score_with_error(field, rows, [(0, 1)]*sites, bits)
                assert value == int(sites < bits*boundary)
                checked.append(sites)
    return checked


if __name__ == '__main__':
    capacities, signs = aligned_price_controls()
    scores, laws = literal_scores()
    traces = trace_controls()
    rows, products, growing = block_controls()
    thresholds = actual_scorer_thresholds()
    print(f"{capacities} subset capacities and {signs} successive literal sign alignments. "
          f"{scores} GF(2), GF(3), GF(4) scores on {laws} formula/field pairs.")
    print(f"{traces} restriction and independent-site checks, all three stopping cases. "
          f"{rows} literal connected block comparisons, {products} exact field products, "
          f"{growing} growing proper path rows.")
    print(f"Original two-thirds/precision scorer on rare pinned activities around size thresholds {thresholds}.")
