"""Check three physical mean bands, common neighboring lists and the DP middle event."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from random import Random

from check_coded_inputs_for_the_physical_gap import proper_loss
from check_sat_loss_at_five_row_junctions import print_native
from intersecting_physical_queries_on_sat_restrictions import printed_restriction
from three_gibbs_levels_on_adjacent_sat_restrictions import (
    ACCURACY, ANSWERS, CHILD_SHARE, EDIT_RADIUS, GAP, MAX_DECORATED_ROWS_PER_OLD, SECOND_CUT,
    combine_gap_sources, energy_interval, gate_hub_inventory, incident_edge, matching_tapes,
    scaled_band, switch_formula, verified_from_means, write_query,
)


CORNERS = tuple(tuple(v * s for v, s in enumerate(c, 1)) for c in product((-1, 1), repeat=3))
PERFECT = tuple(row for row in CORNERS if sum(v < 0 for v in row) % 2 == 0) * 2


def exact_controls():
    mu = 1 + F(1, 256)
    assert CHILD_SHARE * GAP > 3 * mu / 32
    assert 21 + F(5, 2) + 21 * (F(2, 128) + F(1, 16384)) < 24
    assert MAX_DECORATED_ROWS_PER_OLD == 1671200
    assert F(39920, 1 << 123) + F(8192 * 3992000, 1 << 256) < F(1, 1 << 100)
    assert (F(1, 1 << 92) / 76 + F(8192, 1 << 192)) * MAX_DECORATED_ROWS_PER_OLD < F(1, 1 << 65)
    sparse = tuple(tuple(s * i for i in (1,2,3)) for s in (-1,1))
    needs_doubling = combine_gap_sources(sparse, sparse)
    assert (needs_doubling.copies, needs_doubling.hubs, needs_doubling.old_rows) == (2,12219,514)
    assert needs_doubling.hubs <= 24 * needs_doubling.old_rows
    controls = []
    for edit in (0, EDIT_RADIUS):
        bands = [scaled_band(k, edit_fraction=edit) for k in range(3)]
        slack = min(F(3, 32) - bands[0][1], bands[1][0] - 3 * mu / 32,
                    SECOND_CUT - bands[1][1], bands[2][0] - SECOND_CUT)
        assert slack > F(1,4096)
        controls.append(([(float(x), float(y)) for x,y in bands], float(slack)))
    # The equal-weight inventory-only proof also separates the three numerical levels.
    mu = 2 + F(1,4096)
    charge = ACCURACY * 3992000 * mu
    for i in (0, 1, 2):
        v = F(i, 8)
        lo = 2 * i * GAP - charge
        hi = 2 * v + 2 * (mu + 4 * v / 3) / 497 + mu / (1 << 100) + charge
        if i:
            assert lo > (F(33,256), F(97,256))[i-1]
        if i < 2:
            assert hi < (F(33,256), F(97,256))[i]
    return controls


@cache
def weighted_min(weighted):
    variables = max(abs(v) for row, _ in weighted for v in row)
    return min(sum(count for row, count in weighted if proper_loss((row,), x))
               for x in range(1 << variables))


@cache
def small_satisfiable(rows):
    n = max(abs(v) for c in rows for v in c)
    return any(proper_loss(rows, word) == 0 for word in range(1 << n))


def finite_gap_compiler(rows):
    # Finite control for the uniform high-gap theorem, applied to the actual padded SAT clauses.
    return PERFECT if small_satisfiable(tuple(rows)) else CORNERS


@cache
def template(patt, decorated):
    _, _, (rows,) = print_native([tuple(v * s for v, s in enumerate(patt, 1))], decorated)
    return tuple(rows)


def check_literal_block(native, block):
    clause = native.ordinary_clause(block)
    patt = tuple(1 if x > 0 else -1 for x in clause)
    private_size = 13 if native.decorated else 10
    def name(x):
        if x <= 3:
            return abs(clause[x-1])
        if x == 4:
            return native.anchor
        return native.anchor + block * private_size + x - 4
    for j, row in enumerate(template(patt, native.decorated)):
        expected = tuple(name(abs(v)) * (1 if v > 0 else -1) for v in row)
        assert expected == native.row(block * native.block_size + j)
    return native.block_size


def physical_bands():
    rng = Random(131143)
    output = []
    literal_rows = extrema = 0
    for code, (p,c) in enumerate(ANSWERS):
        layout = combine_gap_sources(PERFECT if p else CORNERS, PERFECT if c else CORNERS)
        value = weighted_min(layout.weighted)
        assert value == (0, 97, 128)[code]
        assert value == 0 or value > 3 * F(layout.old_rows, 32)
        assert gate_hub_inventory(dict(layout.weighted)) == (layout.gates, layout.hubs)
        assert layout.gates <= F(7,2)*layout.old_rows and layout.hubs <= 24*layout.old_rows
        for decorated in (False, True):
            native = layout.printing(decorated)
            blocks = native.rows // native.block_size
            seams = (0, 124 * len(native.invert) * 16, blocks)
            named = {j for x in seams for j in (x-1,x,x+1) if 0 <= j < blocks}
            named.update(rng.sample(range(blocks), 128))
            literal_rows += sum(check_literal_block(native, j) for j in named)
            lo, hi = energy_interval(layout, value, decorated)
            thresholds = layout.thresholds(decorated)
            for estimate in (lo-ACCURACY, lo+ACCURACY, hi-ACCURACY, hi+ACCURACY):
                assert layout.symbol(estimate, decorated) == code
                extrema += 1
            # The true minimum and any admissible mean estimate give the same window membership.
            minimum = 4*layout.gates+2*value
            assert (native.rows*thresholds[0] <= minimum < native.rows*thresholds[1]) == (code==1)
            output.append((native.rows, value, float(lo), float(hi), code))
    for i in (0,1):
        assert len({record[0] for record in output[i::2]}) == 1
    weak = CORNERS + (CORNERS[0], CORNERS[0])
    assert F(1,10) > F(3,32)
    wrong = combine_gap_sources(PERFECT, weak)
    assert 0 < weighted_min(wrong.weighted) < F(3*wrong.old_rows,32)
    return literal_rows, extrema, output


def edited_prints():
    result = []
    for decorated in (False, True):
        layout = combine_gap_sources(PERFECT * 8, CORNERS * 8)
        native = layout.printing(decorated)
        d = native.rows >> 32
        assert d >= 2
        replacements = {}
        for j in range(d):
            address = (j + 1) * native.rows // (d + 1)
            row = native.row(address)
            fresh = native.sites + 3 * j + 1
            replacements[address] = (row, (fresh, -fresh-1, fresh+2))
        comparisons = 0
        for before, after in replacements.values():
            names = tuple(dict.fromkeys(abs(v) for v in before + after))
            for assignment in range(1 << len(names)):
                def fails(row):
                    return all(((assignment >> names.index(abs(v))) & 1) == (v < 0) for v in row)
                assert abs(int(fails(before)) - int(fails(after))) <= 1
                comparisons += 1
        value = weighted_min(layout.weighted)
        base = F(4 * layout.gates + 2 * value, native.rows)
        low = base - F(d, native.rows) - ACCURACY
        thermal = 2 * (layout.old_rows + F(4*value,3)) / (369*native.rows)
        high = (base + thermal + F(1,1 << 92)/(4*native.block_size) + F(8192,1 << 192)
                + F(7*d,native.rows) + ACCURACY)
        assert layout.symbol(low, decorated) == layout.symbol(high, decorated) == 1
        result.append((native.rows, d, comparisons, float(low), float(high)))
    return result


def edge_writer():
    tests = pairs = words = 0
    rng = Random(58141)
    for base in (PERFECT, CORNERS, CORNERS[:-1], ((1,2,3),(-1,-2,3))):
        n = 3
        truth = {p: small_satisfiable(printed_restriction(base,n,p))
                 for d in range(n+1) for p in product((0,1),repeat=d)}
        for node, expected in truth.items():
            for tape in range(4):
                parent, child, role = incident_edge(node, n, tape)
                layout, dec = write_query(base,n,node,tape,finite_gap_compiler)
                answer = (int(truth[parent]),int(truth[child]))
                symbol = ANSWERS.index(answer)
                assert dec[symbol] == expected
                for dec_printer in (False,True):
                    interval = energy_interval(layout, weighted_min(layout.weighted),dec_printer)
                    estimate = rng.choice(interval)+rng.choice((-ACCURACY,ACCURACY))
                    assert layout.symbol(estimate,dec_printer) == symbol
                tests += 1
            if len(node) == n:
                continue
            for c in (node+(0,),node+(1,)):
                a,b = matching_tapes(node,c)
                l, left = write_query(base,n,node,a,finite_gap_compiler)
                r, right = write_query(base,n,c,b,finite_gap_compiler)
                assert l == r and tuple(zip(left,right)) == ANSWERS
                pairs += 1
        for decorated in (False, True):
            count = 0
            def estimate(layout, dec):
                nonlocal count
                count += 1
                if count % 3 == 0:
                    return F(1)
                interval = energy_interval(layout, weighted_min(layout.weighted),dec)
                return rng.choice(interval) + rng.choice((-ACCURACY,ACCURACY))
            word = verified_from_means(base,n,finite_gap_compiler,estimate,decorated,3)
            assert (word is not None) == bool(truth[()])
            if word is not None:
                assert all(any(word[abs(v)-1] == (v>0) for v in row) for row in base)
                words += 1
    return tests, pairs, words


def switch_controls():
    # A given assignment to A and B extends at switch s iff A and (not s or B).
    assignments = cases = 0
    for a,b in product((PERFECT,CORNERS),repeat=2):
        rows,n = switch_formula(a,b)
        seen = [set(), set()]
        for pattern in range(1 << n):
            if proper_loss(rows,pattern) == 0:
                seen[pattern & 1].add((pattern >> 1) & 63)
        expected = (int(small_satisfiable(a)), int(small_satisfiable(a) and small_satisfiable(b)))
        assert (int(bool(seen[0] | seen[1])),int(bool(seen[1]))) == expected
        for tail in range(64):
            aok,bok = proper_loss(a,tail&7)==0, proper_loss(b,tail>>3)==0
            for s in (0,1):
                assert (tail in seen[s]) == (aok and (not s or bok))
                assignments += 1
        assert (ANSWERS.index(expected)==1) == (small_satisfiable(a) and not small_satisfiable(b))
        cases += 1
    return assignments,cases


if __name__ == "__main__":
    print("Clean and edited scaled bands and certified minimum slack:",exact_controls())
    print("Literal rows, perturbed endpoints and full native intervals:",physical_bands())
    print("Large printed middle queries, allowed concrete edits and affected assignments:",edited_prints())
    print("Actual private decoding tapes, complete edge equalities and passing words:",edge_writer())
    print("Existential switch restrictions and SAT-UNSAT cases:",switch_controls())
