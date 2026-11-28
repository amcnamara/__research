"""Check literal six-row multiplicities, nearby color terms and the complete guarded edge order."""

from fractions import Fraction as Q
from itertools import product
from math import prod
from types import SimpleNamespace

from common_physical_table_on_a_universal_clause_graph import canonical_scopes, universal_program
from fields_at_a_given_spacer_order import color_series, first_field, normalize_log
from native_witness_weights_on_the_common_template import (
    forced_counts, forced_family, guarded_table, maximum_weight, perfect_slot,
    registered_error, witness_factors,
)
from sat_bit_beyond_a_fixed_spacer_order import ProtectedCutOrder
from sat_bit_from_ordered_neutral_cycles import GuardedCut, NeutralCutCycles


def program_words():
    guards = guarded_table()
    assert tuple(guards.values()) == (0, 1, 1, 2, 1, 4, 3, 5)
    counted = 0
    for wanted in (0, 1):
        formula = [(1, 2, 3)] if wanted else []
        raw = universal_program(3, formula)
        number = 7   # all-positive candidate on the first sorted scope
        rows = canonical_scopes(raw[6*number:6*number+6])
        names = sorted({abs(l) for row in rows for l in row})
        for abc in product((0, 1), repeat=3):
            total = plain = 0
            for aux in product((0, 1), repeat=4):
                bits = dict(zip(names, abc + aux))
                truth = [tuple(bits[abs(l)] ^ (l < 0) for l in row) for row in rows]
                plain += all(any(v) for v in truth)
                total += prod(guards[v] for v in truth)
                counted += 1
            a, b, c = abc
            assert plain == 4*(int(bool(b or c)) + (a if wanted else 1))
            assert total == perfect_slot(a, b, c, wanted, guards)
    factors = witness_factors()
    controls = 0
    for k in range(1, 7):
        for fs, ls in (((1,), (1,)), ((-1, 1), (1,)), ((-1, 1), (-1, 1))):
            n, rows = forced_family(k, first_signs=fs, last_signs=ls)
            Z = [Q(0), Q(0)]
            Z_one = [Q(0), Q(0)]
            for x in range(1 << n):
                w = maximum_weight(x, rows, factors)
                assert bool(w) == bool(x & 2)
                Z[x & 1] += w
                if x & 4:
                    Z_one[x & 1] += w
                controls += 1
            odds, probs = forced_counts(k, fs, ls)
            assert Z[1]/Z[0] == odds
            assert tuple(a/b for a, b in zip(Z_one, Z)) == probs
            if len(fs) == 1:
                assert odds == Q(5819, 2465)**k and probs == (Q(18, 29), Q(289, 529))
            elif len(ls) == 1:
                assert odds == 1 and probs == (Q(867, 1307),)*2
            else:
                assert odds == 1 and probs == (Q(1,2),)*2
    # All eight baseline slots on an unsigned triple cancel at every raw word.
    for u in product((0, 1), repeat=3):
        value = prod(perfect_slot(*(i^j for i, j in zip(u, b)), False, guards)
                     for b in product((0, 1), repeat=3))
        assert value == prod(perfect_slot(*b, False, guards) for b in product((0, 1), repeat=3))
    return counted, controls


def local_color():
    checks = 0
    for ell in (2, 3, 4, 7):
        for distances in ((ell, ell+1, ell+2, ell, ell+3), (ell+1,)*5):
            n = sum(distances)
            sites = [sum(distances[:j]) for j in range(5)]
            def score(zeros):
                return normalize_log(color_series([int(i not in zeros) for i in range(n)], ell+1))
            baseline = score(set())
            single = [a-b for a, b in zip(score({0}), baseline)]
            pairs = {}
            for d in (ell, ell+1):
                pairs[d] = [a-b-2*c for a, b, c in zip(score({0, d}), baseline, single)]
                assert all(v == 0 for v in pairs[d][:d]) and pairs[d][d] == first_field(d)
            for zeros in product((0, 1), repeat=5):
                actual = score({v for v, flag in zip(sites, zeros) if flag})
                for degree, val in enumerate(actual):
                    expected = baseline[degree] + sum(zeros)*single[degree]
                    expected += sum(pairs[d][degree] for j, d in enumerate(distances)
                                    if d in pairs and zeros[j] and zeros[(j+1)%5])
                    assert expected == val
                    checks += 1
    return checks


def pair_terms():
    checks = 0
    entries = 0
    for c in (2, 4):
        ell = 3
        cut = GuardedCut([(1, -2, 3), (-1, 2, -3)], Q(1,2), 2)
        code = NeutralCutCycles(cut, 3)
        a = 2*ell*(1+(4*c)//(2*ell))
        work = (code.width*c+3)*a
        ring = SimpleNamespace(sites=code.width, repeats=a, work=work,
                               equalities=ell*work+20*ell, total=(ell+1)*work+20*ell+1)
        layout = ProtectedCutOrder(code, ring, ell-1, controls=c)
        # Arbitrary nonsymmetric individual-control weights catch uncancelled unary terms.
        v = tuple(tuple((z+3)*(k+5) + (z^k)**2 for k in range(c)) for z in (0, 1))
        M = tuple(map(sum, v))
        macros = [layout.macro(i) for i in range(layout.blocks)]
        assert all(code.sizes[i] >= 3 for i in range(1, len(code.sizes)))
        for term, (left, right, target) in enumerate(cut.edges):
            group_size = 8*c*c
            start = group_size*code.term_offsets[term]
            end = group_size*code.term_offsets[term+1]
            seen = {}
            for x, y in product((0, 1), repeat=2):
                def local(original, is_left):
                    control = original // a
                    site, index = divmod(control, c)
                    return v[(x if is_left else y) ^ (site & 1)][index]
                total = expected = 0
                for j in range(start, end):
                    left_row, right_row, marked = macros[j]
                    if marked:
                        continue
                    next_left = macros[j+1 if j+1<end else start][0]
                    total += local(right_row, False) * (local(left_row, True)+local(next_left, True))
                    entries += 2
                for cal, sign, mate in product(range(2), repeat=3):
                    mark = (sign == target if not cal else
                            term >= len(cut.edges)-cut.bonus and (mate ^ sign) == 1)
                    if mark:
                        continue
                    u, w = x^mate, y^mate^sign
                    expected += code.replication*(2*M[u]*M[w]+v[w][-1]*(v[1-u][0]-v[u][0]))
                assert total == expected
                if term < len(cut.edges)-cut.bonus:
                    key = (x ^ y) == target
                    assert seen.setdefault(key, total) == total
                checks += 1

        # The complete ordinary tail retains every control; its first/last controls follow
        # physical site order and the spare-repeat count is the same on complementary sites.
        ordinary = [layout.ordinary(i) for i in range(layout.ordinary_at_sites)]
        groups = [[0]*c for _ in range(code.width)]
        for original in ordinary:
            unit, _ = divmod(original, a)
            site, idx = divmod(unit, c)
            groups[site][idx] += 1
        for i in range(0, code.width, 2):
            assert groups[i] == groups[i+1] and min(groups[i]) > 0 and len(set(groups[i])) == 1
            checks += c
    # Independently count every member of one original 504 by 504 block, including the wrap.
    c = 504
    table = [[(i+7)*(i%13+z+1) for i in range(c)] for z in (0, 1)]
    for x, y in product((0,1), repeat=2):
        cyclic = sum(table[y][j]*table[x][(i+int(j+1==c))%c] for i in range(c) for j in range(c))
        assert cyclic == sum(table[x])*sum(table[y])
        entries += c*c
    return checks, entries


def strengths():
    rows = []
    for retained in (1, 2, 4):
        for m in (48, 480, 2**3000, 2**4500):
            coupling, eps = registered_error(m, retained)
            assert eps < Q(1, 1000)
            rows.append((retained, m.bit_length(), coupling, eps.numerator.bit_length()-eps.denominator.bit_length()))
    return rows


if __name__ == "__main__":
    print("literal auxiliary words and original witness weights", program_words(), flush=True)
    print("fixed-word color coefficient checks", local_color(), flush=True)
    print("signed groups, ordinary inventories and adjacent literal products", pair_terms(), flush=True)
    print("retained degree, clause-count bits, registered strength, log2 error floor within one", strengths())
