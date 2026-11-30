"""Raw folded-mask, gauge, signed multiplicity and native-word controls for the entropy reader."""

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from math import log2
from random import Random
from unittest.mock import patch

from check_charged_cycles_on_folded_numbered_sat_banks import printed_rows
import check_punctured_endpoint_counts_on_signed_sat_prints as punctured_control
import reading_old_sat_signs_from_folded_transition_entropies as entropy_reader
import reading_union_labels_on_punctured_folded_sat_scopes as union_reader
from check_weighted_majority_on_one_joined_signed_sat_print import diagnostic_frames, literal_loss, switched_source
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from identifying_left_queries_from_opposite_folded_banks import atom, bank_scopes, consistent
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from reading_old_sat_signs_from_folded_transition_entropies import (
    binary_entropy, counts_at_calibration, infer_negative_count, log2_lower,
    signed_transition_entropy, top_level_entropy,
)
from recovering_original_clauses_from_repeated_query_evaluations import OriginalClauses
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


def folded_law(hole, side, levels, axis=0, tag=0):
    """Enumerate both unfolded tables on a seven-corner cube, including equal folded names."""
    labels = [x for x in range(8) if x != hole]
    forced = sum(1 << i for i, x in enumerate(labels) if (x >> axis) & 1 == side)
    optional = [i for i in range(7) if not forced >> i & 1]
    counts = Counter()
    for tail in product((0, 1), repeat=len(optional)):
        weight = sum(mass * e**sum(tail) * (1-e)**(len(tail)-sum(tail)) for mass, e in levels)
        if not weight:
            continue
        delta = forced | sum(bit << k for k, bit in zip(optional, tail))
        for raw in range(128):
            def name(table):
                flip = table >> 6
                normalized = table ^ (127 if flip else 0)
                # Extend the canonical table by zero off this domain AND the top site.
                return 1+tag*256+sum(((normalized >> i) & 1) << x for i, x in enumerate(labels)), flip
            a, f = name(raw)
            b, g = name(raw ^ delta)
            counts[min(a,b), max(a,b), f^g] += weight/128
    assert sum(counts.values()) == 1
    return counts


def weighted(laws):
    weights = Counter()
    for mass, law in laws:
        for token, p in law.items():
            weights[token] += mass*p
    return weights


def numerical_controls():
    paired = ((F(1,2), F(1,8)), (F(1,2), F(1,32)))
    checked = 0
    for hole, axis, side in product(range(8), range(3), range(2)):
        law = folded_law(hole, side, paired, axis)
        h = sum((x>>axis)&1 != side for x in range(8) if x != hole)
        independent = 0.0
        for word in product((0,1), repeat=h):
            w = sum(p*e**sum(word)*(1-e)**(h-sum(word)) for p,e in paired)
            independent -= float(w)*log2(float(w))
        for signed in (False,True):
            assert abs(float(signed_transition_entropy(law,keep_relative_sign=signed))-independent) < 3e-14
        checked += 1
    delta = F(1, 2**25)
    top = ((delta, delta), (1-delta, F()))
    for h, hole in ((3, 7), (4, 0)):
        assert abs(signed_transition_entropy(folded_law(hole, 0, top)) - top_level_entropy(h)) < F(1, 1<<73)
    # With a common scope in only ONE copy, a shared first name can conceal the hole.
    shared = weighted([(F(2,5), folded_law(7,0,top)), (F(3,5), folded_law(0,0,top))])
    mixed = signed_transition_entropy(shared)
    conditioned = (2*top_level_entropy(3)+3*top_level_entropy(4))/5
    assert F(48,100) < mixed-conditioned < F(49,100)
    # One genuine fine-precision control with separated observable scope names at small scale.
    for n in range(6):
        marginals = []
        for side in range(2):
            law = weighted([(F(w,5), folded_law(hole, side, top, tag=tag))
                            for w, hole, tag in ((n,7,0), (5-n,0,1)) if w])
            marginals.append(signed_transition_entropy(law))
        assert infer_negative_count(*marginals, top_level_entropy(3), top_level_entropy(4)) == n
        assert (marginals[0] > marginals[1]) == (n <= 2)
    # The upper envelope is uniform for all larger u by the geometric estimates in the paper.
    ratios = []
    for u in range(4,9):
        s, q = 7**(u-1), 5**u
        r = delta**2/175**u
        hidden = F(2*q*3*u,1 << s)
        variation = r*(7*s+52+11*u)
        ratios.append((hidden+variation)/(25*s*delta**2))
    assert all(x < F(1,10**9) for x in ratios)
    assert all(b < a/100 for a,b in zip(ratios, ratios[1:]))
    stronger = (7*343+12+55)/F(6*25*343)
    assert stronger < F(48,1000)
    for x in (F(1, 17), F(65537,65536), F(7,5), F(271,19), F(3,2)**51):
        assert abs(float(log2_lower(x)) - log2(float(x))) < 2e-14
    return checked, float(mixed-conditioned), float(ratios[0])


def full_dimension_shells():
    # Folded domains of size 2401. Sum the entropy of the ACTUAL Hamming shells,
    # keeping two positive F3S levels. Later levels have entropy below the proved tail.
    reports = []
    with localcontext() as ctx:
        ctx.prec = 70
        ctx.Emin = -9999999
        delta = Decimal(2)**-25
        other = delta**72 / Decimal(2)**35
        for h in (1029,1372):
            a = delta*(1-delta)**h
            b = delta*(1-other)**h
            total = Decimal(0)
            entropy = Decimal(0)
            size = 1
            for k in range(h+1):
                probability = a+b + (1-2*delta if k==0 else 0)
                full = size*probability
                total += full
                entropy -= full*probability.ln()/Decimal(2).ln()
                size = size*(h-k)//(k+1)
                a *= delta/(1-delta)
                b *= other/(1-other)
            assert abs(total-1) < Decimal('1e-62')
            computed = top_level_entropy(h)
            error = abs(entropy - Decimal(computed.numerator)/Decimal(computed.denominator))
            assert error < Decimal(2)**-73
            reports.append(float(entropy))
    return reports


def thinning_and_shortcuts():
    old_count = punctured_control.occurrence_counts
    traces = []
    def trace(original,laws,relations,union,*,max_removed):
        banks,_ = bank_scopes(laws)
        used = Counter()
        for bank, name in original.bank_literals.items():
            key = tuple(map(frozenset, banks[bank]))
            for law in laws[key]:
                assert signed_transition_entropy(law) == 0
            used[abs(name)] += 1
        result = old_count(original,laws,relations,union,max_removed=max_removed)
        traces.append((len(used),len(result),sum(result.values())))
        return result
    for swapped in (False,True):
        with patch.object(punctured_control,"occurrence_counts",side_effect=trace):
            punctured_control.measured_unmarked_source(6,swapped)
    assert len(traces) == 2 and all(t[1:] == (36,60) for t in traces)
    calls = []
    for swapped in (False, True):
        frames,_ = diagnostic_frames(swapped)
        raw = switched_source(frames,1)
        for decorated in (False,True):
            printed = printed_rows(raw,decorated)
            with patch.object(union_reader,"named_two_sat",wraps=union_reader.named_two_sat) as binary, \
                    patch.object(entropy_reader,"entropy_occurrence_counts",wraps=entropy_reader.entropy_occurrence_counts) as measurement:
                result,score = entropy_reader.entropy_weighted_numbered_word(printed,4)
            assert literal_loss(printed,result) == score == 0
            assert (binary.call_count,measurement.call_count) == (1,0)
            calls.append((len(printed),binary.call_count,measurement.call_count))
    return traces,calls


def structured_counts():
    # Two partitions into triples, all-positive on the first, all-negative on the second.
    # Each component has one old domain, with independently switched comparison signs.
    scopes = ((1,2,3), (4,5,6), (1,2,4), (3,5,6))
    clauses = tuple(tuple((-1 if i>=2 else 1)*v for v in scope) for i,scope in enumerate(scopes))
    delta = F(1, 2**25)
    top = ((delta,delta), (1-delta,F()))
    generator = Random(88061)
    switches = {i: generator.getrandbits(1) for i in range(1, 1100)}
    signs = {v: generator.getrandbits(1) for v in range(1,7)}
    def reframe(law):
        return {(a,b,f^switches[a]^switches[b]):p for (a,b,f),p in law.items()}
    chart = []
    for v in range(1,7):
        rows = []
        for i, scope in enumerate(scopes):
            if v in scope:
                rows.append((i, [reframe(folded_law(7 if i>=2 else 0, side^signs[v], top,
                                                    axis=scope.index(v), tag=i)) for side in range(2)]))
        chart.append((v,rows))
    support = None
    reports = []
    for n in (2,3):
        laws, owners = {}, {}
        for v, rows in chart:
            arms = [weighted([(F(n if i>=2 else 5-n,5), pair[side]) for i,pair in rows])
                    for side in range(2)]
            key = tuple(map(frozenset, arms))
            laws[key] = tuple(arms)
            owners[key] = -v if signs[v] else v
        banks, local = bank_scopes(laws)
        names = {}
        for j, (a,b) in enumerate(banks):
            key = frozenset(a), frozenset(b)
            names[j] = owners[key] if key in owners else -owners[key[::-1]]
        axes = [tuple(enumerate(scopes[(min(sites)-1)//256])) for sites,_,_ in local]
        old = OriginalClauses(clauses, names, axes)
        got = counts_at_calibration(old,laws,(banks,local),top_level_entropy(3),top_level_entropy(4))
        assert got == Counter({row:(n if i>=2 else 5-n) for i,row in enumerate(clauses)})
        if support is not None:
            assert set(laws) == support
        support = set(laws)
        reports.append(tuple(got[row] for row in clauses))
    return reports


def shifts(hole, side):
    labels = [x for x in range(8) if x != hole]
    forced = sum(1 << j for j,x in enumerate(labels) if x % 2 == side)
    optional = [j for j,x in enumerate(labels) if x % 2 != side]
    # A selected legal support slice. Its shorter face uses one translation,
    # its longer face uses two. Every displayed difference has positive original noise weight.
    choices = [forced] if len(optional)==3 else [forced, forced ^ (1 << optional[0])]
    return [(d ^ (127 if d>>6 else 0), d>>6) for d in choices]


def flat_frames(negative):
    """Translate genuine signed binary differences through all 64 canonical table names."""
    frames = []
    permuted = list(range(1,129))
    rng = Random(30471)
    rng.shuffle(permuted)
    signed_ids = [i if rng.getrandbits(1) else -i for i in permuted]
    for tag, hole, multiplicity in ((0,0,5-negative), (1,7,negative)):
        for first, second in product(shifts(hole,0), shifts(hole,1)):
            d0, d1 = first[0], second[0]
            subgroup = {0, d0, d1, d0^d1}
            blocks = {min(x^d for d in subgroup) for x in range(64)}
            halves = []
            for half, (shift, sign) in enumerate((first,second)):
                ordered = sorted(blocks)
                ids = ordered[:len(ordered)//2] if half==0 else ordered[len(ordered)//2:]
                points = sorted(rep^d for rep in ids for d in subgroup)
                halves.append([(x,x^shift,sign) for x in points if x < (x^shift)][:15])
            assert len({x for arm in halves for a,b,_ in arm for x in (a,b)}) == 60
            for k in range(64):
                word = []
                for arm in halves:
                    for a,b,sign in arm:
                        word.extend((signed_ids[64*tag+(a^k)], (-1 if sign else 1)*signed_ids[64*tag+(b^k)]))
                frames.extend([(None,tuple(word))]*multiplicity)
    return frames


def public_arm_read(printed):
    """Finite single-selector calibration, read solely from the numbered native clauses."""
    record, decorated = record_from_native(printed)
    laws = [Counter(),Counter()]
    edges = [[],[]]
    for p,a,b in record.rows:
        token = atom(a,b)
        laws[p<0][token] += 1
        edges[p<0].append(token)
    entropies = tuple(signed_transition_entropy(law) for law in laws)
    n = infer_negative_count(*entropies, F(0), F(1))
    active = int(entropies[0] > entropies[1])
    sites = {abs(x) for row in record.rows for x in row[1:]}
    witness = consistent(edges[active], sites)
    assert witness is not None
    ids = {abs(x):abs(x) for row in printed for x in row}
    stars = {s.pivot:record.rows[30*j:30*j+30] for j,s in enumerate(record.stars)}
    results = [complete_literal_word(printed,record.rows,decorated,ids,stars,{x:b^flip for x,b in witness.items()})
               for flip in (0,1)]
    for word,score in results:
        assert set(word) == set(ids) and literal_loss(printed,word) == score == 0
    endpoints = [Counter() for _ in range(2)]
    for i,law in enumerate(laws):
        assert signed_transition_entropy(law,keep_relative_sign=False) == entropies[i]
        for (a,b,_),w in law.items():
            endpoints[i].update({a:w,b:w})
    assert endpoints[0] == endpoints[1]
    return n, entropies, tuple(map(frozenset,laws)), tuple(c for _,c in results)


def native_controls():
    reports = []
    previous = {}
    for n in (2,3):
        frames = flat_frames(n)
        rows = ordinary_rows(frames)
        assert len(frames) == 640
        for decorated in (False,True):
            printed = printed_rows(rows,decorated)
            measured, entropies, support, scores = public_arm_read(printed)
            assert measured == n and entropies == (F(5-n,5), F(n,5))
            if decorated in previous:
                assert previous[decorated] == support
            previous[decorated] = support
            reports.append((n, len(printed), tuple(map(float,entropies)), scores))
    return reports


if __name__ == "__main__":
    print("Folded directions, one-copy hidden bits, four-copy relative error", numerical_controls(), flush=True)
    print("Full four-copy shell entropies", full_dimension_shells(), flush=True)
    print("Two signed scope-count vectors in six switched site frames", structured_counts(), flush=True)
    print("Numbered counts, clause totals, arm entropies and actual losses", native_controls(), flush=True)
    print("Postselected records and earlier binary returns", thinning_and_shortcuts(), flush=True)
