"""Check the reference-free collision channels, including the named microscopic spectrum."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod

from check_native_collision_penalties import integer_table, true_count
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from flat_literal_corners_on_matching_gates import flat_guarded_cnf
from native_collision_penalties import guarded_collision_source
from parity_scores_at_five_row_junctions import COLD, thermal_table
from reference_free_native_collision_penalties import (
    ReferenceFreeCollisionPenalties, guarded_reference_free_collision_source,
)


def histogram(rows, word):
    counts = Counter(true_count(row,word) for row in rows)
    return tuple(counts[j] for j in range(4))


def polynomial_product(a, b):
    result = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            result[i+j] += x*y
    return result


def exact_polynomial_value(poly, t):
    # The native penalty is reciprocal dyadic.
    shift = t.denominator.bit_length()-1
    degree = len(poly)-1
    return F(sum(n << (shift*(degree-j)) for j,n in enumerate(poly)),1 << (shift*degree))


def clause_spectra(decorated):
    """Enumerate all actual internal words at both values of the shared anchor."""
    anchor,last,blocks = print_native([(1,2,3)],decorated)
    masks = literal_masks(blocks[0])
    table = {}
    checks = 0
    for source,root in product(range(8),range(2)):
        fixed = source | (root << (anchor-1))
        spectra = Counter(loss(masks,fixed | (bits << anchor)) for bits in range(1 << (last-anchor)))
        poly = tuple(spectra[j] for j in range(max(spectra)+1))
        k = source.bit_count()
        assert table.setdefault(k,poly) == poly
        assert min(spectra) == int(k == 0)
        assert exact_polynomial_value(poly,COLD) == 2*thermal_table(decorated,COLD)[k]
        checks += sum(spectra.values())
    return table,checks


def local_mass(table, L, M, flags):
    # Return the exact integer native sum over the one mediator, excluding
    # the original two clauses. Every configuration has 12L+4M new clauses.
    h0,h1,h2,h3 = table
    even,odd = h0*h2**3, h1**3*h3
    count = sum(flags)
    leg = odd**(L+M)+even**(L+M) if count == 1 else even**L*odd**M+odd**L*even**M
    return odd**(L*(2-count))*even**(L*count)*leg


def orbit_sums():
    tested = Counter()
    profiles_by_flags = {}
    for leftmask,rightmask in product(range(8),repeat=2):
        def signed(names,mask):
            return tuple(-v if mask >> j & 1 else v for j,v in enumerate(names))
        base = (signed((3,1,2),leftmask),signed((5,2,4),rightmask))
        for L,M in ((1,1),(1,2),(2,2),(2,4)):
            source = ReferenceFreeCollisionPenalties(base,L,M)
            assert list(source.pairs) == [(0,1)] and source.variables == 6
            rows = tuple(source.rows())
            assert len(rows) == len(base)+12*L+4*M and rows[:2] == base
            (scope,parity,mediator), = source.channels()
            assert set(scope) == {1,3,4,5} and mediator == 6
            # The two base parity flags and both mediator alternatives are
            # covered for every signing, including the complemented input.
            for raw in range(32):
                flags = tuple(int(true_count(row,raw)%2 == 0) for row in base)
                contrast = sum((raw >> (v-1))&1 for v in scope)%2
                assert (contrast != parity) == (flags[0] == flags[1])
                measures = [histogram(rows[2:],raw | (y << 5)) for y in range(2)]
                expected = L*(1+2*int(all(flags)))
                assert min(m[0] for m in measures) == expected
                assert sum(m[0] == expected for m in measures) == 1 + int(M == L and flags[0] == flags[1])
                optimum = source.extend_minimum(raw)
                assert (optimum & 31) == raw and measures[optimum >> 5][0] == expected
                profiles = tuple(sorted(measures))
                known = profiles_by_flags.setdefault((L,M,flags),profiles)
                assert known == profiles
                tested['signed_words'] += 2
            tested['row_streams'] += 1
    for decorated in (False,True):
        hs = thermal_table(decorated,COLD)
        entries,_ = integer_table(hs)
        even,odd = hs[0]*hs[2]**3,hs[1]**3*hs[3]
        r = even/odd
        for (L,M,flags), profiles in profiles_by_flags.items():
            actual = sum(prod(h**v for h,v in zip(entries,p)) for p in profiles)
            assert actual == local_mass(entries,L,M,flags)
            left,right = r**L,r**M
            tau = left*(1+left*right)/(left+right)
            zero = local_mass(entries,L,M,(0,0))
            ratio = (F(1),tau,left**2)[sum(flags)]
            assert actual == zero*ratio
            tested['actual_native_weights'] += 1
    return dict(tested)


def full_spectrum():
    checks = Counter()
    for decorated in (False,True):
        table,tapes = clause_spectra(decorated)
        checks['single_clause_tapes'] += tapes
        for M in (1,2):
            source = ReferenceFreeCollisionPenalties(((-3,1,2),(-2,5,-4)),1,M)
            rows = tuple(source.rows())
            expanded = []
            predicted_raw = Counter()
            for raw in range(32):
                flags = tuple(int(true_count(row,raw)%2==0) for row in source.base)
                base_loss = sum(true_count(row,raw)==0 for row in source.base)
                contrast_losses = (1,M) if flags[0]==flags[1] else (0,1+M)
                for extra in contrast_losses:
                    predicted_raw[flags,base_loss+sum(flags)+extra] += 1
                for mediator in range(2):
                    # Build the polynomial counting every actual microscopic word
                    # on this source assignment, first at fixed anchor, then sum both.
                    assignment = raw | (mediator<<5)
                    counts = histogram(rows,assignment)
                    expanded.append((flags,counts))
            assert predicted_raw == Counter((flags,counts[0]) for flags,counts in expanded)
            checks['raw_spectrum_bins'] += len(predicted_raw)
            # Equal count profiles have identical spectra at both anchors.
            spectra = {}
            for _,counts in expanded:
                if counts in spectra:
                    continue
                poly = [2]
                for k,reps in enumerate(counts):
                    for _ in range(reps):
                        poly = polynomial_product(poly,table[k])
                spectra[counts] = poly
            groups = {flags:Counter() for flags in product((0,1),repeat=2)}
            for flags,counts in expanded:
                groups[flags].update(dict(enumerate(spectra[counts])))
            hs = thermal_table(decorated,COLD)
            ints,scale = integer_table(hs)
            absolute = F(1 << (len(rows)+1),scale**len(rows))
            native_bits = source.variables+1+len(rows)*(13 if decorated else 10)
            assert sum(sum(hist.values()) for hist in groups.values()) == 1 << native_bits
            for flags,full in groups.items():
                measure = [full[i] for i in range(max(full)+1)]
                independent = sum(prod(ints[true_count(row,raw)] for row in source.base)
                                  for raw in range(32) if tuple(int(true_count(row,raw)%2==0)
                                                                for row in source.base)==flags)
                independent *= local_mass(ints,1,M,flags)
                assert exact_polynomial_value(measure,COLD) == absolute*independent
                positive = [d for d,count in full.items() if count]
                source_min = min(counts[0] for state,counts in expanded if state == flags)
                assert min(positive) == source_min
                checks['nonzero_energy_levels'] += len(positive)
                checks['named_spectra'] += 1
            checks['largest_full_register'] = max(checks['largest_full_register'],native_bits)
    return dict(checks)


def guarded(clauses, expected_tagged):
    old,_,_,_ = guarded_collision_source(clauses,2)
    old_budget = len(old.base)+24*old.repetition*len(old.pairs)+4*old.reference_repeats,old.variables
    del old
    source,marked,optimum,minimum = guarded_reference_free_collision_source(clauses,2)
    lift,old_mark,evaluate = flat_guarded_cnf(clauses,2,1)
    G = len(lift.gates)
    assert G == 10 and (source.repetition,source.strong_repetition) == (110,111)
    assert source.base == tuple(lift.signed_rows()) and marked == old_mark
    packed = optimum.to_bytes((source.variables+7)//8,'little')
    def get(v):
        return (packed[(v-1)//8] >> ((v-1)%8)) & 1
    truths = [sum(get(abs(v))^(v<0) for v in row) for row in source.base]
    flags = [int(k%2==0) for k in truths]
    degree = Counter(abs(v) for row in source.base for v in row)
    row_degree = [sum(degree[abs(v)]-1 for v in row) for row in source.base]
    assert sum(row_degree) == 2*len(source.pairs)
    hist = Counter()
    local_loss = 0
    for i, ((u,v), ((a,b,c,d),want,mid)) in enumerate(zip(source.pairs,source.channels(),strict=True)):
        first = get(a)^get(b)^get(mid)
        second = get(c)^get(d)^get(mid)^want
        count = flags[u]+flags[v]
        direct = source.repetition*count
        contrast = source.repetition*first+source.strong_repetition*second
        assert second == 0 and mid == source.base_variables+i+1
        assert direct+contrast == source.repetition*(1+2*int(count==2))
        local_loss += direct+contrast
        hist[count] += 1
    assert truths.count(0)+local_loss == minimum == source.repetition*len(source.pairs)+4*G
    assert hist == Counter({0:len(source.pairs)-816*G,1:816*G})
    feasible = tagged = 0
    for x in range(16):
        values = evaluate(x)
        if not lift.values_ok(values):
            continue
        matching = lift.matching(values)
        actual = lift.raw_witness(values)
        assert matching == tuple(i for i,row in enumerate(source.base) if true_count(row,actual)%2 == 0)
        assert len(matching) == 16*G and all(row_degree[i]==51 for i in matching)
        assert len({abs(v) for i in matching for v in source.base[i]}) == 3*len(matching)
        assert sum(row_degree[i] for i in matching) == 816*G
        assert (marked in matching) == bool(x >> 3)
        feasible += 1
        tagged += marked in matching
    assert (feasible,tagged) == (expected_tagged+1,expected_tagged)
    assert len(source.pairs)+source.base_variables == source.variables
    row_budget = len(source.base)+(12*source.repetition+4*source.strong_repetition)*len(source.pairs)
    return len(source.pairs),minimum,old_budget,(row_budget,source.variables),(feasible,tagged)


if __name__ == '__main__':
    print('Local signed channels, both flags and their microscopic weights',orbit_sums(),flush=True)
    print('Exact spectra on both printers grouped by the two named errors',full_spectrum(),flush=True)
    yes = guarded(((1,),(-2,)),2)
    no = guarded(((1,),(-1,)),0)
    assert yes[:-1] == no[:-1]
    print('Guarded pairs scored, minimum, old/new (rows,names), YES/NO feasible and tagged',yes[:-1],yes[-1],no[-1])
