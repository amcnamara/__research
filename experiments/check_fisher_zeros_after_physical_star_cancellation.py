"""Exact signed polynomials, root factor cancellation and hidden microscopic controls."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import asinh, comb, cos, pi, sin, tan
from random import Random

from canceling_unobserved_star_components_in_activity_polynomials import ActivityComponents, reduced
from check_dense_thermal_fibers_and_majority_star_phases import circuit_rows
from check_open_star_currents_and_partial_occupation_reports import shifted_repetition
from check_phase_pairs_and_passive_records_on_one_signed_chain import code_for
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from normal_satellite_algorithms import poly_gcd, trim
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import binary_system, parity


def small_polynomials(rng):
    cases = 0
    for n in range(1,10):
        rows = [rng.randrange(16) for _ in range(n)]
        model = ActivityComponents(rows)
        for _ in range(5):
            target = rng.getrandbits(n)
            marked = rng.randrange(n)
            den,num = [0]*(n+1),[0]*(n+1)
            for mask in range(1 << n):
                if row_sum(rows,mask)==0:
                    sign = (-1)**parity(mask&target)
                    den[mask.bit_count()] += sign
                    num[(mask^(1<<marked)).bit_count()] += sign
            exact = reduced(num,den)
            for method in ("primal","dual"):
                top,bottom,_ = model.polynomials(target,marked,method=method)
                assert reduced(top,bottom) == exact
                cases += 1
    return cases


def finite_atom():
    # One positive atom of mass one half. Enumerate arbitrary supported
    # integer weights for the other half and check the two-copy variance.
    checks = 0
    for lower in (1,2,7,23):
        for counts in ((2,0,1),(0,4,5),(8,2,1)):
            values = [0,lower,lower+1,lower+6]
            masses = [sum(counts),*counts]
            denom = sum(masses)
            mean = F(sum(m*x for m,x in zip(masses,values)),denom)
            var = sum(F(m,denom)*(x-mean)**2 for m,x in zip(masses,values))
            energy = sum(F(a*b,denom**2)*(x-y)**2 for a,x in zip(masses,values)
                         for b,y in zip(masses,values))
            assert 2*var == energy and 4*var >= lower**2
            checks += 1
    return checks


def even_poly(k):
    return trim([comb(k,j) if not j%2 else 0 for j in range(k+1)])


def odd_poly(k):
    return trim([comb(k,j) if j%2 else 0 for j in range(k+1)])


def connected(rows):
    """The triangle has precisely one exterior name shared with the repeated block."""
    n = len(rows)//30
    sites = sorted({abs(v) for _,a,b in rows for v in (a,b)})
    start = max(sites)+1
    tri = circuit_rows((3,))
    triangle_sites = sorted({abs(v) for _,a,b in tri for v in (a,b)})
    names = {v:start+i for i,v in enumerate((1,2,3,*triangle_sites))}
    names[triangle_sites[0]] = sites[0]
    def lit(v):
        return names[abs(v)] if v>0 else -names[abs(v)]
    return rows+[tuple(lit(v) for v in row) for row in tri],(n,start)


def opposite_modal_word(model):
    names = {v:i for i,v in enumerate(model.sites)}
    by_pair = defaultdict(Counter)
    for _,a,b in model.model.rows:
        key = tuple(sorted((abs(a),abs(b))))
        by_pair[key][1^(a<0)^(b<0)] += 1
    eq = [((1<<names[a])^(1<<names[b]),cnt.most_common(1)[0][0])
          for (a,b),cnt in by_pair.items()]
    bits,_ = binary_system(eq,len(names))
    assert bits is not None
    return model.round_word(dict.fromkeys(names,0),fill={v:(bits>>j)&1 for v,j in names.items()})


def physical(rng):
    results = []
    v = F(131071,8589803521)
    for n in (64,104):
        src,address = connected(shifted_repetition(n,False))
        k = n//2
        for decorated in (False,True):
            packets = print_native(src,decorated)[2]
            hidden,old = transformed([r for packet in packets for r in packet],rng)
            rows,kind,mapping = recover_printed_junctions(hidden)
            model = SignedFourChecks(rows)
            B = code_for(model).binary
            h = odd_target(model.model.rows,model.pivots)
            geom = ActivityComponents(B)
            named = {abs(mapping[p]):i for i,p in enumerate(model.pivots)}
            i,j = [named[abs(old[a])] for a in address]
            direct = []
            for which,polys in ((i,(odd_poly(k),even_poly(k))),(j,([0,1],[1,1,1]))):
                num,den,dims = geom.polynomials(h,which,cap=2)
                reduced_pair = reduced(num,den)
                assert reduced_pair == polys
                val,_ = geom.spin(h,which,v,cap=2)
                direct.append((dims,float(val),len(reduced_pair[1])-1))
            cost,word = opposite_modal_word(model)
            _physical_word(hidden,rows,kind,mapping,word,cost)
            assert cost == 0
            results.append((len(hidden),cost,direct))
    return results


def explicit_roots():
    output = []
    v = 131071/8589803521
    for m in (64,128,1024,65536,3571320):
        # The closest non-real root of the even binomial factor is i*tan(pi/(2k)).
        k = m//2
        tau = tan(pi/(2*k))
        angle = pi/(2*k)
        assert abs(cos(k*angle)) < 1e-14 and abs(sin(k*angle)) > 0.99
        assert abs(k*tau-pi/2) < .002
        length = asinh(v/tau)
        output.append((m,tau,length))
    for k in range(3,34):
        assert poly_gcd(even_poly(k),even_poly(k-2)) == [1]
        assert poly_gcd(even_poly(k),odd_poly(k)) == [1]
    # Exact rank-one high-temperature sign marking identity.
    for n in (8,16,32):
        b = F(3,4)
        for d in (n//4,n//2,n):
            ratio = (b**d+b**(n-d))/(1+b**n)
            if ratio<1:
                root = -(1+ratio)/(1-ratio)
                assert abs(root+1) == 2*ratio/(1-ratio)
    return output


if __name__ == "__main__":
    rng = Random(643873)
    print("Exact reduced expansions and two-copy variance",small_polynomials(rng),finite_atom(),flush=True)
    print("First uncancelled poles and real-path clearance lengths",explicit_roots(),flush=True)
    print("Two responses and native scores on each connected physical print",physical(rng),flush=True)
