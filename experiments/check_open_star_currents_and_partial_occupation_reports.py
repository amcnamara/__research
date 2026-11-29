"""Finite open-current barriers, adaptive reports and physical signed spin controls."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_short_pair_products_on_signed_star_syndromes import graph_rows
from check_unconditioned_three_occurrence_native_sources import transformed
from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from grouped_tree_selection import rank
from positive_star_currents_and_adaptive_sign_reports import (
    adaptive_transcript_distance, closed_current_law, even_current_sample, positive_sectors,
    rank_one_read, sign_norm,
)
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import odd_target
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from synthesizing_pauli_clause_updates import parity


def report_tables(rng):
    count = 0
    for n in range(3,9):
        rows = [rng.randrange(1,8) for _ in range(n)]
        v = F(2,7)
        law = closed_current_law(rows,v)
        h = rng.getrandbits(n)
        ratio = sign_norm(law,h)
        q = (1-v)/(1+v)
        code = {sum(parity(row&x) << i for i,row in enumerate(rows)) for x in range(8)}
        normal = sum(q**(y^h).bit_count() for y in code)
        for mask in range(1 << n):
            lhs = sum(pr*(-1)**parity(d&h)*v**((d^mask).bit_count()-d.bit_count())
                      for d,pr in law.items())
            rhs = ratio*sum(q**(y^h).bit_count()*(-1)**parity((y^h)&mask) for y in code)/normal
            assert lhs == rhs
            count += 1
        for depth in range(5):
            cap = min(depth,n)
            def choose(sign,history):
                unseen = [i for i in range(n) if all(j!=i for j,_ in history)]
                return unseen[(sign+len(history)+sum(bit for _,bit in history))%len(unseen)]
            distance = adaptive_transcript_distance(law,h,choose,cap)
            assert distance <= ratio/q**cap/2
    return count


def sector_checks(rng):
    checks = 0
    for n in range(3,9):
        rows = [rng.randrange(1,16) for _ in range(n)]
        width = max(row.bit_count() for row in rows)
        r = rank(rows)
        for v in (F(1,7),F(2,3)):
            sectors = positive_sectors(rows,v)
            assert max(sectors.values()) == sectors[0]
            assert sectors[0] >= (1+v)**n/(1<<r)
            for z in (F(0),F(1,8),F(1,2),F(1)):
                normal = sum(mass*z**s.bit_count() for s,mass in sectors.items())
                assert normal >= sectors[0]*(1+v*z**width)**r
                checks += 1
    return checks


def finite_barrier():
    # A seven-cycle with one independent syndrome coordinate per edge.
    n = 7
    rows = [(1 << i)|(1 << ((i+1)%n)) for i in range(n)]
    v,z = F(1,4),F(1,3)
    weights = {d:v**d.bit_count()*z**row_sum(rows,d).bit_count() for d in range(1<<n)}
    live = {0:F(1)}
    seen = F(0)
    shell = {d for d in weights if d.bit_count()==3}
    charge = sum(weights[d] for d in shell)
    for step in range(1,15):
        # Deterministic coordinate schedule can give a nonreversible composition.
        # Each Metropolis update individually preserves the same positive measure.
        bit = 1 << ((step-1)%n)
        updated = Counter()
        for d,mass in live.items():
            other = d^bit
            move = min(1,weights[other]/weights[d])
            updated[d] += mass*(1-move)
            if other in shell:
                seen += mass*move
            else:
                updated[other] += mass*move
        live = updated
        assert seen <= step*charge and seen+sum(live.values()) == 1
    assert seen > 0
    return str(seen),str(charge)


def rank_one_distance():
    n = 8
    v = F(1,5)
    law = closed_current_law([1]*n,v)
    h = 3
    exact = []
    for t in range(n//4+1):
        def choose(_,history):
            return len(history)
        dist = adaptive_transcript_distance(law,h,choose,t)
        real,_ = rank_one_read(n,h,7,v)
        # Observing t coordinates wholly inside the target support.
        q = (1-v)/(1+v)
        assert dist == (q**(2-t)+q**(n-2+t))/(2*(1+q**n))
        assert dist <= real/q**t/2
        exact.append(str(dist))
    assert exact[-1] == '1/2'
    rng = Random(901883)
    counts = Counter(even_current_sample(n,v,rng) for _ in range(2000))
    assert all(not parity(d) for d in counts)
    assert abs(F(counts[0],2000)-law[0]) < F(1,16)
    return exact


def registered_constants():
    q = F(65535,65536)
    v = (1-q*q)/(1+q*q)
    p = v/(1+v)
    log_rate = F(7,10*59522)
    assert p-log_rate > F(1,300000) and v < F(1,2**15)
    assert F(1,300000)-F(11*7,10*2**24) > F(1,400000)
    assert p*(4*F(138,100)-3)-log_rate > F(1,40000)
    assert 4*p < F(1,16000)
    assert F(69,100)*(1-F(1,59522))-F(11,16000) > F(68,100)
    assert 1-F(60,275) == F(43,55)
    assert F(11,100)-F(3,100)-F(2,40) == F(3,100)
    return str(v),str(p)


def shifted_repetition(n, high):
    rows = []
    for i in range(n):
        # The last named pivot has target zero in both prints.
        one = i < ((3 if high else 1)*n//4)
        gauge = 1 if i%2==0 else -1
        for j in range(30):
            a,b = n+2*j+1,n+2*j+2
            if not one and j==0:
                a = -a
            rows.append((i+1 if j<15 else -(i+1),gauge*a,-gauge*b))
    return rows


def physical(rng):
    outcomes = []
    q = F(65535,65536)
    registered = (1-q*q)/(1+q*q)
    for high in (False,True):
        for decorated in (False,True):
            n = 64
            packets = print_native(shifted_repetition(n,high),decorated)[2]
            hidden,old = transformed([row for packet in packets for row in packet],rng)
            rows,kind,mapping = recover_printed_junctions(hidden)
            model = SignedFourChecks(rows)
            pivot = next(i for i,p in enumerate(model.pivots) if abs(mapping[p])==abs(old[n]))
            target = odd_target(model.model.rows,model.pivots)
            assert min(target.bit_count(),n-target.bit_count()) == n//4
            ratio,spin = rank_one_read(n,target,pivot,registered)
            assert (spin<0)==high and ratio > 0
            _,strong = rank_one_read(n,target,pivot,F(1,7))
            assert abs(strong)>F(999,1000)
            pairs = defaultdict(Counter)
            for _,a,b in model.model.rows:
                pairs[tuple(sorted((abs(a),abs(b))))][1^(a<0)^(b<0)] += 1
            fill = {}
            for (a,b),proposals in pairs.items():
                fill[a]=0
                fill[b]=proposals.most_common(1)[0][0]
            cost,word = model.round_word(dict.fromkeys(model.sites,0),fill=fill)
            _physical_word(hidden,rows,kind,mapping,word,cost)
            assert cost==0
            outcomes.append((len(hidden),float(spin),float(strong),cost))
    # Each subset of K61 has literal boundary t(61-t).
    rows = graph_rows(61)
    model = SignedFourChecks(rows)
    mixed = 0
    for t in (1,2,3,5,15,30,31,59,60,61):
        pivots = rng.sample(model.pivots,t)
        counts = Counter(abs(lit) for p in pivots for lit in model.slots[p])
        assert sum(c%2 for c in counts.values()) == t*(61-t)
        mixed += 1
    return outcomes,mixed


if __name__ == "__main__":
    rng = Random(314763)
    print("Registered positive activity and unconstrained density",registered_constants(),flush=True)
    print("Signed spin insertions and positive fugacity bounds",report_tables(rng),sector_checks(rng),flush=True)
    print("Exact shell hit and absolute equilibrium shell weight",finite_barrier(),flush=True)
    print("Closed-current parity distances up to sharp observation threshold",rank_one_distance(),flush=True)
    print("Native scores, registered and stronger spins, complete cuts",physical(rng),flush=True)
