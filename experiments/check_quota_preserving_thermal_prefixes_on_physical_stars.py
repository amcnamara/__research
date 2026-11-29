"""Verify the physical sign exchanges, telescoping law and weak marginal scale."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import exp, log
from random import Random

from check_dense_thermal_fibers_and_majority_star_phases import circuit_rows
from check_phase_pairs_and_passive_records_on_one_signed_chain import code_for
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from grouped_tree_selection import insert
from reading_a_named_boolean_word_from_four_residue_star_sums import SignedFourChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from sign_balanced_prefixes_for_odd_star_gibbs_marginals import QuotaPath, odd_target, physical_prefix_trial
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from signed_thermal_fibers_of_disjoint_star_dependencies import DisjointThermalPhase
from synthesizing_pauli_clause_updates import parity


def repetition_rows(n, far):
    if n%4 or n<4 or n==30:
        raise ValueError("a multiple of four is needed for this balanced control")
    rows = []
    for i in range(n):
        overall = 1 if i%2==0 else -1
        odd = i >= n//2 or not far
        for j in range(30):
            a,b = n+2*j+1,n+2*j+2
            if j==0 and odd:
                a = -a
            p = i+1 if j<15 else -(i+1)
            rows.append((p,overall*a,-overall*b))
    return rows


def binary_words(rows):
    model = SignedFourChecks(rows)
    code = code_for(model)
    columns = [sum(((a>>j)&1)<<i for i,a in enumerate(code.binary)) for j in range(code.variables)]
    pivots = {}
    span = [0]
    for col in columns:
        if insert(pivots,col):
            span += [y^col for y in span]
    return span


def signed_counts(rows):
    return Counter(lit for _,a,b in rows for lit in (a,b))


def path_identity(rows, w):
    path = QuotaPath(rows)
    p = len(path.pivots)
    span = binary_words(rows)
    weights = [w**j for j in range(p+1)]
    def partition(t):
        return sum(weights[(y^t).bit_count()] for y in span)
    assert odd_target(path.prefix(0),path.pivots) == path.reference
    assert path.prefix(len(path.actions)) == list(path.rows)
    assert sum(len(block) for block in path.actions) == len({x for block in path.actions for x in block})
    discrepancy = 0
    prod_ratio = F(1)
    for i,(a,b) in enumerate(path.actions):
        before = path.prefix(i)
        after = path.prefix(i+1)
        assert signed_counts(before) == signed_counts(after) == signed_counts(path.rows)
        assert [tuple(map(abs,r)) for r in before] == [tuple(map(abs,r)) for r in after]
        target = odd_target(before,path.pivots)
        changed = (1 << a.pivot)^(1 << b.pivot)
        assert odd_target(after,path.pivots) == target^changed
        z = partition(target)
        for y in span:
            d = (y^target).bit_count()
            delta = (y^target^changed).bit_count()-d
            discrepancy += weights[d]*delta/z
        prod_ratio *= partition(target^changed)/z
    expected = -log(float(partition(path.target)/partition(path.reference)))/p
    cost = -log(float(w))
    jmean = float(discrepancy)/p
    assert prod_ratio == partition(path.target)/partition(path.reference)
    assert -1e-12 <= cost*jmean-expected <= 2*cost**2+1e-12
    return p,path.joins,len(path.actions),path.reference.bit_count(),jmean,expected/cost


def cut_series(rng):
    checked = 0
    for n in (3,5,7,9):
        rows = [1<<i for i in range(n-1)]+[(1<<(n-1))-1]
        blocks = DisjointThermalPhase(rows).dependencies
        for _ in range(10):
            target = rng.getrandbits(n)
            for i in range(n):
                num = Counter()
                den = Counter()
                for d in [0,*blocks]:
                    sign = (-1)**parity(d&target)
                    num[(d^(1<<i)).bit_count()] += sign
                    den[d.bit_count()+1] += sign
                delta = [k for k in set(num)|set(den) if num[k] != den[k]]
                assert min(delta) == n-1
                checked += 1
    return checked


def physical_prefixes(rng, q):
    outcomes = []
    for far in (False,True):
        for decorated in (False,True):
            source = repetition_rows(64,far)
            packets = print_native(source,decorated)[2]
            hidden,_ = transformed([row for packet in packets for row in packet],rng)
            rows,kind,mapping = recover_printed_junctions(hidden)
            model = SignedFourChecks(rows)
            # These prints reuse disjoint exterior pairs. Make the modal
            # literal relation on each pair opposite in the received gauges.
            relations = defaultdict(Counter)
            for _,a,b in model.model.rows:
                pair = tuple(sorted((abs(a),abs(b))))
                relations[pair][1^(a<0)^(b<0)] += 1
            fill = {}
            for (a,b),counts in relations.items():
                fill[a] = 0
                fill[b] = counts.most_common(1)[0][0]
            cost,word = model.round_word(dict.fromkeys(model.sites,0),fill=fill)
            _physical_word(hidden,rows,kind,mapping,word,cost)
            assert cost == 0
            expected = path_identity(rows,q*q)
            distance = min((v^odd_target(model.model.rows,model.pivots)).bit_count()
                           for v in binary_words(rows))
            assert distance == (32 if far else 0)
            seen = []
            def marginal(query,pivot):
                recovered,variant,named = recover_printed_junctions(query)
                assert variant == kind
                inner = SignedFourChecks(recovered)
                index = next(i for i,v in enumerate(inner.pivots) if abs(named[v])==pivot)
                h = odd_target(inner.model.rows,inner.pivots)
                words = binary_words(recovered)
                weights = [q**(2*(y^h).bit_count()) for y in words]
                chance = sum(w for y,w in zip(words,weights) if (y^h)&(1<<index))/sum(weights)
                seen.append((pivot,len(query),float(chance)))
                return int(rng.randrange(chance.denominator) < chance.numerator)
            trials = [physical_prefix_trial(hidden,marginal,rng) for _ in range(5)]
            assert all(v in (-2,0,2) for v in trials)
            outcomes.append((len(hidden),distance,cost,expected[2],len(seen),trials))
    return outcomes


def true_constants():
    eps = 30*F(1,2**50)
    lower = F(2,65536)
    upper = F(2,65535)
    log_rate = F(7,10*59522)
    assert lower*(F(49,100)-eps)-log_rate > F(1,320000)
    assert lower*F(993,2000)-log_rate > F(1,300000)
    assert F(993,2000)-log_rate/lower > F(11,100)
    assert eps+2*upper < F(62,10**6)
    assert 2*eps/65535 < F(1,10**18)
    # The large rank-one example uses the exact registered exterior degree.
    p = 3571320
    lam = -2*log(1-2**-16)
    return (1/2-(log(2)-log(1+exp(-lam*p)))/(lam*p),float(lam))


if __name__ == "__main__":
    rng = Random(58173)
    q = F(65535,65536)
    print("Registered rank-one normalized free energy and weak tilt",true_constants(),flush=True)
    print("First signed term in the local transfer series",cut_series(rng),flush=True)
    for lengths in ((3,3,3,3),(3,5,7)):
        print("Joined components, exchanges and local free energy",
              path_identity(circuit_rows(lengths),F(5,7)),flush=True)
    print("Hidden prefix queries, parity distances and native scores",physical_prefixes(rng,q),flush=True)
