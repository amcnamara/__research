"""Literal scores, gate programs and large integer boundaries for the two-stage readout."""

from itertools import combinations
from math import comb, isqrt
from random import Random

from check_named_clique_witnesses_on_ordinary_edge_permissions import read
from check_shared_negations_on_matching_products import negations, pack
from check_three_strata_at_the_last_unique_sat_lists import unique_word
from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from hamming_weight_census_on_distinct_signed_sat_rows import saturated_rows
from named_clique_witnesses_on_ordinary_edge_permissions import sorted_thresholds
from optimal_positive_address_cuts_on_dense_sat_lists import address_classes, site_radius
from sat_witness_inversions_on_permissions_and_binary_addresses import write_fields
from two_weight_intervals_for_dense_sat_word_circuits import (
    compile_intervals, price_intervals, site_slot_scores,
)


def local_scores():
    checked = covers = 0
    for p in range(2, 8):
        circuit = Circuit(p+1)
        bits = list(range(p))
        fields = [(bits, p, sorted_thresholds(circuit, bits))]
        sites = {i: site_slot_scores(circuit, fields, i) for i in range(1,2**p)}
        inputs = list(range(2**(p+1)))
        values = circuit.evaluate(pack(inputs,p+1), (1 << len(inputs))-1)
        assert not negations(circuit)
        for i,(minus,plus) in sites.items():
            for x in inputs:
                a, b = x % 2**p, x >> p
                left = sum(values[k] >> x & 1 for k in minus)
                right = sum(values[k] >> x & 1 for k in plus)
                assert left == a.bit_count() - (a == i)
                assert right == a.bit_count() + (a == i and b)
                checked += 1
                for j in range(p+1):
                    if not x >> j & 1:
                        y = x | 1 << j
                        assert all((values[k] >> x & 1) <= (values[k] >> y & 1) for k in (*minus,*plus))
                        covers += 1
    return checked,covers


def arrays(n, r, count, rng):
    for j in range(count):
        word = j if count == 2**n else rng.randrange(2**n)
        catalogue = saturated_rows(n, word)
        if j % 4 == 0:
            omitted = rng.sample(catalogue, r)
        elif j % 4 == 1:
            i = 1 + j % n
            incident = [clause for clause in catalogue if i in map(abs,clause)]
            omitted = rng.sample(incident,r)
        elif j % 4 == 2:
            i = 1 + j % n
            polarity = i if word >> (i-1) & 1 else -i
            affected = [clause for clause in catalogue if polarity in clause]
            omitted = rng.sample(affected,r)
        else:
            omitted = sorted(catalogue, key=lambda clause: sum(abs(v).bit_count() for v in clause),
                             reverse=bool(j % 8 == 7))[:r]
        gone = set(omitted)
        rows = [tuple(rng.sample(clause,3)) for clause in catalogue if clause not in gone]
        rng.shuffle(rows)
        yield word,rows


def batch_check(n,r,stride,count,flatten=False):
    plan = compile_intervals(n,r,stride)
    rng = Random(73419+n+r)
    first,second = plan.intervals.not_bound()
    assert not negations(plan.row) and len(negations(plan.final)) <= first+second
    flat, outputs = plan.flatten() if flatten else (None,None)
    if flat:
        assert len(negations(flat)) == len(negations(plan.final))
    observed, raw, direct = [],[],[]
    address_bins, sign_bins = set(),set()
    mass = light_misses = light_losses = 0
    b, width = plan.intervals.b,plan.intervals.width
    for word,rows in arrays(n,r,count,rng):
        assert unique_word(n,rows) == word
        total = sum(abs(v).bit_count() for clause in rows for v in clause)
        signed = sum(v < 0 for clause in rows for v in clause)
        start = plan.intervals.address_lo + (total-plan.intervals.address_lo)//width*width
        address_bins.add((start-plan.intervals.address_lo)//width)
        sign_bin = (signed-plan.intervals.sign_base)//(b*stride)
        sign_bins.add(sign_bin)
        copies = [0]*(n+1)
        negatives = [0]*(n+1)
        for clause in rows:
            for v in clause:
                copies[abs(v)] += 1
                negatives[abs(v)] += int(v < 0)
        heavy = sum(1 << (i-1) for i in range(1,n+1)
                    if total + 7*b-copies[i] >= start+b-width+1)
        assert heavy.bit_count() <= plan.intervals.heavy_limit
        light_word = sum(1 << (i-1) for i in range(1,n+1)
                         if total+negatives[i] < start+width+3*b)
        assert (light_word ^ word) & ~heavy == 0
        if light_word != word:
            light_misses += 1
            light_losses += sum(not any((light_word >> (abs(v)-1) & 1) == (v>0) for v in row)
                                for row in rows)
        # Independently compute the true active stratum from omitted unsigned upper tails.
        extra = 0
        for i in range(1,n+1):
            if not heavy >> (i-1) & 1:
                continue
            extra += 1
            if r < site_radius(n,i)[1]:
                continue
            upper = set(address_classes(n,i)[1])
            for level in range(1,min(2,len(upper))+1):
                incident_mass = sum(sum(a in upper for a in scope)>=level for scope in combinations(range(1,n+1),3)
                                    if i in scope)
                allowed = 7*sum(sum(a in upper for a in scope)>=level for scope in combinations(range(1,n+1),3))
                seen = sum(sum(abs(v) in upper for v in clause)>=level for clause in rows)
                if allowed-seen >= incident_mass:
                    break
                extra += 1
        rail_weight = n-word.bit_count()+extra
        lo, hi = plan.intervals.weight_band(sign_bin)
        assert lo <= rail_weight <= hi
        direct.append((word, heavy, rail_weight, rail_weight+plan.paid_band[0]-lo))
        observed.append(plan.measure(rows))
        if flat:
            raw.append(write_fields(rows, n.bit_length()))
        mass += len(rows)
    universe = (1 << count)-1
    vals = plan.final.evaluate(pack(observed,plan.final.inputs),universe)
    if flat:
        full = flat.evaluate(pack(raw,flat.inputs),universe)
    for j,(word,heavy,rail_weight,padded) in enumerate(direct):
        assert read(vals,plan.outputs,j) == word
        assert read(vals,plan.heavy_wires,j) == heavy
        assert sum(vals[w] >> j & 1 for w in plan.energy_wires) == rail_weight
        assert rail_weight + sum(vals[w] >> j & 1 for w in plan.padding) == padded
        assert plan.paid_band[0] <= padded <= plan.paid_band[1]
        if flat:
            assert read(full,outputs,j) == word
    assert (light_misses,light_losses) == {4:(0,0), 7:(10,117), 15:(6,403)}[n]
    return (count,mass,(light_misses,light_losses),len(address_bins),len(sign_bins),max(h.bit_count() for _,h,_,_ in direct),
            len(flat.gates) if flat else len(plan.final.gates))


def old_last_price(p):
    n = 2**p-1
    # Exactly the proper nonsingleton, nontop names have at least one lower and upper.
    extra = 2*(2**p-2*p-2)+p
    return (n+extra).bit_length()


def large_controls():
    end_cases = first_exact = off_dyadic = 0
    selected = []
    for p in range(5, 31):
        n = 2**p-1
        b = comb(n-1,2)
        r = b-1
        stride = 41 if p == 14 else 100
        price = price_intervals(n,r,stride)
        a,c = price.not_bound()
        assert old_last_price(p) == p+2
        if p >= 14:
            assert a+c <= p+1 and price.heavy_limit <= 5
            first_exact += 1
        for x in (0, 1, b//4, b//2, b-2):
            other = price_intervals(n,x,stride)
            assert sum(other.not_bound()) <= a+c
        if p in (13,14,15,20,30):
            selected.append((p,price.address_steps,price.sign_steps,a,c))
        end_cases += 6
        if p >= 22:
            # Pick a named size just inside the explicit off-dyadic region.
            n = 2**p-42*(1+isqrt(p*2**p))-3
            assert n.bit_length() == p
            stride_power = 1
            while p*stride_power**2 < 2**p:
                stride_power *= 2
            b = comb(n-1,2)
            new = price_intervals(n,b-1,stride_power-17)
            assert sum(new.not_bound()) <= p
            off_dyadic += 1
    return end_cases,first_exact,off_dyadic,selected


if __name__ == '__main__':
    print('literal score pairs and positive Boolean covers:',local_scores(),flush=True)
    for params in ((4,2,2,16,True),(7,14,2,128),(15,90,5,40)):
        print('named words, clauses, light-only misses/losses, used address/sign bins, peak heavy, gates:',batch_check(*params),flush=True)
    print('large radius controls, terminal Mersenne gains, off-dyadic exact controls:',large_controls(),flush=True)
