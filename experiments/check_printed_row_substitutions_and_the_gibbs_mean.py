"""Exact warmer activities, edited clause energies, anchor signs and honest midpoint prints."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from arithmetic_routing_and_numbered_native_rows import IndexedNativePrint
from check_coded_inputs_for_the_physical_gap import proper_loss, xor_packet
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from check_unordered_robust_reprint_energy import energy_layers, evaluate, outputs
from coded_inputs_for_the_physical_gap import connected_header
from parity_scores_at_five_row_junctions import thermal_table
from positive_wire_contraction_for_the_robust_row_mean import gate_factors
from printed_row_substitutions_and_the_gibbs_mean import (
    EDIT_RADIUS, TEMPERATURE_POWERS, TOLERANCE, anchor_sign_edits,
    estimated_mean_from_received_minimum, packet_row_count, universal_bounds, warm_constants,
)
from robust_matching_repairs_on_four_row_lifts import clause_gate_blocks


def activities_and_constants():
    ratios = 0
    for w, flag in product(TEMPERATURE_POWERS, (False, True)):
        t = F(1, 2**w)
        h0,h1,h2,h3 = thermal_table(flag, t)
        rho = h0*h2**3 / (h1**3*h3)
        assert 8*t < rho < 16*t
        z = 2*rho
        e,b = gate_factors(z)
        q = b/e
        assert q <= 4*z*z and 5*q < F(1, 2**(2*w-15))
        local_error = (F(128, 2*w-15)+64)*q + 32*z**4
        cap = F(1, 2**(w//2-4)) - local_error
        assert cap > 0 and 4*z < cap**2
        ratios += 1
    yes,no,excess = universal_bounds()
    assert yes > TOLERANCE + F(1, 10**10)
    assert no > TOLERANCE and excess < 7*F(1, 2**28)
    assert 192*TOLERANCE*76*8480 > 1
    assert EDIT_RADIUS*100*39920 < F(3, 32)
    assert F(3, 8*76*8480) + 4*TOLERANCE < F(1, 2**20)
    return ratios, tuple(float(v) for v in (yes,no,excess))


def partition_and_mean(counts, w):
    z, moment = evaluate(counts, F(1, 2**w))
    return z, moment/z


def edited_pressures():
    rng = Random(903281)
    runs = mass_checks = 0
    for n in range(3, 8):
        for trial in range(10):
            def random_row(arity):
                return tuple(rng.choice((-1,1))*i for i in rng.sample(range(1, arity+1), 3))
            old = [random_row(n) for _ in range(7 + trial)]
            modified = list(old)
            for index in rng.sample(range(len(old)), 1 + trial % 4):
                modified[index] = random_row(n+1)
            edits = sum(a != b for a,b in zip(old, modified, strict=True))
            h0,h1 = [Counter(loss(literal_masks(rows), word) for word in range(1 << (n+1)))
                     for rows in (old,modified)]
            assert abs(min(h0)-min(h1)) <= edits
            z0,_ = partition_and_mean(h0, 256)
            z1,mean = partition_and_mean(h1, 256)
            warm = []
            for w in TEMPERATURE_POWERS:
                z,m = partition_and_mean(h0,w)
                zz,_ = partition_and_mean(h1,w)
                assert zz*z0 <= z*z1*2**((256+w)*edits)
                warm.append(m)
                mass_checks += 1
            assert mean <= sum(warm)/len(warm) + F(5,3)*edits
            runs += 1
    return runs, mass_checks


def closure_tables():
    totals = []
    for decorated in (False,True):
        root,last,(rows,) = print_native(((1,2,3),), decorated)
        size = 1 << (last-root)
        full = (1 << size)-1
        values = {}
        for j in range(last-root):
            step = 1 << j
            stripe = ((1 << step)-1) << step
            while 2*step < size:
                step *= 2
                stripe |= stripe << step
            values[root+j+1] = stripe
        seen = 0
        for raw,anchor,charge in product(range(8),range(2),range(2)):
            values.update({i+1: full*((raw >> i) & 1) for i in range(3)})
            values[root] = full*anchor
            replacement = list(rows[:-4]) + [
                (root if charge == 0 else -root, end, pad) for _,end,pad in rows[-4:]]
            assert sum(a != b for a,b in zip(rows,replacement)) == 2
            failed = outputs(replacement, values, full)
            block = energy_layers(failed, full)
            end = energy_layers(failed[-4:], full)
            assert end[int(anchor == charge)] == full
            assert next(i for i,mask in enumerate(block) if mask) == int(anchor == charge)
            seen += size
        totals.append(seen)
    return totals


def local_ranks(packet):
    counts = Counter()
    labels, flags = [], []
    for block in clause_gate_blocks(packet):
        for x,y,z,inv in block:
            flags.append(inv)
            for site in (0,x,0,y,z,z):
                labels.append((site,counts[site]))
                counts[site] += 1
    return labels,flags,counts


def packet_controls():
    one = list(map(local_ranks, xor_packet(1)))
    assert one[0][2] == one[1][2]
    assert sum(a != b for a,b in zip(one[0][0],one[1][0])) == 31
    assert sum(a != b for a,b in zip(one[0][1],one[1][1])) == 4
    results = []
    for repeats,flag in product((2,4,10),(False,True)):
        zero,one = xor_packet(repeats)
        split = zero[:2*repeats] + one[2*repeats:]
        header = connected_header((1,2,3))
        sources = [header + zero + p for p in (zero,split,one)]
        losses = [min(proper_loss(s,x) for x in range(32)) for s in sources]
        assert losses == [0, repeats//2, repeats]
        tables = [IndexedNativePrint(s,flag) for s in sources]
        p = tables[0]
        assert all(t.rows == packet_row_count(repeats,p.block_size) and t.removed == p.removed
                   for t in tables)
        distances = []
        for left,right in ((tables[0],tables[1]),(tables[1],tables[2]),(tables[0],tables[2])):
            # Only old gate paths and inversion bits can change. Hub groups stay fixed.
            changed = 0
            for module in range(p.gate_modules):
                passive = (module % 6 // 2 + 1) % 3
                key = 15*module + 5*passive + 4
                changed += left.replacement[key] != right.replacement[key]
            flips = sum(a != b for a,b in zip(left.invert, right.invert))
            distances.append(192*changed + 48*flips)
        assert distances == [3072*repeats,3072*repeats,6144*repeats]
        target = F(3*len(sources[0]),32) + TOLERANCE*p.rows
        pairs = int(target)+1
        patch = list(anchor_sign_edits(p,pairs))
        assert len({i for i,_ in patch}) == len(patch) == 4*pairs and pairs > target
        for i,new in patch:
            old = p.row(i)
            assert new == (-old[0],old[1],old[2]) and abs(old[0]) == p.anchor
        results.append((repeats,p.block_size,p.rows,distances[0],len(patch)))
    return results


def growing_controls():
    rows = []
    for b,a in product((64,1024,1 << 24),(19,25)):
        n = packet_row_count(b,a)
        m = 8*b+3
        g = 28*b+15
        c,small = warm_constants(a)
        delta = F(int(n*EDIT_RADIUS),n)
        minimum = 4*g
        midpoint = minimum+b
        cut = F(32*minimum+3*m,32*n)
        yes_upper = F(minimum,n)+c*m/n + small+F(5,3)*delta
        assert yes_upper < cut-TOLERANCE
        assert F(midpoint,n) > cut+TOLERANCE
        pairs = int(3*F(m,32)+TOLERANCE*n)+1
        assert F(4*pairs,n) < F(1, 1<<20)
        edit_count = n*EDIT_RADIUS
        aligned = 4*int(edit_count/4)
        assert 0 <= aligned <= edit_count
        estimated = estimated_mean_from_received_minimum(minimum+aligned//4,n)
        assert abs(estimated - F(minimum+aligned//4,n)) < TOLERANCE
        rows.append((b,a,n,int(edit_count),4*pairs))
    return rows


if __name__ == "__main__":
    print("Exact warm activities and margins:",activities_and_constants())
    print("Substituted clause energies and pressure comparisons:",edited_pressures())
    print("Reoriented literal completions:",closure_tables())
    print("Native half-packet distances and actual changed anchor signs:",packet_controls())
    print("Growing native radius and scope-preserving changes to reverse the decision:",growing_controls())
