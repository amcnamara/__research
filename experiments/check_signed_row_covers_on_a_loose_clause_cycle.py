"""Check literal phases, projected masses, purification bounds and the loose-cycle rate."""

from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import isqrt, prod
from random import Random

from check_microscopic_output_from_signed_row_queries import original_energy
from check_optimal_phases_of_two_overlapping_queries import KERNEL, integer_gauge, positive_grounded_cofactor
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from microscopic_output_from_signed_row_queries import native_packet, private_fields, signs
from signed_row_covers_on_a_loose_clause_cycle import (
    LooseCover, ReferenceCycle, add, mul, named_word, perron_insert, phase_gain,
    raw_assignment_rate, schedule, segment_program, trace,
)


def walsh(values):
    result = list(values)
    half = 1
    while half < len(result):
        for block in range(0,len(result),2*half):
            for i in range(block,block+half):
                a,b = result[i],result[i+half]
                result[i],result[i+half] = a+b,a-b
        half *= 2
    return result


def schedule_checks(rng):
    phases = tested = 0
    for n in range(3,8):
        all_sites = (1 << n)-1
        options = sorted((rows.bit_count(),rows,rows | ((rows << 1)&all_sites) | (rows >> (n-1)))
                         for rows in range(1 << n))
        for xs,ys in product(range(1 << n),repeat=2):
            wanted = next(size for size,rows,available in options
                          if not ys&~rows and not xs&~available)
            instructions = schedule(n,xs,ys)
            assert len(instructions) == wanted
            recovered_x = recovered_y = 0
            for i,m in instructions:
                recovered_x ^= ((m&1) << i) ^ ((m >> 1 & 1) << ((i+1)%n))
                recovered_y ^= (m >> 2 & 1) << i
            assert (xs,ys) == (recovered_x,recovered_y)
            for _ in range(2):
                wx,wy = rng.getrandbits(n),rng.getrandbits(n)
                corners = [(wx >> i & 1)+2*(wx >> ((i+1)%n) & 1)+4*(wy >> i & 1) for i in range(n)]
                assert prod(signs(m,corners[i]) for i,m in instructions) == signs(xs,wx)*signs(ys,wy)
                phases += 1
            tested += 1
    return tested,phases


def full_histograms(model):
    tests = 0
    for n in (3,4):
        for twists in ((0,)*n,(1,)*n,tuple(i%2 for i in range(n))):
            table = {(d,s,a):model.step(d,shared=s,exclusive=a)[2]
                     for d,s,a in product((0,1),repeat=3)}
            totals = [0]*(n+1)
            for xs,ys in product(range(1 << n),repeat=2):
                mass = trace(reduce(mul,(table[t,xs >> i & 1,ys >> i & 1]
                                        for i,t in enumerate(twists))))
                totals[len(schedule(n,xs,ys))] += mass
            assert model.histogram(twists) == totals
            exceptional = model.histogram(twists,{i:dict(shared=1,exclusive=0) for i in range(n)})
            assert [i for i,p in enumerate(exceptional) if p] == [(n+1)//2]
            tests += 4**n+1
    return tests


def literal_slices(decorated, model, rng):
    packet = native_packet(decorated)
    atoms = phases = rotations = 0
    for n in (3,4):
        length = 1 << n
        for trial in range(6):
            twists = tuple(rng.randrange(2) for _ in range(n))
            ref = ReferenceCycle(decorated,twists)
            private = tuple(rng.randrange(len(packet.heights)) for _ in range(n))
            fields = [private_fields(z,decorated) for z in private]
            refs = tuple((2*i+1,(2*((i+1)%n)+1)*(-1 if twists[(i+1)%n] else 1),2*i+2)
                         for i in range(n))
            wx,wy = rng.getrandbits(n),rng.getrandbits(n)
            switch = sum(((wx >> i & 1)+2*(wy >> i & 1)) << (2*i) for i in range(n))
            clauses = [tuple(-v if switch >> (abs(v)-1) & 1 else v for v in row) for row in refs]
            _,_,blocks = print_native(clauses,decorated)
            masks = list(map(literal_masks,blocks))
            energies = []
            raw_prob = []
            raw_roots = [isqrt(h << 60) for h in ref.h]
            raw_heights = []
            for word in range(length*length):
                xs,ys = word%length,word//length
                corners = [ref.corner(i,xs >> i & 1,xs >> ((i+1)%n) & 1,ys >> i & 1) for i in range(n)]
                local = [original_energy(y,z,decorated) for y,z in zip(corners,private)]
                for root in (0,1):
                    named = named_word(xs^wx,ys^wy,private,root,decorated)
                    assert [loss(m,named) for m in masks] == local
                    atoms += n
                energies.append(sum(local))
                first = xs & 1
                p = F(ref.suffix[0][first][first],trace(ref.suffix[0]))
                for i in range(n):
                    choices = ref.choices(i,xs >> i & 1,first)
                    p *= F(choices[2*(xs >> ((i+1)%n) & 1)+(ys >> i & 1)],sum(choices))
                assert p == F(prod(ref.h[c] for c in corners),trace(ref.suffix[0]))
                raw_prob.append(p)
                raw_heights.append(prod(raw_roots[c] for c in corners))
                rotations += 1
            assert sum(raw_prob) == 1
            raw_coefficients = walsh(raw_heights)
            assigned = [0]*(n+1)
            for m,c in enumerate(raw_coefficients):
                assigned[((m%length) | (m//length)).bit_count()] += c*c
            assert ref.raw_degree_histogram(30) == assigned
            ceiling = max(energies)
            heights = [1 << (128*(ceiling-e)) for e in energies]
            coefficients = walsh(heights)
            totals = [0]*(n+1)
            costs = [len(schedule(n,m%length,m//length)) for m in range(len(heights))]
            for c,k in zip(coefficients,costs):
                totals[k] += c*c
            actual = model.histogram(twists,{i:dict(field=d) for i,d in enumerate(fields)})
            assert all(a*sum(totals) == b*sum(actual) for a,b in zip(actual,totals))
            full_switch = wx | (wy << n)
            for cap in range(n+1):
                kept = [c if k <= cap else 0 for c,k in zip(coefficients,costs)]
                plain = walsh(kept)
                switched = walsh([c*signs(m,full_switch) for m,c in enumerate(kept)])
                assert sum(c*c for c in plain) == len(heights)*sum(totals[:cap+1])
                assert all(x == plain[y^full_switch] for y,x in enumerate(switched))
                if cap == n:
                    assert plain == [len(heights)*a for a in heights]
                phases += len(plain)
            for _ in range(3):
                xs,ys,zs = ref.draw(rng)
                assert len(zs) == n and xs < length and ys < length
    return atoms,rotations,phases


def purification_checks(rng):
    identities = 0
    kernel_checks = 0
    for ell in (1,2,3,4):
        fields = tuple(rng.randrange(5) for _ in range(2*ell-1))
        weights,cost,kernel = segment_program(fields)
        n = len(cost)
        assert walsh(kernel) == [n*c for c in cost]
        if ell == 2:
            assert tuple(kernel) == KERNEL
        for m,c in enumerate(cost):
            # Exhaustively compare to subsets of the actual ell rows in the open path.
            want = min(r.bit_count() for r in range(1 << ell)
                       if all(not(m >> (2*i)&1) or r >> i & 1 for i in range(ell))
                       and all(not(m >> (2*i-1)&1) or (r >> (i-1)&3) for i in range(1,ell)))
            assert want == c
        # Two real vector components test arbitrary nonconstant purifications and all site dephasings.
        for _ in range(3):
            vectors = [[rng.randrange(-7,8) for _ in cost] for _ in range(2)]
            norm = sum(x*x for v in vectors for x in v)
            spectra = [walsh(v) for v in vectors]
            scored = sum(c*sum(b[m]**2 for b in spectra) for m,c in enumerate(cost))
            for i in range(2*ell-1):
                second = 0
                masses = [0,0]
                for b in (0,1):
                    parts = [[x if (j >> i & 1) == b else 0 for j,x in enumerate(v)] for v in vectors]
                    masses[b] = sum(x*x for p in parts for x in p)
                    coeff = [walsh(p) for p in parts]
                    dist = [sum(u[m]**2 for u in coeff) for m in range(n)]
                    assert all(w == dist[m^(1 << i)] for m,w in enumerate(dist))
                    second += sum(c*w for c,w in zip(cost,dist))
                assert sum(masses) == norm and (scored-second)**2 <= n*n*masses[0]*masses[1]
                identities += 1
            kernel_checks += n
    for field in product((1,2),repeat=3):
        weights,_,_ = segment_program(field)
        assert positive_grounded_cofactor(integer_gauge([isqrt(w) for w in weights],1 << 2))
    return identities,kernel_checks


def rate_checks(decorated, model):
    zero,one,_,_,_,_ = model.step()
    lower,upper = perron_insert(add(zero,one),one,depth=82,precision=490)
    floor = (38728123829172410347622669441197992,40952582076886447618550200264392173)[decorated]
    assert F(floor,10**35) < lower-F(1,1 << 127) <= upper < F(floor+1,10**35)
    rates = model.rates()
    other = ((199915184750,287596763088,463535676,208012145371),
             (230127895568,232575563255,287468613,240378346074))[decorated]
    bounds = [rates["exclusive"],rates["fair"],rates["motif"],raw_assignment_rate(decorated)]
    for (lo,hi),expected in zip(bounds,other):
        assert F(expected,10**12) < lo <= hi < F(expected+1,10**12)
    assert rates["motif"][0]*phase_gain() > F(1,1 << 271)
    # The per-segment exact purification optimum is strictly below the positive vector.
    assert F(1,1 << 259) < phase_gain() < F(1,1 << 256)
    return floor,other


if __name__ == "__main__":
    rng = Random(87431)
    print("minimum covers and literal query phases",schedule_checks(rng))
    print("single-site dephasings and open-path Fourier entries",purification_checks(rng))
    for decorated in (False,True):
        model = LooseCover(decorated)
        print("decorated",decorated,"unconditioned histogram controls",full_histograms(model),
              "literal block scores, reference rotations, projected readouts",literal_slices(decorated,model,rng))
        print("full optimum floor at 35 decimals and other floors at 12",rate_checks(decorated,model))
