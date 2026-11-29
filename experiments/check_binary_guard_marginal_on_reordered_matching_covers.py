"""Check literal clamped partitions, positive guard contacts, and separated geographical pairs."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from alternating_cycle_distance_for_dense_gibbs_checks import is_matching
from balanced_cuts_of_the_native_matching_guard import square_order
from binary_guard_marginal_on_reordered_matching_covers import (
    GuardFiber, guard_marginal_constants, integrated_guard_wire, separated_pairs)
from check_sampling_the_full_weighted_guard_cover import literal_trace
from rounding_partly_active_guarded_matchings import GuardDecoder
from sampling_the_full_weighted_guard_cover import (
    CoverCells, NativeGuard, bit_index, cell_boundary, conditional_packet,
    elimination_profile, recover_cells)


def tiny_partitions():
    rng = Random(55417)
    count = draws = 0
    fixtures = (((1,-2,3),),tuple(tuple((1-2*((h>>j)&1))*(j+1) for j in range(3)) for h in range(8)))
    for rows,beta in product(fixtures,(1,256)):
        native = NativeGuard(rows,3,beta)
        dec = GuardDecoder(native.parent)
        width = 3+len(rows)
        words = range(1<<width) if len(rows)==1 else (0,10,(1<<width)-1)
        total = 0
        for h in words:
            fiber = GuardFiber(native,h)
            sampler = fiber.sampler(order=tuple(sorted(fiber.graph)),digits=None)
            expected,_ = literal_trace(rows,3,beta,guard_word=h)
            assert sampler.contract(None).integer_bounds()==(expected,expected)
            total += expected
            x,p = sampler.draw(rng)
            matching = native.matching(x,p,dec)
            e = native.energy(x,p)
            assert is_matching(dec.repairs.graph,matching) and dec.decode(matching).cost==e
            assert bit_index(fiber.guard_sites,x)==h and sampler.score(x,p)==Fraction(native.atom_integer(x,p),expected)
            assert sampler.score(x^(1<<fiber.guard_sites[0]),p)==0
            draws += 1
            count += 1
        if len(rows)==1:
            assert (total,total)==literal_trace(rows,3,beta)
            mixed = GuardFiber(native,5,free=3)
            sampler = mixed.sampler(order=tuple(sorted(mixed.graph)),digits=None)
            mixture = sum(literal_trace(rows,3,beta,guard_word=(4|a))[0] for a in range(4))
            assert sampler.contract(None).integer_lower==mixture
            x,p = sampler.draw(rng)
            assert bit_index(mixed.guard_sites,x)&~3==4 and native.energy(x,p)>=0
            count += 1
    return count,draws


def wire_and_seam_controls():
    wires = seam_edges = 0
    summary = []
    for side in (2,3,4):
        rows,n = square_order(side)
        cells = recover_cells(rows,n)
        nat = NativeGuard(rows,n,1)
        fiber = GuardFiber(nat,0)
        ring = fiber.guard_sites
        guard_set = set(ring)
        packets = {frozenset(v for v,_,_ in c):c for c in nat.contacts}
        for a,b in zip(ring,ring[1:]+ring[:1],strict=True):
            c = packets[frozenset((a,b))]
            for beta in (0,1,4,256):
                mat = integrated_guard_wire(beta)
                scale = 1<<beta
                assert mat[0][0]*mat[1][1]-mat[0][1]*mat[1][0]==(scale*scale-1)**2
                for x,y in product(range(2),repeat=2):
                    assert mat[x][y]==sum(conditional_packet(c,1,beta,(x<<a)|(y<<b)))
            wires += 1
        counts = Counter()
        for c,w in zip(nat.contacts,nat.factors.weights,strict=True):
            sites = [v for v,_,_ in c]
            if any(v in guard_set for v in sites):
                continue
            emitters = {cells.emitted(v) for v in sites}
            if len(emitters)>1:
                a,b = sorted(emitters)
                assert len(sites)==2 and w==8 and (b-a==1 or b-a==cells.count-1)
                counts[a if b==a+1 else b] += 1
        assert tuple(counts[i] for i in range(cells.count))==(4,)*cells.count
        seam_edges += sum(counts.values())
        assert all(min((cells.emitted(v)-cells.emitted(u))%cells.count,
                       (cells.emitted(u)-cells.emitted(v))%cells.count)<=1
                   for v,adj in fiber.graph.items() for u in adj)
        order = tuple(sorted(fiber.graph,key=lambda u:(cells.emitted(u),u)))
        frontier,load = cell_boundary(fiber.graph,cells,range(cells.count))
        assert (frontier,load)==(8,102)
        summary.append((side,elimination_profile(fiber.graph,order)))
    return wires,seam_edges,summary


def physical_guard_pair():
    rows,n = square_order(2)
    cells = recover_cells(rows,n)
    nat = NativeGuard(rows,n,256)
    pair, = separated_pairs(cells,range(2),2)
    full = (1<<(n+len(rows)))-1
    pins = full^sum(1<<i for i in pair)
    bounds = []
    order = None
    real_draws = []
    for j in range(4):
        h = pins|sum(((j>>r)&1)<<i for r,i in enumerate(pair))
        fiber = GuardFiber(nat,h)
        sampler = fiber.sampler(cells,digits=20,order=order)
        order = sampler.order
        z = sampler.contract(20).integer_bounds()
        assert z[0]<=z[1] and (z[1]-z[0])*10**12<z[0]
        bounds.append(z)
        if j in (1,3):
            x,p = sampler.draw(Random(74+j))
            assert bit_index(fiber.guard_sites,x)==h and len(p)==2248
            num = nat.atom_integer(x,p)
            lo,hi = sampler.score_bounds(x,p,20)
            assert lo==Fraction(num,z[1]) and hi==Fraction(num,z[0])
            real_draws.append(nat.energy(x,p))
        del sampler,fiber
    a,b,c,d = bounds
    lower = a[0]*d[0]
    upper = a[1]*d[1]
    assert lower>2**254*b[1]*c[1] and upper<2**256*b[0]*c[0]
    w = integrated_guard_wire(256)
    direct_num,direct_den = w[0][0]*w[1][1],w[0][1]*w[1][0]
    assert 2*lower*direct_den>b[1]*c[1]*direct_num
    assert upper*direct_den<2*b[0]*c[0]*direct_num
    return pair,tuple(z[0].bit_length() for z in bounds),real_draws


def generator_cells(q):
    t = q*q
    first = []
    for j in range(4):
        for u in range(t):
            x,y = divmod(u,q)
            z,w = ((x+2*y,y),(x+2*y+1,y),(x,y+2*x),(x,y+2*x+1))[j]
            first.extend((u,(z%q)*q+w%q))
    return CoverCells((0,)*(6*t),tuple(first),t)


def packing_controls():
    rng = Random(5567)
    cases = large_pairs = 0
    for q in (2,3,4,6,9,16,256):
        t = q*q
        cells = generator_cells(q)
        if q<=9:
            rows,n = square_order(q)
            actual = recover_cells(rows,n)
            assert actual.clauses[:8*t]==cells.clauses
        cuts = ({i for i in range(t) if i%2},set(range(t//2)),set(rng.sample(range(t),t//2)))
        for left in cuts:
            for radius in (2,3,4) if q<256 else (2,):
                pairs = separated_pairs(cells,left,radius)
                sites = [z for pair in pairs for z in pair]
                owners = [cells.clauses[i-6*t] for i in sites]
                assert len(set(owners))==len(owners)
                assert all((owners[k] in left)!=(owners[k+1] in left) for k in range(0,len(owners),2))
                assert all(b==a+1 for a,b in pairs)
                assert all(b+1<c for (_,b),(c,_) in zip(pairs,pairs[1:]))
                positions = sorted(owners)
                if positions:
                    assert min((b-a)%t for a,b in zip(positions,positions[1:]+positions[:1],strict=True))>=radius
                short = 0
                for a,b in zip(cells.clauses[::2],cells.clauses[1::2],strict=True):
                    dist = min(abs(a-b),t-abs(a-b))
                    short += int(0<dist<radius)
                if q>=radius:
                    assert short<=8*radius*q
                if q>=128*radius:
                    assert 1600*radius*len(pairs)>=3*t
                    large_pairs += len(pairs)
                cases += 1
    for beta in (1,3,256):
        alpha,gap,radius = guard_marginal_constants(beta)
        assert 0<alpha<1 and 0<gap<1 and alpha>=Fraction(1,1<<(32*beta))
        target = 32*(1<<(2*beta))/gap
        assert 2**int(alpha*radius)>=target
    return cases,large_pairs


if __name__=='__main__':
    print("literal clamped partition comparisons and decoded full matchings",tiny_partitions(),flush=True)
    print("directed guard wires, four-wire seams and fixed-order widths",wire_and_seam_controls(),flush=True)
    print("physical guard pair, clamped integer bit lengths and sampled energies",physical_guard_pair(),flush=True)
    print("separated-pair cut controls and certified large-grid pairs",packing_controls(),flush=True)
