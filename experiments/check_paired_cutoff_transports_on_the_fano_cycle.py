"""Physical capacities, conditional tilted variances and full pair-cost coefficients."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_sat_loss_at_five_row_junctions import print_native
from finite_edit_costs_on_the_thermal_fano_cycle import RATIO_ENDPOINTS, preferred_joint, stationary_variances
from near_optimal_binary_words_on_signed_sources import stitch_copies
from paired_cutoff_transports_on_the_fano_cycle import (
    FRACTIONS, SCALE, PairedFanoTransport, cost_changes, exchanges, local_floors)
from reverse_cutoff_transport_on_fano_blocks import GOOD, IMPERFECT, arrival, disintegrate
from thermal_distance_on_the_stitched_fano_cycle import (
    Bounds, Perron, constant, dot, normalise, sum_matrix)


def scaled(c,x):
    return Bounds(c*x.lo,c*x.hi) if c >= 0 else Bounds(c*x.hi,c*x.lo)


def interval(points, grid=1 << 48):
    margin = F(1,1 << 56)
    low = max(0,min(points)-margin)
    high = min(1,max(points)+margin)
    return Bounds(F(int(low*grid),grid),-F((-high*grid).__floor__(),grid))


def local_bounds(h,ratios):
    table = {}
    for b in range(2):
        joints = [preferred_joint(h,r,b) for r in ratios]
        for y in GOOD:
            pmfs,total = [],[]
            for joint in joints:
                row = joint[y]
                mass = sum(row.values())
                total.append(mass)
                pmfs.append([sum(p for x,p in row.items() if (x^y).bit_count()==j)/mass
                             for j in range(4)])
            pmf = [interval(vals) for vals in zip(*pmfs)]
            # Each exact conditional mean lies between its nominal endpoints up to 6*2^-60.
            means = [sum(j*p for j,p in enumerate(row)) for row in pmfs]
            mean = Bounds(min(means)-F(1,1 << 55),max(means)+F(1,1 << 55))
            table[b,y] = interval(total),pmf,mean
    return table


def conditional_pairs(h,decorated,ratios):
    changed = cost_changes(exchanges(h,decorated))
    table = local_bounds(h,ratios)
    for b,l,z in product(range(2),GOOD,GOOD):
        s = (z>>2)&1
        p1,q1,m1 = table[s,l]
        p2,q2,m2 = table[b,z]
        prob = p1*p2
        original = m1+m2
        pmf = [sum((q1[i]*q2[d-i] for i in range(4) if 0<=d-i<4),constant(0))
               for d in range(7)]
        changes = [FRACTIONS[decorated][b]*v/SCALE**2 for v in changed.get((b,l,z),(0,)*7)]
        edit = sum(j*c for j,c in enumerate(changes))
        mean = original
        if any(changes):
            assert prob.lo > 0 and sum(changes) == 0
            reciprocal = constant(1)/prob
            mean += scaled(edit,reciprocal)
            for j,c in enumerate(changes):
                cell = pmf[j]+scaled(c,reciprocal)
                pmf[j] = Bounds(max(0,cell.lo),min(1,cell.hi))
        yield b,prob,original,mean,edit,pmf


def cost_coefficient(family,decorated):
    engines = family.bounds(144)
    matrix,_ = normalise(sum_matrix(family,engines,[1]*128),112)
    p = Perron(matrix,112)
    ratio = p.left[1]/p.left[0]
    pi = [p.left[b]*p.right[b]/dot(p.left,p.right) for b in range(2)]
    delta = constant(0)
    for b,prob,old,_,edit,_ in conditional_pairs(family.h,decorated,(ratio.lo,ratio.hi)):
        if edit:
            value = scaled(2*edit,old)+constant(edit*edit)/prob
            products = [q*s for q in (pi[b].lo,pi[b].hi) for s in (value.lo,value.hi)]
            delta += Bounds(min(products)/2,max(products)/2)
    v,hv,_ = stationary_variances(decorated)
    assert hv.lo+delta.lo>0
    return Bounds(1/(2*(v.hi-hv.lo-2*delta.lo)),
                  1/(2*(v.lo-hv.hi-2*delta.hi))),delta


def uniform_tilts(family,decorated):
    ratios = [F(k,1000) for k in RATIO_ENDPOINTS[decorated]]
    count = 0
    smallest,largest,noise = F(9),F(0),F(9)
    for _,_,_,mean,_,pmf in conditional_pairs(family.h,decorated,ratios):
        smallest,largest = min(smallest,mean.lo),max(largest,mean.hi)
        for i in range(64):
            lower,upper = F(32+i,96),F(33+i,96)
            norm = sum(p.hi*upper**j for j,p in enumerate(pmf))
            variance = sum(p.lo*pmf[k].lo*(j-k)**2*lower**(j+k)
                           for j,p in enumerate(pmf) for k in range(j))/norm**2
            noise = min(noise,variance)
            count += 1
    assert smallest > F(9,4) and largest < 3 and noise > F(51,100)
    return count, (float(smallest),float(largest),float(noise))


def all_marginals(h,decorated):
    capacities = local_floors(h,decorated)
    changed,spent = Counter(),Counter()
    target,source,cost_seam = Counter(),Counter(),Counter()
    f3 = [min(3*min((x^y).bit_count() for y in GOOD),3*x.bit_count()-2) for x in range(128)]
    menu = exchanges(h,decorated)
    for b,l,v,zh,zl,uh,ul,mass in menu:
        for z,u,sign in ((zh,uh,-1),(zh,ul,1),(zl,ul,-1),(zl,uh,1)):
            cost = (z^v).bit_count()+(l^u).bit_count()
            assert 3*cost == f3[u]+f3[v]-f3[l]-f3[z]
            key = (b,l,z,u,v)
            changed[key] += sign*mass
            if sign < 0:
                spent[key] += mass
            target[b,l,z] += sign*mass
            source[b,u,v] += sign*mass
            cost_seam[b,(l>>2)&1,cost] += sign*mass
            assert cost > 0
    assert not any(target.values()) and not any(source.values()) and not any(cost_seam.values())
    for (b,l,z,u,v),n in spent.items():
        assert n <= capacities[b,z,v]*capacities[(z>>2)&1,l,u]
    return len(menu),len(spent),len(changed),len(cost_seam)


def real_prefix_capacities(sampler,decorated):
    lower = local_floors(sampler.target.h,decorated)
    tested = 0
    for i,anchor,b in product((4,5,8,9),range(2),range(2)):
        weights,error = sampler.approximate_weights(168,i,anchor,b,False)
        volume,_,parts = disintegrate(weights,b)
        upper_mass = sum(weights)+128*error
        for (seam,y,x),floor in lower.items():
            if seam != b:
                continue
            base = volume-(128*weights[x] if x in IMPERFECT else 0)
            numerator = base*arrival().joint[y].get(x,0)
            for policy,mass in parts:
                numerator += mass*policy.joint.get(y,{}).get(x,0)
            assert (numerator-10**6*error)*SCALE >= floor*upper_mass
            tested += 1
    return tested


class HighFirst(Random):
    def getrandbits(self,k):
        if not getattr(self,"used",False):
            self.used = True
            return (1 << k)-1
        return super().getrandbits(k)


def emitted_candidates(sampler):
    rng = Random(472090)
    redirects = 0
    for b,anchor in product(range(2),range(2)):
        key = max((k for k in sampler.changes if k[0]==b),key=lambda k:sum(sampler.changes[k][1]))
        _,l,z,u,v = key
        choices,counts = sampler.changes[key]
        a = (z>>2)&1
        lo,hi = sampler.atom_bounds(4,anchor,a,l,u,144)
        lo2,hi2 = sampler.atom_bounds(5,anchor,b,z,v,144)
        remove = sampler.amounts[b]*sum(counts)/SCALE**2
        assert F(1,10000) < remove/(hi*hi2) <= remove/(lo*lo2) <= 1
        changed = sampler.redirect(4,anchor,b,l,z,u,v,HighFirst(510+b+anchor))
        assert changed != u and changed in choices
        redirects += 1
    blocks = sampler.target.blocks
    fallback = delivered = 0
    for cap in (0,1,blocks,2*blocks,7*blocks):
        seed = rng.getrandbits(64)
        candidate,target = sampler.coupled_blocks(Random(seed))
        cost = sum((x^y).bit_count() for x,y in zip(candidate,target))
        result = sampler.sample_blocks(cap,Random(seed))
        assert result == (target if cost <= cap else candidate)
        assert sum((x^y).bit_count() for x,y in zip(candidate,result)) <= cap
        delivered += cost <= cap
        fallback += cost > cap
    assert delivered and fallback
    return redirects,delivered,fallback


def registered_draw(decorated):
    sampler = PairedFanoTransport(6,decorated)
    seed = 7315+decorated
    cap = 0 if decorated else 42
    blocks = sampler.sample_blocks(cap,Random(seed))
    full = sampler.sample_full(cap,Random(seed))
    rows = stitch_copies(sampler.target.base*1024,6)
    anchor = 43
    width = 13 if decorated else 10
    end = anchor+width*len(rows)
    assert len(full)==end and min(full)==1 and max(full)==end
    assert all(v in (0,1) for v in full.values())
    assert [sum(full[7*i+j+1]<<j for j in range(7)) for i in range(6)] == blocks
    _,_,native = print_native([(1,2,3)],decorated)
    indices = sorted({0,len(rows)-1,*range(0,len(rows),127),*(j*len(sampler.target.base)*1024-1
                      for j in range(1,7))})
    for j in indices:
        local = {i+1:full[abs(v)]^(v<0) for i,v in enumerate(rows[j])}
        local[4] = full[anchor]
        local.update({4+k:full[anchor+width*j+k] for k in range(1,width+1)})
        assert direct_loss(native[0],local) >= int(not any(local[i] for i in (1,2,3)))
    return len(full),len(indices)


def main():
    parser = ArgumentParser()
    parser.add_argument("--registered-full",action="store_true",help="draw and inspect both complete 1024-repeat prints")
    args = parser.parse_args()
    for decorated in (False,True):
        sampler = PairedFanoTransport(12,decorated)
        family = sampler.target
        print("Printer",decorated,"exchange and marginal controls",all_marginals(family.h,decorated),flush=True)
        coeff,delta = cost_coefficient(family,decorated)
        floor = F(95690440 if decorated else 96610574,10**8)
        assert floor < coeff.lo <= coeff.hi < floor+F(1,10**8) and delta.hi<0
        print("Coefficient, per-site change in target-mean variance",float(coeff.lo),float(coeff.hi),
              float(delta.lo),float(delta.hi),flush=True)
        print("Conditional tilt intervals and bounds",uniform_tilts(family,decorated),flush=True)
        print("Finite-prefix capacities and emitted pair controls",real_prefix_capacities(sampler,decorated),
              emitted_candidates(sampler),flush=True)
        if args.registered_full:
            print("Full registered coordinates and checked native groups",registered_draw(decorated),flush=True)


if __name__ == "__main__":
    main()
