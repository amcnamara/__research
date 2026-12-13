"""Shuffle all three shore labels and read two names on the decoded calibrated frame."""
from fractions import Fraction
from random import Random

import numpy as np

from a_single_prism_cycle_in_each_of_two_orders import PathFormula, TwoCycles, toy
from check_all_three_addresses_on_the_fixed_pair_prism_guard import solve
from check_boundary_weights_in_one_cycle_of_paired_prism_contacts import sampled,raw
from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from one_cycle_of_paired_contacts_with_buffered_prism_flags import probe
from reading_the_interleaved_prism_arms_without_their_order import Recovered,orientations
from permuted_singletons_on_cycles_of_paired_prism_contacts import ReceivedCycles
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin


def reindex(h,index):
    rng = Random(8321)
    order = list(range(len(h.triples)))
    rng.shuffle(order)
    triples = [tuple((k,13-7*z) for k,z in enumerate(h.triples[i])) for i in order]
    return triples,order.index(index),order


def compare():
    # A genuine even number of flags. Exactly one direction can work.
    p = PathFormula(1,[(1,1,1)])
    h = TwoCycles(p.route,1).contacts
    table,mark,_ = reindex(h,9*h.n+2)
    assert len(tuple(orientations(ReceivedCycles(table,mark))))==1
    try:
        Recovered(table,mark)
    except ArithmeticError as exc:
        print("clause order recognized",exc)
        assert exc.args[0]==("boundary size exceeds cap",115)
    else:
        raise AssertionError("missed boundary cap")
    for t in (1,2,4,8,12,32,64):
        for blocked in (False,True):
            z = toy(t,blocked=blocked)
            h = z.contacts
            for inv in (False,True):
                marker = 9*h.n+(0 if inv else 2)
                triples,mid,order = reindex(h,marker)
                answer = Recovered(triples,mid)
                assert len(answer.oriented)==2 and answer.t==t and answer.cost==128
                counts = answer.counts[::-1] if inv else answer.counts
                clean = answer.clean[::-1] if inv else answer.clean
                assert clean[0]==z.clean_base
                assert clean[1]==(0 if blocked else 2*z.clean_base*z.factor)
                leak = Fraction(sum(counts)-sum(clean),sum(clean))
                assert 0<leak and sum(counts)-sum(clean)<=z.clean_base*z.bound()
                if t==1:
                    got = {tuple(sorted(order[v] for v in answer.selection(b,j)))
                           for b,size in enumerate(answer.counts) for j in range(size)}
                    assert got=={tuple(sorted(h.selection(x))) for x in raw(h)}
                for b,c in enumerate(answer.counts):
                    answer.selection(b,0)
                    answer.selection(b,c-1)
                if t in (1,8,32,64):
                    print("t,blocked,inv,XOR-one,leak",t,blocked,inv,
                          float(Fraction(counts[1],sum(counts))),float(leak))
                if not blocked and not inv and t in (8,12,32):
                    try:
                        sampled(h,marker,cap=10000,keep=False)
                    except ArithmeticError as error:
                        assert error.args[0][0]=="cycle row cap"
                        print("paired order budget",t,error)
                    else:
                        raise AssertionError("expected the earlier order to exceed cap")
                    exact,_ = solve(h.triples,marker,94)
                    assert exact==answer.counts


def numbered(inv):
    rng = Random(457)
    prior = None
    for blocked in (False,True):
        h = toy(1,blocked=blocked).contacts
        p = probe(h,inv).program
        job,reader,obs,tap = carrier(p)
        if prior is not None:
            old,oldtap,default = prior
            assert tap==oldtap and default==p.ground(p.default)
            assert all(x[1]==y[1] and a==b for (x,a),(y,b) in zip(obs,old,strict=True))
            changed = sum(x!=y for x,y in zip(old,obs,strict=True))
            print("switched",changed,"of",len(obs))
        prior = obs,tap,p.ground(p.default)
        model = ReceivedJoin(reader,{},obs,tap)
        result = Recovered(model.triples,model.marker)
        assert model.inverted==inv and model.unit==job.ground_factor
        n = model.law.N
        assert model.fiber.lift_count==1<<(29*(n-len(job.checks))-14)
        count = model.floor_counts(result.counts)
        want = ((115,32),(79,68)) if blocked else ((116,80),(79,117))
        assert count==tuple(x*model.fiber.lift_count*model.unit for x in want[inv])
        q = model.law.q
        assert (model.fiber.lift_count*model.fiber.logical_count<<2000)*q.numerator < (
            sum(count)*q.denominator)
        taps = []
        for bit in (0,1,None):
            word = (model.draw(result.counts,result.draw,rng) if bit is None else
                    model.lift(result.draw(rng,bit=bit^inv),rng))
            data = np.frombuffer(word.to_bytes((30*n+7)//8,"little"),dtype=np.uint8)
            values = 1^np.unpackbits(data,bitorder="little")[:30*n]
            assert all(values[x-1]^values[y-1]==rhs for (x,y),rhs in obs)
            a,b = (int(values[x-1]) for x in tap)
            assert bit is None or bit==a^b
            taps.append((a,b))
            parities = values.reshape(n,30).sum(axis=1)%2
            w = int.from_bytes(np.packbits(parities,bitorder="little").tobytes(),"little")
            assert model.law.energy(w)==model.law.floor
        print("N,tap,blocked,inv,counts,values",n,tap,blocked,inv,want[inv],taps,flush=True)
        del reader,model


if __name__=="__main__":
    compare()
    for invert in (False,True):
        numbered(invert)
