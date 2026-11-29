"""Verify every corrected orbit atom, the conditional energy table, and original native draws."""

from collections import Counter
from fractions import Fraction as Q
from math import comb
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_decoding_mutually_dependent_projective_ports import join_signed_blocks, local_partitions
from check_recovering_signed_five_row_paths import scramble
from check_sampling_signed_projective_line_quartets import Choices
from projective_line_native_profiles import ProjectiveLines
from transporting_full_projective_laws_through_weak_sites import (
    WeakJoinedGenerator, WeakProjectiveSites, measured_model,
)


class Trial(Choices):
    def choice(self, values):
        return values[self.randrange(len(values))]


def subsets(sites):
    words=[0]
    for a in sites:
        words += [w^(1 << (a-1)) for w in words]
    return words


def all_orbit_atoms():
    g=ProjectiveLines(4)
    ratio=Q(1,16)
    center=0b10111010101
    model=WeakProjectiveSites(g,g.syndrome(center),center,ratio,[3])
    counts=Counter()
    weak=Counter(model.loss(center^w) for w in subsets(model.weak))
    z_weak=sum(n*ratio**e for e,n in weak.items())
    proposal_scale=z_weak*(1+Q(1,model.den))**len(model.strong)
    accepted=bad=Q(0)
    tied=0
    for support in range(1<<g.points):
        nearest=min((support^v for v in g.linear),key=lambda v:(v.bit_count(),v))
        if support!=nearest:
            continue
        if sum((support^v).bit_count()==support.bit_count() for v in g.linear)>1:
            tied+=1
        t=support&model.weak_mask
        u=support^t
        j=u.bit_count()
        et=model.loss(center^t)
        e=model.loss(center^support)
        counts[e]+=1
        assert 6*(e-et)>=model.slope6*j
        # Feed the real method its outside coin outcomes, a success coin, and phase zero.
        script=Trial([1-(u>>(a-1)&1) for a in model.strong])
        assert model.try_transport(t,script)==center^support
        correction=ratio**(e-et)*model.den**j
        mass=ratio**et*Q(1,model.den**j)*correction/proposal_scale
        assert 0<correction<=1 and mass==ratio**e/proposal_scale
        accepted+=mass
        if u:
            bad+=mass
    assert sum(counts.values())==2048 and tied>0
    exact=sum(n*ratio**e for e,n in counts.items())
    assert exact==model.relative_orbit_sum(Q(1,100))==accepted*proposal_scale
    assert z_weak<=exact<=z_weak*(1+Q(1,model.den))**len(model.strong)
    assert bad/accepted<=Q(len(model.strong),model.den)
    assert model.try_transport(0,Trial([0]*len(model.strong))) is None
    return sum(counts.values()),len(counts),tied


def check_table(model,rng):
    table=model.weak_law
    hist=Counter()
    for w in subsets(model.weak):
        energy=model.loss(model.center^w)
        hist[energy]+=1
        if table.suffix is None:
            assert (w,1) in table.bins[energy]
            continue
        switched=w^table.gauge
        selected=[bool(switched>>(a-1)&1) for a in model.weak]
        t,q=sum(selected),sum(m for m,b in zip(table.margins,selected) if b)
        size=dict(table.bins[energy])[t,q]
        probability=Q(size,dict(zip(table.levels,table.counts))[energy])
        for i,b in enumerate(selected):
            nt,nq=t-b,q-b*table.margins[i]
            probability *= Q(table.suffix[i+1][nt,nq],table.suffix[i][t,q])
            t,q=nt,nq
        assert probability==Q(1,dict(zip(table.levels,table.counts))[energy])
    assert hist==dict(zip(table.levels,table.counts))
    assert model.loss(model.center^table.minimum_mask())==min(hist)
    z=sum(n*model.ratio**(e-table.minimum) for e,n in hist.items())
    estimate=table.relative_sum(Q(1,10000))
    assert estimate<=z<=(1+Q(1,10000))*estimate
    for _ in range(20):
        assert model.contains_only_weak(table.sample(rng))
    return sum(hist.values())


def pair_tables():
    g=ProjectiveLines(8)
    sites=tuple(range(128,134))
    rng=Random(271)
    frame=rng.getrandbits(g.points)
    gauge=(1,-1,1,1,-1,-1)
    checked=0
    methods=[]
    for orientation,extra in ((1,False),(-1,False),(1,True)):
        err=0
        for i,a in enumerate(sites):
            for j in range(i+1,len(sites)):
                if (orientation*gauge[i]*gauge[j]<0)^bool(extra and (i,j)==(0,1)):
                    err |= 1<<g.line_index(a,sites[j])
        for i,a in enumerate(sites):
            for b in range(16,16+i):
                err |= 1<<g.line_index(a,b)
        for ratio in (Q(1,256),Q(99,100)):
            model=WeakProjectiveSites(g,g.syndrome(frame)^err,frame,ratio,sites)
            assert (model.switch() is None)==extra
            if not extra:
                assert model.switch()[1]==orientation
            table=model.weak_law
            if ratio>Q(1,2):
                assert table.higher_count*ratio**(table.levels[1]-table.minimum)>table.counts[0]
            checked+=check_table(model,rng)
            methods.append(model.weak_law.suffix is not None)
    triple=WeakProjectiveSites(g,0,0,Q(1,5),(1,2,3))
    assert not triple.sum_free and triple.weak_law.suffix is None
    checked+=check_table(triple,rng)
    return checked,sum(methods),len(methods)-sum(methods)+1


def growing_trap():
    g=ProjectiveLines(10)
    weak=tuple(range(512,534))
    selected=set(weak)
    errors=set()
    opposed={g.line_index(a,b) for i,a in enumerate(weak) for b in weak[i+1:]}
    for a in weak:
        eligible=[g.line_index(a,b) for b in range(1,g.order) if b<(b^a) and
                  b not in selected and (b^a) not in selected]
        errors.update(eligible[:251])
        opposed.update(eligible[:245])
    assert len(errors)==251*len(weak)
    signs=sum(1<<j for j in errors)
    model=measured_model(g,signs,Q(1,32))
    assert model.weak==weak and model.center==0 and model.slope6>=g.order//4
    table=model.weak_law
    assert table.suffix is not None and len(weak)>2*(g.order.bit_length()-1)
    assert table.minimum==len(errors)-22*(22-9-1)
    assert model.loss(table.minimum_mask())==table.minimum
    rng=Random(1171)
    assert model.loss(model.sample_with(table.sample,rng))==table.minimum
    assert model.relative_orbit_sum(Q(1,1000))==1
    antiferro=measured_model(g,sum(1<<j for j in opposed),Q(1,1<<50))
    law=antiferro.weak_law
    assert antiferro.weak==weak and law.counts[0]==comb(22,11) and law.minimum==5500
    draws={antiferro.sample_with(law.sample,rng) for _ in range(12)}
    assert all(antiferro.loss(w)==5500 for w in draws)
    representatives={min((w^v for v in g.linear),key=lambda x:(x.bit_count(),x)) for w in draws}
    assert len(representatives)==12
    assert antiferro.relative_orbit_sum(Q(1,10000))==comb(22,11)
    return g.points,len(weak),1<<len(weak),len(errors),table.minimum,model.slope6,law.counts[0]


def physical():
    rng=Random(38052)
    small=ProjectiveLines(3)
    rows=join_signed_blocks(small,small.syndrome(21),rng)
    counts=Counter(small.syndrome(21^w).bit_count() for w in range(1<<small.points))
    draws=literals=0
    for dec in (False,True):
        t=Q(2,3)
        weights=local_partitions(t,dec)
        exact=2*sum(c*weights[0]**(7-e)*weights[1]**e for e,c in counts.items())
        printed,_=scramble(rows,dec,rng)
        cold=WeakJoinedGenerator.from_printed(printed,t)
        assert cold.relative_partition(Q(1,1000))==exact
        assert direct_loss(printed,cold.minimum_word())==0
        flat=WeakJoinedGenerator(cold.source,1)
        draw=flat.sample_exact(rng)
        assert flat.relative_partition(Q(1,10))==1<<len(draw)
        for generator in (cold,flat):
            word=generator.sample_exact(rng)
            assert set(word)=={abs(v) for row in printed for v in row}
            assert direct_loss(printed,word)>=0
            draws+=1
            literals+=len(printed)
    g=ProjectiveLines(5)
    errors=sum(1<<j for j in [j for j,line in enumerate(g.lines) if 1 in line][:7])
    signs=g.syndrome(rng.getrandbits(g.points))^errors
    rows=join_signed_blocks(g,signs,rng)
    printed,_=scramble(rows,False,rng)
    generator=WeakJoinedGenerator.from_printed(printed)
    model=generator.model
    assert len(model.weak)==1 and max(model.degrees)==7 and model.outside_degree==1
    assert model.weak_law.minimum==7
    assert generator.partition_factors(Q(1,1000))[0]==(2*g.order,1)
    for word in (generator.minimum_word(),generator.sample_exact(rng)):
        assert set(word)=={abs(v) for row in printed for v in row}
        assert direct_loss(printed,word)==49
        literals+=len(printed)
    return draws+1,literals,len(printed),len(word),model.weak_law.minimum


if __name__=="__main__":
    print("corrected rational orbit atoms, levels, tied leaders",all_orbit_atoms(),flush=True)
    print("weak word and unranking checks, switched and enumerated cases",pair_tables(),flush=True)
    print("points, weak sites, assignments, trap loss, optimum, six times price, opposed minima",growing_trap(),flush=True)
    print("full draws, microscopic row scores, renamed rows and variables, port optimum",physical(),flush=True)
