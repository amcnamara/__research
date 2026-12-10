"""Enumerate the actual 25-bit thermal sector and lift a positive-gap atom on both short prints."""

from collections import Counter
from fractions import Fraction
from itertools import permutations,product
from math import prod
from random import Random

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_disjoint_name_measurements_on_the_original_sat_prism import original_bits
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import local_prices
from check_perfect_matchings_from_received_prism_ports import (
    close_all_free_names, expected_matchings, five_graph, observed_ports, read_taps, setup,
)
from named_parities_on_observed_planar_sat_fibers import impose
from perfect_matchings_in_received_exact_one_prism_ports import CountPermanent,ReceivedMatchingReference


def literal_expressions(fiber):
    echelon={p:(mask^(1<<p),rhs) for p,mask,rhs in fiber.logical}
    exps=[]
    for j in range(fiber.logical_size):
        if j in echelon:
            mask,expression=echelon[j]
            while mask:
                low=mask&-mask
                expression^=exps[low.bit_length()-1]
                mask^=low
        else:
            expression=1<<(j+1)
        assert (expression>>1).bit_count()<=1
        exps.append(expression)
    return exps


def histogram(model):
    law=model.law
    exps=literal_expressions(model.fiber)
    assert all(v<2 for v in exps[:law.n])
    by_edge=[exps[law.n+12*j:law.n+12*(j+1)] for j in range(len(law.ends))]
    incidence=Counter(r for edge in by_edge for r in {v>>1 for v in edge if v>=2})
    shared=sorted(r for r,d in incidence.items() if d==2)
    assert len(shared)==15 and Counter(incidence.values())=={1:10,2:15}
    exponent=26
    factors=[]
    for (u,v),row in zip(law.ends,by_edge,strict=True):
        prices=local_prices(0,exps[u],exps[v])
        variables={e>>1 for e in row if e>=2}
        active=tuple(sorted(variables.intersection(shared)))
        private=tuple(variables.difference(shared))
        table={}
        for values in product((0,1),repeat=len(active)):
            term=0
            for interior in product((0,1),repeat=len(private)):
                assignment={0:0,**dict(zip(active+private,values+interior))}
                w=sum(((e&1)^assignment[e>>1])<<i for i,e in enumerate(row))
                term+=1<<(exponent*(prices[w]+5))
            table[sum(d<<i for i,d in enumerate(values))]=term
        factors.append((tuple(shared.index(z) for z in active),table))
    packed=0
    for x in range(1<<len(shared)):
        packed+=prod(tab[sum((x>>j&1)<<i for i,j in enumerate(ids))] for ids,tab in factors)
    levels={}
    mask=(1<<exponent)-1
    for gap in range((packed.bit_length()+exponent-1)//exponent):
        value=packed>>(gap*exponent)&mask
        if value:
            levels[gap]=value
    assert levels[0]==13 and sum(levels.values())==1<<25
    return levels


class ConditionalTail(Random):
    def __init__(self, bound, size, ground, hot):
        super().__init__(82451)
        self.bound,self.size=bound,size
        self.states=iter((ground,hot))
        self.selected=0

    def randrange(self,stop):
        if stop==self.bound:
            self.selected+=1
            return stop-1
        return 0

    def getrandbits(self,n):
        if n==self.size:
            return next(self.states)
        return super().getrandbits(n)


class SelectedMatching(Random):
    def __init__(self,tickets,seed):
        super().__init__(seed)
        self.tickets=iter(tickets)

    def randrange(self,n):
        ticket=next(self.tickets)
        assert 0<=ticket<n
        return ticket


def named_census(prism,case,reader,pins,R):
    from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
    from included_rows_at_one_common_sat_temperature import grid_weight
    for relay in (None,(0,5)):
        obs,taps=observed_ports(prism,five_graph(),case,relay=relay)
        model=ReceivedMatchingReference(reader,pins,obs,weight=grid_weight(COLD_CELL)**R)
        shore,=model.shores
        c,=shore.components
        assert not shore.independent
        masses={}
        for perm in permutations(c.right):
            if not all(c.ports[u,v] for u,v in zip(c.left,perm)):
                continue
            count=CountPermanent(None,model.law.N,Fraction(1,10000),None)
            available=c.right[:]
            matrix=c.matrix
            tickets=[]
            mass=shore.constant
            for u,v in zip(c.left,perm):
                at=available.index(v)
                minors=[tuple(row[:j]+row[j+1:] for row in matrix[1:]) for j in range(len(available))]
                tickets.extend((sum(w*count(minors[j]) for j,w in enumerate(matrix[0][:at]) if w),0))
                mass*=c.ports[u,v][0][1]
                matrix=minors[at]
                available.pop(at)
            tape=SelectedMatching(tickets,600+len(masses))
            logical=shore.draw(count,tape)
            assert next(tape.tickets,None) is None
            word=original_bits(reader,model.fiber.lift(logical,tape))
            assert all(word[v]==b for v,b in pins.items())
            assert all(sum(word[v] for v in names)%2==b for names,b in obs)
            chosen=read_taps(taps,word)
            assert chosen not in masses
            masses[chosen]=mass
        assert set(masses)==expected_matchings()
        assert all(m==(9 if relay is None else 3 if relay in picked else 6) for picked,m in masses.items())
        print("all thirteen recovered port choices decoded separately on original names, relay and total",
              relay,int(sum(masses.values())),flush=True)


def run(decorated):
    prism,case,reader,pins,R=setup(decorated)
    named_census(prism,case,reader,pins,R)
    obs=close_all_free_names(prism,case)
    model=ReceivedMatchingReference(reader,pins,obs)
    h=histogram(model)
    q=model.law.q
    z=sum(mult*q**gap for gap,mult in h.items())
    envelope=model.fiber.logical_count*q
    assert z>13 and (z-13)/z<1 and q==model.ref.weight
    count=CountPermanent(None,model.law.N,Fraction(1,100),None)
    ground=model.shores[0].draw(count,Random(12802))
    candidates={impose(ground^1<<j,model.fiber.logical) for j in range(model.law.N)}
    gap,hot=min((model.law.energy(w)-model.law.floor,w) for w in candidates if model.law.energy(w)>model.law.floor)
    assert h[gap]>0
    tape=ConditionalTail(13*envelope.denominator+envelope.numerator,model.law.N,ground,hot)
    named=model.draw(tape)
    assert tape.selected==2
    spin=sum((((named&model.ref.bundles[v]).bit_count()%2)^model.ref.gauge[v])<<i for i,v in enumerate(model.ref.nodes))
    assert spin==hot
    short,word=reader.native.complete(named)
    assert all(word[v]==b for v,b in pins.items())
    assert all(sum(word[v] for v in s)%2==b for s,b in obs)
    assert literal_loss(case.native.printed,word,set(word))==short
    print("layout, entire logical histogram, positive-gap probability, true mean race attempts,"
          " controlled positive gap, cost, actual literal rows",decorated,sorted(h.items()),float(1-13/z),
          float((13+envelope)/z),gap,short,len(case.native.printed),flush=True)


if __name__=="__main__":
    run(False)
    run(True)
