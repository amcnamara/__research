"""Compare recovered exact-one services with five-by-five matchings on two actual signed files."""

from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import prod
from random import Random

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from disjoint_name_pairs_at_the_original_planar_sat_floor import physical_port_equations
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from measuring_supported_affine_codes_on_planar_sat_ornaments import physical_spin_check
from perfect_matchings_in_received_exact_one_prism_ports import CountPermanent, EmptyShore, ReceivedMatchingReference, exact_permanent
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from two_unmeasured_sat_names_in_a_parsimonious_prism import ComparedPrismReference

ROWS=("012","013","234","034","124")


def five_graph():
    return nx.Graph((i,5+int(j)) for i,row in enumerate(ROWS) for j in row)


def logical_ports(prism, graph, *, relay=None, both=False, reverse=None):
    edges=list(prism.edges())
    shore=nx.bipartite.color(prism)
    def active(j):
        return len(prism)+12*j+(0 if shore[edges[j][0]] else 5)
    endpoints={}
    for v in sorted(graph):
        neighbors=sorted(graph[v])
        if both:
            matched=(v+5)%10
            neighbors.remove(matched)
            neighbors.append(matched)
        for j,neighbor in enumerate(neighbors):
            endpoints[v,neighbor]=active(v)+(5,6,3)[j]
    checks=[]
    for v,u in sorted(tuple(sorted(e)) for e in graph.edges()):
        a,b=endpoints[v,u],endpoints[u,v]
        if relay==(v,u):
            t=active(len(graph))
            checks.extend(((a,t+3,0),(b,t+4,0)))
        else:
            checks.append((a,b,int(reverse==(v,u) or isinstance(reverse,set) and (v,u) in reverse)))
    taps={e:endpoints[e] for e in sorted(tuple(sorted(x)) for x in graph.edges())}
    return checks,taps


def observed_ports(prism,graph,case,**options):
    checks,taps=logical_ports(prism,graph,**options)
    return physical_port_equations(case,checks),{e:physical_spin_check(case,(v,),0) for e,v in taps.items()}


def setup(decorated):
    prism=nx.circular_ladder_graph(4)
    rich,_=triangle_rich_cubic(prism)
    case=independent_set_print(rich,decorated,repeats=1,seed=64318+decorated)
    reader=NumberedCyclicSAT(case.native.printed)
    pins=physical_pins(case,case.frame(0,Random(75014)))
    R=2*len(rich)+31
    return prism,case,reader,pins,R


def read_taps(taps,word):
    return frozenset(edge for edge,(sites,rhs) in taps.items() if (sum(word[v] for v in sites)+rhs)%2)


def expected_matchings():
    return {frozenset((i,5+j) for i,j in enumerate(p)) for p in permutations(range(5))
            if all(str(j) in ROWS[i] for i,j in enumerate(p))}


def projected_census(shore):
    assert len(shore.components)==1
    c,=shore.components
    census=Counter()
    for perm in permutations(c.right):
        if all(c.ports[u,v] for u,v in zip(c.left,perm)):
            choices=[c.ports[u,v] for u,v in zip(c.left,perm)]
            assert all(len(e)==1 for e in choices)
            selected=frozenset(e[0][0] for e in choices)
            census[selected]=shore.constant*prod(e[0][1] for e in choices)
    return census


def checked_sample(reader,case,pins,obs,model,rng,backend=None):
    logical=model.logical_draw(rng,permanent_fpras=backend)
    named=model.fiber.lift(logical,rng)
    short,word=reader.native.complete(named)
    assert literal_loss(case.native.printed,word,set(word))==short
    assert all(word[v]==b for v,b in pins.items())
    assert all(sum(word[v] for v in names)%2==b for names,b in obs)
    return logical,word,short


def received(decorated):
    prism,case,reader,pins,R=setup(decorated)
    q=grid_weight(COLD_CELL)**R
    matches=expected_matchings()
    frequencies=Counter(e for picked in matches for e in picked)
    assert len(matches)==13 and sorted(frequencies.values())==[4]*10+[5]*5
    assert frequencies[(0,5)]==4
    words=[]
    for options,expected in [({},[117]),({"relay":(0,5)},[66]),({"both":True},[117,3**12])]:
        obs,taps=observed_ports(prism,five_graph(),case,**options)
        model=ReceivedMatchingReference(reader,pins,obs,weight=q)
        count=CountPermanent(None,model.law.N,Fraction(1,100),None)
        weights=[s.mass(count) for s in model.shores]
        assert sorted(weights)==expected
        old=ComparedPrismReference(reader,pins,obs,weight=q)
        assert old.g==sum(weights) and old.minima.weights.count(0)==2-len(weights)
        active,=tuple(s for s in model.shores if s.components)
        assert nx.is_isomorphic(nx.Graph(active.graph),five_graph())
        census=projected_census(active)
        assert sum(census.values())==weights[model.shores.index(active)] and len(census)==13
        if "relay" not in options:
            assert set(census.values())=={9}
            numerators=Counter(e for match in census for e in match)
            assert sorted(numerators.values())==[4]*10+[5]*5
        else:
            assert sorted(census.values())==[3]*4+[6]*9
        logical,word,short=checked_sample(reader,case,pins,obs,model,Random(33254+len(words)))
        picked=read_taps(taps,word)
        assert picked in matches and model.law.energy(logical)==model.law.floor
        if len(words)<2:
            words.append(word)
        print("signed format, relay/second shore, named observations, ground shore counts, lane exponent,"
              " width incumbent, emitted matching and short literal cost",decorated,options,len(obs),
              list(map(int,weights)),model.fiber.lift_count.bit_length()-1,
              [s.width for s in old.minima.shores],sorted(picked),short,flush=True)

    P,sites,rows,losses=checked_repeated_words(reader.native,reader.fibers.pinned,R,words)
    assert P==(7*R//2)*model.law.N+3*model.law.N+(R%2)*model.law.N//2
    print("registered physical words, format, repetition, pivots, named sites, original clauses, actual costs",
          decorated,R,P,sites,rows,losses,flush=True)

    # A single flipped port incidence violates the global even endpoint count on the active shore.
    obs,_=observed_ports(prism,five_graph(),case,reverse=(0,5))
    try:
        ReceivedMatchingReference(reader,pins,obs,weight=q)
    except ValueError as error:
        assert "disagree" in str(error) or isinstance(error,EmptyShore)
    else:
        raise AssertionError("an incompatible signed port was accepted")

    graph=nx.petersen_graph()
    obs,_=observed_ports(prism,graph,case)
    try:
        ReceivedMatchingReference(reader,pins,obs,weight=q)
    except ValueError as error:
        assert "nonbipartite" in str(error)
    else:
        raise AssertionError("the odd row graph escaped recognition")
    old=ComparedPrismReference(reader,pins,obs,weight=q)
    assert sorted(old.minima.weights)==[0,6*9]
    print("Petersen exact alternative, original floor and actual multiplicity",decorated,old.floor,old.g,flush=True)




class SelectGroundShore(Random):
    """Supply two legal random integers for the arm and sector, then draw all completions normally."""
    def __init__(self, masses, chosen):
        super().__init__(13028+chosen)
        self.wanted=iter((0,int(sum(masses[:chosen]))))

    def randrange(self,stop):
        pick=next(self.wanted,None)
        if pick is None:
            return super().randrange(stop)
        assert 0<=pick<stop
        return pick


def close_all_free_names(prism,case):
    from conditioned_cyclic_planar_sat_spin_words import edge_options
    obs,_=observed_ports(prism,five_graph(),case)
    complete=list(obs)
    def pin(site,value):
        names,target=physical_spin_check(case,(site,),value)
        complete.extend(((names[j],names[j+1]),target if j==0 else 0) for j in range(0,30,2))
    color=nx.bipartite.color(prism)
    for v in prism:
        pin(v,color[v])
    for j,(u,v) in enumerate(prism.edges()):
        words=edge_options(0,color[u],color[v],(0,)*12)[1][0]
        start=len(prism)+12*j
        if j>=10:
            for position in range(12):
                pin(start+position,words[0]>>position&1)
        else:
            active=0 if color[u] else 5
            used={active+p for p in (3,5,6)}
            remaining=[]
            for position in range(12):
                if position not in used:
                    digits={word>>position&1 for word in words}
                    if len(digits)==1:
                        pin(start+position,digits.pop())
                    else:
                        remaining.append(position)
            a,b=remaining
            targets={(word>>a^word>>b)&1 for word in words}
            assert len(targets)==1
            complete.extend(physical_port_equations(case,[(start+a,start+b,targets.pop())]))
    assert len(complete)==2280 and len({v for s,_ in complete for v in s})==4560
    return tuple(complete)


def both_and_short(decorated):
    prism,case,reader,pins,R=setup(decorated)
    obs,taps=observed_ports(prism,five_graph(),case,both=True)
    q=grid_weight(COLD_CELL)**R
    model=ReceivedMatchingReference(reader,pins,obs,weight=q)
    count=CountPermanent(None,model.law.N,Fraction(1,10000),None)
    weights=[s.mass(count) for s in model.shores]
    g=sum(weights)
    assert min(weights)/(g+model.fiber.logical_count*q)>Fraction(1,10000)
    assert min(weights)/g==Fraction(13,59062)
    words=[]
    for index,shore in enumerate(model.shores):
        rng=SelectGroundShore(weights,index)
        x=model.logical_draw(rng,epsilon=Fraction(1,10000))
        assert x&((1<<model.law.n)-1)==shore.old and model.law.energy(x)==model.law.floor
        named=model.fiber.lift(x,rng)
        base,word=reader.native.complete(named)
        assert all(word[v]==b for v,b in pins.items())
        assert all(sum(word[v] for v in s)%2==b for s,b in obs)
        assert literal_loss(case.native.printed,word,set(word))==base
        assert read_taps(taps,word) in expected_matchings()
        words.append(word)
    p,_,rows,losses=checked_repeated_words(reader.native,reader.fibers.pinned,R,words)
    print("both prescribed shore outcomes, exact small-shore mass, registered native losses and rows",
          decorated,list(map(int,weights)),Fraction(13,59062),losses,rows,flush=True)

    # Fully parsed short original at its actual, automatically read temperature and repetition.
    obs=close_all_free_names(prism,case)
    direct=ReceivedMatchingReference(reader,pins,obs)
    shore,=direct.shores
    assert direct.ref.repeats==1 and direct.fiber.logical_count==1<<25 and shore.mass(count)==13
    assert direct.fiber.lift_count==1<<2255
    attempts=0
    original=direct.fiber.uniform_logical
    def observed_attempt(rng):
        nonlocal attempts
        attempts+=1
        return original(rng)
    direct.fiber.uniform_logical=observed_attempt
    x,word,cost=checked_sample(reader,case,pins,obs,direct,Random(20405+decorated))
    gap=direct.law.energy(x)-direct.law.floor
    print("unboosted complete received file, signed layout, pivots and printed rows, raw pairs,"
          " clean mass, uniform proposals, sampled gap and literal score",decorated,len(reader.native.rows),
          len(case.native.printed),len(obs),13,attempts,gap,cost,flush=True)

    # Change the presentation of the same equations and include a redundant observation.
    plain,_=observed_ports(prism,five_graph(),case)
    mixed=tuple((tuple(sorted(set(s)^set(t))),a^b)
                for (s,a),(t,b) in zip(plain[1:],plain))+(plain[0],plain[-1])
    other=ReceivedMatchingReference(reader,pins,mixed,weight=q)
    assert [s.mass(count) for s in other.shores]==[117]
    assert other.fiber.logical_count==1<<137 and other.fiber.lift_count==1<<3973

    # Mismatched edge signs can leave a positive fiber outside the matching recognition promise.
    bad,_=observed_ports(prism,five_graph(),case,reverse={(0,5),(1,5)})
    try:
        ReceivedMatchingReference(reader,pins,bad,weight=q)
    except ValueError as error:
        assert "disagree" in str(error)
    else:
        raise AssertionError("incompatible service gauges were silently retained")
    comparison=ComparedPrismReference(reader,pins,bad,weight=q)
    assert comparison.g>0
    print("equivalent mixed raw basis rank, rejected two-edge signing with true floor mass",
          decorated,len(other.fiber.logical),comparison.g,flush=True)


if __name__=="__main__":
    for decorated in (False,True):
        received(decorated)
        both_and_short(decorated)
