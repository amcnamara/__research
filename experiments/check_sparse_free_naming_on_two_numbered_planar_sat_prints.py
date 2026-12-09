"""Post-pin spin selection and entropy-priced free names on two signed prism prints."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from random import Random

import networkx as nx
import numpy as np

from canceling_unobserved_star_components_in_activity_polynomials import indices
from check_the_entropy_cost_of_free_names_on_observed_sat_pins import C, CUTOFF, MU, NU, fair_bank_price
from few_field_draws_from_numbered_ornamented_sat_stars import NumberedFewFieldSAT
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices


def parity(word,mask):
    return (word&mask).bit_count()%2


def false_mask(word,endpoint):
    return sum((((word>>site)&1)^sign)<<j for j,(site,sign) in enumerate(endpoint))


class SparseFreeNaming:
    """Read bundle incidence and a consistent literal at each chosen independent vertex."""

    def __init__(self,printed,denominator=4):
        if denominator<4:
            raise ValueError('the cubic independent-set guarantee requires a denominator of at least four')
        self.receiver = NumberedFewFieldSAT(printed)
        self.native = self.receiver.native
        self.names = {abs(lit) for row in self.native.printed for lit in row}
        self.reader = ObservedFramePrices.received(self.receiver)
        self.masks = self.reader.bundles
        self.pinned = self.reader.pinned
        self.free = tuple(g for g,mask in enumerate(self.masks) if not (mask&self.pinned))
        self.index = {g:i for i,g in enumerate(self.free)}
        edges, triangles, mixed = Counter(), Counter(), Counter()
        for kind,groups,_,weight in self.reader.tables:
            (edges,mixed,triangles)[kind][groups] += weight
        n = len(self.free)
        fixed = set(range(len(self.masks)))-set(self.free)
        frozen = nx.Graph()
        frozen.add_nodes_from(fixed)
        frozen.add_edges_from(triangles)
        parts = list(nx.connected_components(frozen))
        self.pin_triples = tuple(sum(self.masks[g] for g in p) for p in parts)
        neighbors = nx.Graph()
        neighbors.add_nodes_from(self.free)
        neighbors.add_edges_from(edges)
        total,rem = divmod(sum(mixed.values()),2*n)
        if (rem or not total or len(parts)!=n or len(mixed)!=n or
                any(len(p)!=3 or frozen.subgraph(p).number_of_edges()!=3 for p in parts) or
                any(w!=1 for w in triangles.values()) or any(w!=2*total for w in mixed.values()) or
                any(sum(v in p for _,v in mixed)!=1 for p in parts) or
                any(sum(u==g for u,_ in mixed)!=1 or neighbors.degree(g)>3 or
                    sum(w for pair,w in edges.items() if g in pair)!=3*total for g in self.free)):
            raise ValueError('received free degrees or private triangles differ from the registered layout')
        self.repeats = total
        self.pivots = sum(self.reader.multiplicities)
        self.chosen = {}
        self.neighbors = neighbors
        self.physical = [self.native.mapping[v] for v in self.native.sites]
        viable = set(self.free)
        while len(self.chosen)<(n+denominator-1)//denominator:
            group = min(viable)
            ordered = sorted(indices(self.masks[group]),key=lambda j:abs(self.physical[j]))
            site = next(j for j in ordered if len(self.reader.literal_signs[j])==1)
            sign, = self.reader.literal_signs[site]
            partner = next(j for j in ordered if j!=site)
            self.chosen[group] = site,sign,partner
            viable.difference_update([group,*neighbors[group]])
        assert sum(w for k,g,_,w in self.reader.tables if set(g)&self.chosen.keys())==5*total*len(self.chosen)

    def draw(self,frame,spins,rng):
        word = (frame&self.pinned)|(rng.getrandbits(len(self.native.sites))&~self.pinned)
        for j,g in enumerate(self.free):
            mask = self.masks[g]
            if parity(word,mask)!=((spins>>j)&1):
                word ^= mask&-mask
        return word

    def biased(self,word,chance,rng):
        for site,sign,partner in self.chosen.values():
            fix = rng.randrange(chance.denominator)<chance.numerator
            if fix and ((word>>site)&1)!=sign:
                word ^= (1<<site)|(1<<partner)
        return word

    def condition(self,frame,chance):
        terms = []
        actual = self.reader.prices(frame)
        for kind,groups,ends,weight in self.reader.tables:
            free = groups[:2-kind]
            flags = [sum(sign for _,sign in end)%2 for end in ends]
            touched = [j for j,g in enumerate(free) if g in self.chosen]
            assert len(touched)<=1
            counts = false_mask(frame,ends[1])
            trimmed = counts
            if touched:
                j, = touched
                site,_,_ = self.chosen[groups[j]]
                lane, = (p for p,(s,_) in enumerate(ends[j]) if s==site)
                trimmed &= ~(1<<lane)
            entries = []
            for state in range(1<<len(free)):
                signs = [flags[i]^((state>>i)&1) for i in range(len(free))]
                if kind==2:
                    joint = counts&false_mask(frame,ends[0])
                    uniform = min((joint&32767).bit_count(),(joint>>15).bit_count())
                elif kind==1:
                    uniform = fair_bank_price(30,(counts&32767).bit_count(),(counts>>15).bit_count(),signs[0])
                else:
                    uniform = MU+(3 if signs==[0,0] else -1)*C
                fixed = uniform
                if touched and kind==0:
                    fixed = NU+(-1)**signs[touched[0]]*2*C
                if touched and kind==1:
                    fixed = fair_bank_price(29,(trimmed&32767).bit_count(),(trimmed>>15).bit_count(),signs[0])
                entries.append((weight*uniform,weight*((1-chance)*uniform+chance*fixed)))
            terms.append((tuple(self.index[g] for g in free),entries))
        obj = ConditionalPrices(terms)
        assert obj.low==sum(actual.lower)
        return obj

    def literal(self,word):
        cost,named = self.native.complete(word)
        assert len(named)==len(self.names) and self.names==named.keys()
        observed = sum(all(bool(named[abs(lit)])==(lit<0) for lit in row) for row in self.native.printed)
        assert observed==cost==sum(self.reader.prices(word).actual)
        for j,rail in enumerate(self.physical):
            assert named[abs(rail)]==(1^int(rail<0)^((word>>j)&1))
        return cost,sha256(bytes(named[k] for k in sorted(named))).hexdigest()

    def input_digest(self):
        return sha256(np.asarray(self.native.printed,dtype='<i4').tobytes()).hexdigest()


class ConditionalPrices:
    def __init__(self,terms):
        self.terms = terms
        self.low = sum(min(x[0] for x in entries) for _,entries in terms)
        self.high = sum(max(x[1] for x in entries) for _,entries in terms)

    def at(self,spin):
        out = [0,0]
        for ids,entries in self.terms:
            j = sum(((spin>>g)&1)<<i for i,g in enumerate(ids))
            for k in (0,1):
                out[k] += entries[j][k]
        return tuple(out)


def parity_matched_pins(system,rng):
    word = rng.getrandbits(len(system.native.sites))&system.pinned
    # Enable the exceptional all-false pattern at every mixed contact, with
    # explicitly fixed parity at all other pins as well.
    wanted = {groups[1]:sum(s for _,s in ends[1])%2 for kind,groups,ends,_ in system.reader.tables if kind==1}
    for i,mask in enumerate(system.masks):
        if mask&system.pinned and parity(word,mask)!=wanted.get(i,i%2):
            word ^= mask&-mask
    return word


def check_frame(system,frame):
    prices = system.condition(frame,F(1))
    scores = [prices.at(spin) for spin in range(1<<len(system.free))]
    for spin, pair in enumerate(scores):
        word = system.draw(frame,spin,Random(5817+spin))
        assert pair[0]==sum(system.reader.prices(word).conditional)
    assert prices.low<=min(a for a,b in scores) and prices.high>=max(b for a,b in scores)
    # A single global policy may have read every pin before it reports a spin.
    tied = [s for s,pair in enumerate(scores) if pair[1]==max(b for _,b in scores)]
    return tied[frame%len(tied)],scores


def incidence_controls(system,frame,word):
    rng = Random(9113)
    stats = [0,0,0]
    old = system.condition(frame,F(1,8))
    score = sum(system.reader.prices(word).actual)
    for mask in system.pin_triples:
        replacement = parity_matched_pins(system,rng)
        changed = (frame&~mask)|(replacement&mask)
        assert all(parity(frame^changed,m)==0 for m in system.masks)
        prices = system.condition(changed,F(1,8))
        assert max(abs(prices.low-old.low),abs(prices.high-old.high))<=30*system.repeats+45
        stats[0] += 1
    for g in system.free:
        mask = system.masks[g]
        other = system.draw(0,0,rng)&mask
        moved = word^other
        assert parity(moved^word,mask)==0
        assert abs(sum(system.reader.prices(moved).actual)-score)<=75*system.repeats
        stats[1] += 1
        for site in indices(mask):
            assert abs(sum(system.reader.prices(word^(1<<site)).actual)-score)<=5*system.repeats
            stats[2] += 1
    return stats


def after_free_tape(system,frame,spin,threshold):
    rng = Random(62051)
    for j in range(2000):
        old = system.draw(frame,spin,rng)
        chosen = old
        for site,sign,_ in system.chosen.values():
            if (chosen>>site)&1!=sign:
                chosen ^= 1<<site
        if chosen==old:
            continue
        first = sum(system.reader.prices(old).actual)
        last = sum(system.reader.prices(chosen).actual)
        if last<threshold<=first:
            break
    else:
        raise AssertionError('no post-naming choice crossed the fixed cutoff')
    # On this tape each candidate adjusts just the last bit of each selected
    # bundle to produce its predeclared parity.
    points = [(g,v[0]) for g,v in system.chosen.items()]
    menu = {}
    for k in range(1<<len(points)):
        word = old
        for i,(_,site) in enumerate(points):
            word ^= ((k>>i)&1)<<site
        s = sum(parity(word,system.masks[g])<<i for i,g in enumerate(system.free))
        menu[s] = sum(system.reader.prices(word).actual)
    assert len(menu)==1<<len(points) and menu[spin]==first
    assert any(parity(old^chosen,system.masks[g]) for g in system.chosen)
    assert [system.literal(w)[0] for w in (old,chosen)]==[first,last]
    print('Selected parity after viewing the free tape, draw, four candidate spin costs, returned change',
          j+1,sorted(menu.items()),first,last,flush=True)


def physical_case(decorated):
    case = independent_set_print(nx.circular_ladder_graph(3),decorated,seed=32471+decorated)
    system = SparseFreeNaming(case.native.printed)
    del case
    assert system.repeats==43 and system.pivots==921 and len(system.chosen)==2
    threshold = CUTOFF*system.pivots
    rng = Random(90583)
    for i in range(500):
        frame = parity_matched_pins(system,rng)
        prices = system.condition(frame,F(1))
        if prices.low>threshold>prices.high:
            break
    else:
        raise AssertionError('the fixed seed stream did not find a separated physical frame')
    spin,scores = check_frame(system,frame)
    prices_soft = system.condition(frame,F(1,8))
    assert all(prices_soft.at(s)[1]==(7*p[0]+p[1])/8 for s,p in enumerate(scores))
    # Force two adjacent exceptional contacts while keeping every pinned parity.
    adjacent = next(iter(system.neighbors.edges()))
    exceptional = frame
    for kind,g,ends,_ in system.reader.tables:
        if kind==1 and g[0] in adjacent:
            for site,sign in ends[1]:
                exceptional = (exceptional&~(1<<site))|((1^sign)<<site)
    assert all(parity(frame^exceptional,m)==0 for m in system.masks)
    second_spin,_ = check_frame(system,exceptional)
    assert second_spin!=spin
    aligned = system.reader.section(frame,adjust_pins=True)
    assert all(parity(frame^aligned,m)==0 for m in system.masks)
    for j in range(2000):
        word = system.draw(frame,spin,rng)
        tilted = system.biased(word,F(1,8),rng)
        if word==tilted:
            continue
        original = sum(system.reader.prices(word).actual)
        changed = sum(system.reader.prices(tilted).actual)
        if changed<threshold<=original:
            break
    else:
        raise AssertionError('no crossing found along the fixed fair tape')
    assert (word^tilted)&system.pinned==0 and all(parity(word^tilted,m)==0 for m in system.masks)
    assert all(parity(word^tilted,m)==0 for m in system.native.rows)
    same_free = (word&~system.pinned)|aligned
    assert all(parity(word^same_free,m)==0 for m in system.masks)
    named = [system.literal(x) for x in (word,tilted,same_free)]
    assert [x[0] for x in named]==([2668,2539,1161] if decorated else [2724,2509,1376])
    changed_sites = tuple(sorted(abs(system.physical[s]) for s in indices(word^tilted)))
    assert set(indices(word^tilted))<= {i for site,_,partner in system.chosen.values() for i in (site,partner)}
    costs = incidence_controls(system,frame,word)
    print('SHA256 of signed little-endian int32 triples, changed physical names, sensitivity checks',
          system.input_digest(),changed_sites,costs,flush=True)
    print('Original signed prism, pivots, native clauses, tested pin frames, coupled soft draw',
          decorated,system.pivots,len(system.native.printed),i+1,j+1,flush=True)
    print('All 64 spin pairs at original and exceptional pins; envelopes; adverse spins; cutoff',
          float(prices.low),float(prices.high),spin,second_spin,float(threshold),flush=True)
    print('Coupled word, same-spin tilt, same-free aligned pins; name-complete costs and digests',named,flush=True)
    after_free_tape(system,frame,spin,threshold)
    rng = Random(60603)
    for t in range(2000):
        shared = parity_matched_pins(system,rng)
        soft = system.condition(shared,F(1,8))
        if soft.low>threshold>soft.high:
            break
    else:
        raise AssertionError('no simultaneous soft-bias frame on this signed sequence')
    exact = [soft.at(s) for s in range(1<<len(system.free))]
    assert all(a>threshold>b for a,b in exact)
    print('One pin word, honest minimum and soft maximum over every coherent spin, sample index',
          float(min(a for a,b in exact)),float(max(b for a,b in exact)),t+1,flush=True)


def short_worst_case(decorated):
    case = independent_set_print(nx.circular_ladder_graph(3),decorated,repeats=3,seed=17833+decorated)
    system = SparseFreeNaming(case.native.printed)
    frame = parity_matched_pins(system,Random(17032))
    aligned = system.reader.section(frame,adjust_pins=True)
    hostile = aligned^system.pinned
    assert all(parity(hostile^aligned,m)==0 for m in system.masks)
    word = system.reader.section(system.draw(hostile,43,Random(1857)))
    safe = (word&~system.pinned)|aligned
    assert all(parity(word^safe,m)==0 for m in system.native.rows)
    frozen = system.reader.prices(word).actual[2]
    hard, easy = [system.literal(x)[0] for x in (word,safe)]
    assert hard==frozen>=39*len(system.free) and easy==0
    assert hard>=CUTOFF*system.pivots
    print('Antipodal equal-parity short pin frames, minimum costs and budget',
          decorated,system.pivots,len(system.native.printed),hard,easy,float(CUTOFF*system.pivots),flush=True)


if __name__=='__main__':
    physical_case(False)
    physical_case(True)
    short_worst_case(False)
    short_worst_case(True)
