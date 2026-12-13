"""Independent matching checks via forced tap minors and two half-interior censuses."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod
from random import Random
import sys

import networkx as nx

from check_signed_continuations_on_numbered_prism_ports import (
    COLD_CELL, PairedBundles, bits, checked_repeated_words, grid_weight, local_prices,
    parity, received_bundles, signed_price, stream_digest,
)
from check_signed_two_use_matchings_on_both_prism_shores import setup, two_shore_input
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore, FillTable
from signed_prism_ports_as_general_perfect_matchings import GeneralMatchingReference, PortGraph


@cache
def small_fills(a,b):
    prices = local_prices(0,a,b)
    m = min(prices)
    assert m == -5+a*b
    return [(word,p-m) for word,p in enumerate(prices) if p <= m+1]


def signed_counts(ref,system,tap):
    """Count the first two levels before the last observed XOR. Includes all old words."""
    n = len(ref.old)
    u,v = tap
    bit = system.owner[u]
    assert bit == system.owner[v]
    assert system.rows[bit] == system.term[u]^system.term[v]
    rows = (*system.checks,(1<<bit,system.shifts[bit]))
    target = sum(b << j for j,(_,b) in enumerate(rows))
    def tag(x):
        return sum(((x & mask).bit_count()%2) << j for j,(mask,_) in enumerate(rows))
    @cache
    def choices(i,a,b):
        return [(w << (n+12*i),gap,tag(w << (n+12*i))) for w,gap in small_fills(a,b)]

    def half(old,idx,limit):
        bag = {(0,0):(1,0)}
        for j in idx:
            a,b = ref.ends[j]
            options = choices(j,old>>a&1,old>>b&1)
            result = {}
            for (previous,state),(mass,sample) in bag.items():
                for w,gap,label in options:
                    if previous+gap <= limit:
                        key = (previous+gap,state ^ label)
                        result[key] = (result.get(key,(0,0))[0]+mass,sample | w)
            bag = result
        return bag
    total, examples = Counter(),{}
    for x in range(1<<n):
        base = n//2 - x.bit_count()+sum((x >> a & 1)*(x >> b & 1) for a,b in ref.ends)
        assert base >= 0
        if base > 1:
            continue
        left,right = [half(x, range(i,len(ref.ends),2),1-base) for i in (0,1)]
        for (dep,y),(lc,lw) in left.items():
            for inc in range(2-dep-base):
                for value in (0,1):
                    need = y ^ target ^ tag(x) ^ (value << (len(rows)-1))
                    if (inc,need) in right:
                        rc,rw = right[inc,need]
                        key = (base+dep+inc,value,x)
                        total[key] += lc*rc
                        examples[key] = x | lw | rw
    for (gap,t,x),spin in examples.items():
        assert ref.spins.energy(spin) == ref.spins.floor + gap
        assert system.character(system.section(spin),tap) == t
    return total,examples


def deletion(graph, take=(), avoid=()):
    """Delete both endpoints of each forced edge; prune forbidden edges before recursion."""
    ids = {v:i for i,v in enumerate(graph)}
    adj = [sum(1<<ids[v] for v in graph[u]) for u in graph]
    live = (1<<len(graph))-1
    for u,v in avoid:
        adj[ids[u]] &= ~(1<<ids[v])
        adj[ids[v]] &= ~(1<<ids[u])
    for u,v in take:
        i,j = ids[u],ids[v]
        if not (live>>i&1 and live>>j&1 and adj[i]>>j&1):
            return 0
        live ^= (1<<i) | (1<<j)

    @cache
    def recur(active):
        if not active:
            return 1
        if active.bit_count() % 2:
            return 0
        # Eliminate a fixed numeric label; neither mating order nor a list of mates is supplied.
        i = (active & -active).bit_length()-1
        left = active ^ (1 << i)
        return sum(recur(left^(1 << j)) for j in bits(left & adj[i]))
    return recur(live)


def solve_taps(pins,ports):
    take,avoid = [],[]
    for root,value in pins.items():
        u,v,empty = ports.taps[root]
        (take if value^empty else avoid).append((u,v))
    return deletion(ports.graph,take,avoid)


def measured(dec,data=None):
    prism,case,reader,pins,repeats = data or setup(dec)
    weight = grid_weight(COLD_CELL)**repeats
    ref = reader.condition(reader.read_pins(pins),weight)
    bundles = received_bundles(reader.native,ref)
    print("file",dec,len(case.native.printed),stream_digest(case.native.printed),flush=True)
    printed = []
    for flip,join in ((False,0),(True,0),(False,5)):
        obs,query = two_shore_input(prism,case,flip,join=join)
        system = PairedBundles(bundles,obs)
        total,examples = signed_counts(ref,system,query)
        cells = [[sum(c for (h,y,_),c in total.items() if (h,y)==(g,b)) for b in (0,1)]
                 for g in (0,1)]
        print("sign, join, names, rank, lift exponent, ground and +1 XOR cells",flip,join,query,
              len(system.checks),system.dimension,cells,flush=True)
        assert cells == ([[594,396],[36684,24831]] if join else
                         [[72,0],[4788,198]] if flip else [[36,117],[2799,7596]])
        for val in (None,0,1):
            extended = obs if val is None else obs+((query,val),)
            expected = Counter()
            for (gap,y,x),c in total.items():
                if not gap and val in (None,y):
                    expected[x] += c
            try:
                model = GeneralMatchingReference(reader,pins,extended,weight=weight)
            except EmptyShore:
                assert not expected and val == 1 and flip
                assert cells[1][1] > 0
                x = next(w for (h,b,_),w in examples.items() if h == b == 1)
                rare = PairedBundles(bundles,extended)
                assert rare.dimension == system.dimension and len(rare.checks) == len(system.checks)+1
                word = rare.lift(rare.section(x),Random(19217))
                cost,w = signed_price(reader,case,pins,extended,pins|word)
                print("positive first-excitation word",cost,flush=True)
                printed.append(w)
                continue
            found = {sh.old:sh.constant*deletion(sh.graph) for sh in model.shores}
            assert expected == found and all(sh.constant == 9 for sh in model.shores)
            if join and val is None:
                calls = []
                def adversary(g,eta,delta,rng):
                    z = deletion(g)
                    assert z > 0
                    calls.append((len(g),eta,delta))
                    return z*(1+(-1)**len(calls)*eta)
                rng = Random(72821)
                y = model.logical_draw(rng,estimate=adversary,epsilon=F(1,8))
                assert ref.spins.energy(y) == ref.spins.floor
                assert system.section(y) is not None
                size = sum(len(sh.graph) for sh in model.shores)
                assert len(calls) <= size**2//2+2
                assert all(eta == F(1,512*(size+1)) and failure == F(1,512*(size+1)**2)
                           for _,eta,failure in calls)
                named = model.fiber.lift(y,rng)
                cost,w = reader.native.complete(named)
                physical = {abs(reader.native.mapping[v]):w[abs(reader.native.mapping[v])] for v in reader.native.sites}
                assert signed_price(reader,case,pins,extended,physical) == (cost,w)
                print("ordered shore counts, marked bit, cost, adaptive calls",found,w[query[0]] ^ w[query[1]],
                      cost,len(calls),flush=True)
                printed.append(w)
    assert len(printed) == 2
    summary = checked_repeated_words(reader.native,reader.fibers.pinned,repeats,printed)
    assert summary[-1] == ((498142,492112) if dec else (505730,501375))
    print("registered",summary,flush=True)


class CliqueClosure(PortGraph):
    """Diagnostic only. A clique instead of the final dangling parity chain."""

    def finish(self):
        self.replacing = True
        super().finish()

    def parity_slots(self,arity,target):
        if not getattr(self,"replacing",False):
            return super().parity_slots(arity,target)
        assert arity == 5
        slots = [self.vertex() for _ in range(arity+((arity&1)^target))]
        self.graph.add_edges_from((u,v) for u in slots for v in slots if u<v)
        return slots[:arity]


def fixture(reverse,copies,kind=PortGraph):
    # Two shared ports at the first two rows. Row 3 reverses c and carries
    # one loose choice. The fourth row has a private vacancy.
    p = kind()
    for roots,offset,private in [('abc',0,False),('abd',reverse,False),('cef',1,False),('dg',0,True)]:
        entries = {tuple(int(i==j)^((offset>>j)&1) for j in range(len(roots))):[i]
                   for i in range(3 if private else len(roots))}
        p.add_row(FillTable(tuple(roots),entries))
    p.add_parity(tuple('eghij'),1)
    for _ in range(copies):
        p.add_factor('g',1,2)
    p.add_factor('g',0,3)
    p.add_factor('h',0,2)
    p.add_factor('f',1,3)
    p.finish()
    return p


def tiny():
    counts = Counter()
    for reverse,copies in product(range(2),(0,1,4)):
        p = fixture(reverse,copies)
        target = {}
        for word in product((0,1),repeat=10):
            a,b,c,d,e,f,g,h,i,j = word
            if a+b+c != 1 or (a^reverse)+b+d != 1 or (1-c)+e+f != 1 or d+g > 1:
                continue
            if e^g^h^i^j != 1:
                continue
            target[word] = (2**copies if g else 3)*(1 if h else 2)*(3 if f else 1)
        if copies == 1:
            q = fixture(reverse,copies,CliqueClosure)
            wrong = {}
            for w,mass in target.items():
                used = sum(w[k] for k in (5,7,8,9)) + 1 - w[3] - w[6]
                leftover = 5 + (1 ^ q.required) - used
                assert leftover % 2 == 0
                wrong[w] = mass * prod(range(1,leftover,2))
                assert solve_taps(dict(zip("abcdefghij",w)),q) == wrong[w]
            assert deletion(q.graph) == sum(wrong.values())
            tv = sum(abs(F(m,sum(target.values()))-F(wrong[w],sum(wrong.values())))
                     for w,m in target.items())/2
            assert tv > F(1,4)
            print("clique alternative total and TV",reverse,sum(wrong.values()),tv)
        assert nx.number_of_selfloops(p.graph) == 0 and not p.graph.is_multigraph()
        if not reverse:
            assert p.graph.has_edge(0,1) and p.taps['a'][1] != p.taps['b'][1]
        cumulative = Counter()
        for w,m in target.items():
            for prefix in range(len(w)+1):
                cumulative[w[:prefix]] += m
        for prefix in cumulative:
            assert solve_taps(dict(zip('abcdefghij',prefix)),p) == cumulative[prefix]
            counts['live'] += 1
            if len(prefix) < 10:
                for bit in (0,1):
                    pin = prefix+(bit,)
                    if pin not in cumulative:
                        assert solve_taps(dict(zip('abcdefghij',pin)),p) == 0
                        counts['dead'] += 1
        print("parallel test",reverse,copies,len(p.graph),len(target),sum(target.values()),flush=True)
    assert counts == {"live":468,"dead":210}
    print("live and empty tap-prefix minors",counts)
    # The input is a repeated list of constant factors. It does not spell out 2**copies.
    for reverse in range(2):
        small,large = (fixture(reverse,k) for k in (1,101))
        assert len(large.graph)-len(small.graph) == 600


def four_cycles(prism,case):
    """Use the same physical bundle ordering, leaving a spare original edge."""
    from disjoint_name_pairs_at_the_original_planar_sat_floor import port_layout,physical_port_equations
    from measuring_supported_affine_codes_on_planar_sat_ornaments import physical_spin_check
    _,anchors,*_ = port_layout(0,(),len(prism)//2)
    color = nx.bipartite.color(prism)
    bases = [len(prism)+12*i+(0 if color[u] else 5) for i,(u,v) in enumerate(prism.edges())][3:-1]
    joins = list(anchors)+[(a+k,b+k,0) for a,b in zip(bases[::2],bases[1::2],strict=True) for k in (5,6)]
    obs = list(physical_port_equations(case,joins))
    for base in bases:
        names,target = physical_spin_check(case,(base+3,),0)
        obs.extend(((names[k],names[k+1]),target if not k else 0) for k in range(0,30,2))
    return tuple(obs)


def biased(edge_count):
    """Admissible label-dependent errors. A short remaining pair reveals the choice."""
    def estimate(g,eta,delta,rng):
        z = deletion(g)
        small = [comp for comp in nx.connected_components(g) if len(comp)==2]
        if small and len(g)>2:
            assert len(small)==1
            return z*(1+eta) if min(small[0]) >= 2*edge_count else z*(1-eta)
        return z
    return estimate


def check_cycles(model):
    from conditional_accuracy_for_general_prism_matching_counts import root_budget
    from signed_prism_ports_as_general_perfect_matchings import draw_matching
    sh, = model.shores
    assert sh.constant == 81 and model.fiber.lift_count == 1 << 4006
    assert all(len(c)==4 for c in nx.connected_components(sh.graph))
    assert len(sh.graph) == sh.graph.number_of_edges() == 16
    d = len(sh.graph)//4
    direct = sorted((min(u,v),r,t) for r,(u,v,t) in sh.ports.taps.items() if max(u,v)<2*d)
    assert len(direct)==d
    rng = Random(44778)
    count = root_budget(4*d,F(1,8),rng,biased(d))
    eta = count.relative
    assert eta == F(1,128) and count(sh.graph) == 2**d

    class Tape:
        def __init__(self,chosen):
            self.choices = list(chosen)
            self.mass = F(1)
            self.step = 0

        def randrange(self,total):
            self.step += 1
            if self.step%2 == 0:
                # The only possible mate is forced in the residual two-vertex component.
                return 0
            prob = (1+eta)/2 if len(self.choices)>1 else F(1,2)
            threshold = total*prob
            assert threshold.denominator == 1
            value = self.choices.pop(0)
            self.mass *= prob if value else 1-prob
            return 0 if value else total-1

    measured = Counter()
    for choices in product((0,1),repeat=d):
        tape = Tape(choices)
        mate = draw_matching(sh.graph,count,tape)
        values = sh.ports.values(mate)
        assert tuple(values[r]^t for _,r,t in direct) == choices
        assert not tape.choices and tape.step == 2*d
        measured[choices] = tape.mass
    assert sum(measured.values()) == 1
    tv = sum(abs(z-F(1,2**d)) for z in measured.values())/2
    excess = sum(z for y,z in measured.items() if sum(y[:-1])>=2)-F(1,2)
    assert tv == excess == (3*eta-eta**3)/4
    print("C4 literal relative allowance, complete decision tapes, majority excess",eta,len(measured),tv,flush=True)
    return direct


def physical_cycles(dec,data=None):
    from conditional_accuracy_for_general_prism_matching_counts import draw_exterior
    prism,case,reader,pins,repeats = data or setup(dec)
    obs = four_cycles(prism,case)
    assert len(obs)==420
    model = GeneralMatchingReference(reader,pins,obs,weight=grid_weight(COLD_CELL)**repeats)
    bundles = received_bundles(reader.native,model.ref)
    direct = check_cycles(model)
    returned = []
    for j in range(2):
        named = draw_exterior(model,Random(71804+j),epsilon=F(1,8),estimate=biased(4))
        raw = {abs(reader.native.mapping[v]):1^int(reader.native.mapping[v]<0)^(named>>i & 1)
               for i,v in enumerate(reader.native.sites)}
        cost,w = signed_price(reader,case,pins,obs,raw)
        spin = sum((b^parity(w[v] for v in ns))<<i for i,(ns,b) in enumerate(bundles))
        assert model.law.energy(spin) == model.law.floor
        sh, = model.shores
        values = {}
        for i,table in enumerate(sh.tables):
            interior = (spin>>(sh.n+12*i)) & 4095
            key, = [k for k,options in table.words.items() if interior in options]
            for r,bit in zip(table.roots,key,strict=True):
                assert values.setdefault(r,bit) == bit
        print("read from completed exterior",dec,cost,tuple(values[r]^t for _,r,t in direct),flush=True)
        returned.append(w)
    summary = checked_repeated_words(reader.native,reader.fibers.pinned,repeats,returned)
    assert summary[-1] == ((497807,525277) if dec else (518460,491995))
    print("registered C4",summary,flush=True)


if __name__ == "__main__":
    tiny()
    for flag in sys.argv[1:] or ("0","1"):
        assert flag in ("0","1")
        data = setup(bool(int(flag)))
        measured(bool(int(flag)),data)
        physical_cycles(bool(int(flag)),data)
        del data
