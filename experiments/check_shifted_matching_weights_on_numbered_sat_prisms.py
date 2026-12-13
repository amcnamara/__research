"""Disjoint matching sectors against full logical lists, two-half counts and original words."""

from collections import Counter
from itertools import product
from random import Random

import networkx as nx

from check_conditional_weights_of_signed_prism_matching_ports import (
    COLD_CELL, GeneralMatchingReference, PairedBundles, checked_repeated_words,
    deletion, grid_weight, received_bundles, setup, signed_counts, signed_price,
    stream_digest, two_shore_input,
)
from check_signed_two_use_matchings_on_both_prism_shores import (
    exact_count, graft, physical_port_equations, rejected, torus,
)
from first_nonempty_matching_level_of_a_measured_sat_prism import (
    ShiftedMatchingReference, expand, fillings, first_level, old_cuts,
)


def list_sector(sector):
    """No matching edges. Traverse raw three-fill tables and impose shared variable values."""
    sh = sector.residual

    def visit(j,word,values):
        if j == len(sh.tables):
            if all(sum(values[r] for r in rs)%2 == b for rs,b in sh.constraints):
                yield expand(sh.n,sector.free,sector.fixed,word)
            return
        table = sh.tables[j]
        for key,words in table.words.items():
            assigns = dict(zip(table.roots,key,strict=True))
            if all(values.get(r,b)==b for r,b in assigns.items()):
                for w in words:
                    yield from visit(j+1,word | (w << (sh.n+12*j)),values | assigns)

    yield from visit(0,sh.old,{})


def inventory(model):
    seen,weights = set(),Counter()
    for s in model.shores:
        words = list(list_sector(s))
        assert len(words) == s.mass(deletion) == len(set(words))
        assert set(words).isdisjoint(seen)
        seen.update(words)
        weights[len(words)] += 1
    for w in seen:
        assert model.law.energy(w) == model.law.floor
        assert all((w & mask).bit_count()%2 == b for _,mask,b in model.fiber.logical)
    return seen,weights


def actual(decorated,data=None):
    prism,case,reader,pins,R = data or setup(decorated)
    weight = grid_weight(COLD_CELL)**R
    obs,closed = two_shore_input(prism,case,True)
    print("file",decorated,len(case.native.printed),stream_digest(case.native.printed),R,closed)
    shifted = obs+((closed,1),)
    assert "excluded" in rejected(lambda: GeneralMatchingReference(reader,pins,shifted,weight=weight))
    assert "limit" in rejected(lambda: ShiftedMatchingReference(reader,pins,shifted,weight=weight,limit=0))

    def acquire(evidence):
        return ShiftedMatchingReference(reader,pins,evidence,weight=weight)

    ordinary = acquire(obs+((closed,0),))
    assert ordinary.excess == 0 and inventory(ordinary)[1] == {72:1}
    model = acquire(shifted)
    ref = model.ref
    assert model.law.floor == -63 and model.excess == 1 and model.fiber.lift_count == 1<<3553
    words,weights = inventory(model)
    assert len(words)==198 and weights == {18:8,9:2,36:1}
    print("first level",model.law.floor,sorted(model.stats.items()),"sector masses",sorted(weights.items()))
    bundles = received_bundles(reader.native,ref)
    paired = PairedBundles(bundles,shifted)
    assert paired.dimension == 3553 and all(paired.section(w) is not None for w in words)
    # Fixed site in the recovered order. The solver sees only the added pairs and requested names.
    site = 64 if decorated else 52
    names,offset = bundles[site]
    assert model.touched.isdisjoint(names) and len(names)==30
    observed = shifted + tuple(((names[i],names[i+1]),offset if i==0 else 0) for i in range(0,28,2))
    query = names[-2:]
    second = acquire(observed)
    assert inventory(second) == (words,weights) and second.fiber.lift_count == 1<<3539
    raw = PairedBundles(bundles,observed)
    assert raw.dimension == 3539
    totals,_ = signed_counts(ref,raw,query)
    assert totals == Counter((1,w>>site&1,w&255) for w in words)
    ones = 0
    for w in words:
        section = raw.section(w)
        assert all(raw.character(section,(a,)) is None for a in query)
        value = raw.character(section,query)
        assert value == (w>>site&1)
        ones += value
    assert ones == 45
    print("probe",query,"XOR counts",len(words)-ones,ones,"lift exponent",raw.dimension)
    assert "unmeasured" in rejected(lambda: second.pair_value(closed,0))
    outputs = []
    for rng in (Random(45019),Random(17291)):
        named = second.draw(rng)
        _,word = reader.native.complete(named)
        assert tuple(word[a] for a in query) == second.pair_value(query,named)
        combined = {abs(reader.native.mapping[v]):word[abs(reader.native.mapping[v])] for v in reader.native.sites}
        cost,w = signed_price(reader,case,pins,observed,combined)
        outputs.append(w)
        print("sample",tuple(word[a] for a in query),cost)
    restored = checked_repeated_words(reader.native,reader.fibers.pinned,R,outputs)
    assert restored[-1] == ((468997,487422) if decorated else (518795,504055))
    print("registered",restored,flush=True)
    spare_input(reader,case,prism,pins,R)
    # Adjacent old endpoints must agree. Every such original shore is gone.
    pair = next(iter(prism.edges()))
    old = acquire(physical_port_equations(case,[(*pair,0)]))
    assert old.excess == 1 and len(old.shores) == 432
    assert old.fiber.lift_count == 1<<4379
    assert all(len(s.free)==9 and len(s.graph)==0 for s in old.shores)
    assert Counter(s.fixed&255 for s in old.shores).most_common()[0][1] == 216
    assert len(set(s.fixed&255 for s in old.shores)) == 2
    assert sum(s.mass(deletion) for s in old.shores) == 8503056
    print("old endpoint pair",pair,"sectors",len(old.shores),"mass",8503056,flush=True)


def spare_input(reader,case,prism,pins,R):
    """Only the final fresh pair's target changes. The previous query remains unmeasured."""
    weight = grid_weight(COLD_CELL)**R
    centre = len(prism)+12*10
    for flip,scale in [(False,(153,117)),(True,(72,0))]:
        obs,probe = two_shore_input(prism,case,flip)
        comparison = physical_port_equations(case,[(centre,centre+1,0)])
        assert len(comparison)==30
        partial = obs+comparison[1:]
        before = ShiftedMatchingReference(reader,pins,partial,limit=0,weight=weight)
        before_words,_ = inventory(before)
        assert len(before_words)==scale[0]
        for bit in (1,0):
            (pair,sign) = comparison[0]
            evidence = partial+((pair,sign^bit),)
            assert len(set(a for p,_ in evidence for a in p))==2*len(evidence)
            model = ShiftedMatchingReference(reader,pins,evidence,weight=weight)
            if not bit:
                assert "excluded" in rejected(lambda: GeneralMatchingReference(reader,pins,evidence,weight=weight))
            assert model.excess == 1-bit
            words,weights = inventory(model)
            system = PairedBundles(received_bundles(reader.native,model.ref),evidence)
            assert system.dimension == 3524 and model.fiber.lift_count == 1<<3524
            count = sum(system.character(system.section(w),probe) for w in words)
            assert (len(words),count) == tuple(c*(1 if bit else 3) for c in scale)
            assert (1<<1000)*model.fiber.logical_count*weight < 1
            print("spare sign, comparison, words, XOR ones, weights",flip,bit,len(words),count,sorted(weights.items()))


def relay(base,flip,check_counts):
    graphs = [graft(base,g) for g in (nx.petersen_graph(),nx.circular_ladder_graph(5))]
    size = len(graphs[0][0])
    prism = nx.circular_ladder_graph(2*((size+5)//6))
    n,ends = len(prism),tuple(prism.edges())
    color = nx.bipartite.color(prism)
    assert len(ends) == size+2
    old = sum(color[i]<<i for i in prism)
    core = []
    for j,(service,mate) in enumerate(graphs):
        port = {}
        for i in service:
            start = n+12*i+(0 if color[ends[i][0]]^j else 5)
            order = sorted(set(service[i])-{mate[i]})+[mate[i]]
            for a,offset in zip(order,(5,6,3),strict=True):
                port[i,a] = start+offset
        for u,v in service.edges:
            if j==0 and {u,v}=={2,3}:
                continue
            value = int(flip and j==0 and {u,v}=={6,9})
            core.append((0,(1<<port[u,v])|(1<<port[v,u]),value))
    assert len(core)==3*size-1
    probe = n+(4 if color[ends[0][0]] else 9)
    centre = n+12*size
    for bit in (1,0):
        rows = [(0,3<<centre,bit)] + core
        height,sectors,stats = first_level(n,ends,rows,1)
        assert height == 1-bit and len(sectors)==(2-int(flip))*(1 if bit else 9)
        assert all(nx.is_connected(s.graph) and not nx.is_bipartite(s.graph) for s in sectors)
        if check_counts:
            masses = Counter()
            for s in sectors:
                j = int(s.residual.old!=old)
                masses[j] += s.mass(exact_count)
            unit = 9*(1 if bit else 3)*2**(base.size()-len(base))
            assert (masses[0],masses[1]) == tuple(c*unit for c in ((8,0) if flip else (6,11)))
            totals = 0
            for label in (0,1):
                try:
                    floor,cells,_ = first_level(n,ends,rows+[(0,1<<probe,label)],height)
                except ValueError as e:
                    assert "no compatible level" in str(e) and flip and label==1
                    continue
                assert floor == height
                measured = sum(s.mass(exact_count) for s in cells)
                assert measured == unit*((8,0) if flip else (4,13))[label]
                totals += measured
            assert totals == masses.total()
        print("relay",len(base),size,flip,bit,height,len(sectors),stats["signatures"],flush=True)


def boundaries():
    for a,b in product(range(2),repeat=2):
        def equality(c):
            return sum((w&1)==(w>>1&1) for w in fillings(a,b,c))
        assert equality(0)==9*a*b
        assert equality(1)==(10 if a+b==0 else 9 if a+b==1 else 36)
    for n,ends in ((8,tuple(nx.circular_ladder_graph(4).edges())),(2,((0,1),)*3)):
        for limit in range(5):
            found = list(old_cuts(n,ends,limit))
            expected = set()
            for x in range(1<<n):
                equal = tuple(i for i,(u,v) in enumerate(ends) if not ((x>>u ^ x>>v)&1))
                base = n//2-x.bit_count()+sum((x>>u&1)*(x>>v&1) for u,v in ends)
                if base <= limit:
                    expected.add((base,x,equal))
            assert len(found)==len(set(found)) and set(found)==expected
    # All four old sites of a cube face fixed to zero, two omitted from each shore.
    g = nx.circular_ladder_graph(4)
    ends = tuple(g.edges)
    color = nx.bipartite.color(g)
    def at(i,t):
        return 1 << (8+12*i+(5 if color[ends[i][0]] else 0)+t)
    # Dormant side is feasible. On the other side, three binary corners share one variable.
    overused = [(0,at(0,3)|at(i,3),0) for i in (1,2)]
    overused.extend((0,at(i,5)|at(i+3,5),0) for i in range(3))
    assert first_level(8,ends,overused+[(0,1,color[0])],0)[0] == 0
    assert "more than two" in rejected(lambda: first_level(8,ends,overused,1))
    for i,(u,v) in enumerate(ends[:6]):
        assert any((at(i,3)|at(i,5)) & (w<<(8+12*i)) == 0
                   for w in fillings(1-color[u],1-color[v],0))
    fixed = (0,1,2,3)
    masks = [(i,1<<i,0) for i in fixed]
    assert "limit" in rejected(lambda: first_level(8,ends,masks,1))
    h,pieces,_ = first_level(8,ends,masks,2)
    assert h == 2
    expected = 0
    for x in range(256):
        if x&15:
            continue
        base = 4-x.bit_count()+sum((x>>u&1)*(x>>v&1) for u,v in ends)
        if base == 2:
            ways = 1
            for u,v in ends:
                ways *= len(fillings(x>>u&1,x>>v&1,0))
            expected += ways
    assert sum(s.mass(deletion) for s in pieces)==expected
    print("height two",len(pieces),expected,flush=True)


if __name__ == "__main__":
    boundaries()
    for base in (nx.complete_graph(4),torus(4)):
        for flip in (False,True):
            relay(base,flip,len(base)==4)
    for decorated in (False,True):
        actual(decorated)
