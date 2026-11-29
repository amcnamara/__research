"""Literal, orbit and Cayley-cover checks for Walsh layouts with several frame returns."""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations,product
from math import prod
from random import Random
from unittest.mock import patch

import networkx as nx

from check_recovering_signed_five_row_paths import literal_loss,scramble
from sampling_the_bipartite_hadamard_source import MASK,WALSH,bent_phases,power_sum,project,relative_edge
from sampling_walsh_sources_with_two_sheet_twists import dual_return,permute_raw,transported_walsh_source
from walsh_transport_on_four_sheet_expanders import (
    FixedOrbitWalshLaw,LPSKleinCover,WalshOrbitCertificate,bit_permutation,klein_actions,
    multiply,orbit_tables,separating_probe)


def active_indices(p):
    return tuple(i+1 for i in p)


def group_enumeration():
    group = []
    for perm in permutations(range(4)):
        moved = bit_permutation(perm)
        for toggle in (False,True):
            group.append(tuple(y^(15 if toggle and x.bit_count()%2 else 0) for x,y in enumerate(moved)))
    assert len(set(group))==48
    for g in group:
        assert all(((g[i]&g[j]).bit_count()^(i&j).bit_count())%2==0
                   for i,j in product(range(16),repeat=2))
    actions = tuple(map(active_indices,group))
    phases = bent_phases()
    by_left = dict(phases)
    for a,b in phases:
        for g in actions:
            assert by_left[project(permute_raw(a,g))]==project(permute_raw(b,g))
    counts = Counter(len(labels) for labels,_ in orbit_tables(actions))
    assert counts=={2:1,4:2,6:3,12:3,24:14,48:1}
    for fixed,expected in ((False,{2:48,4:88}),(True,{1:8,2:36,4:92})):
        mats = klein_actions(fixed)
        assert all(tuple(mats[i][j] for j in mats[k])==mats[i^k] for i,k in product(range(4),repeat=2))
        types = tuple(orbit_tables(tuple(map(active_indices,mats))))
        assert Counter(len(labels) for labels,_ in types)==expected
        assert len({table for _,table in types})==4+fixed
        if not fixed:
            assert all(sum(project(permute_raw(a,active_indices(m)))==a for a,_ in phases)==32
                       for m in mats[1:])
    return len(group)*len(phases),sorted(counts.items())


def cayley_arcs():
    cover = LPSKleinCover(17)
    deck,prime = cover.deck,cover.prime
    assert all(multiply(deck[i],deck[j],prime)==deck[i^j] for i,j in product(range(4),repeat=2))
    full = {(u,i):multiply(g,rep,prime) for u,rep in enumerate(cover.representatives)
            for i,g in enumerate(deck)}
    assert len(set(full.values()))==17*(17**2-1)
    checked = 0
    for (u,i),word in full.items():
        expected = {multiply(word,generator,prime) for generator in cover.generators}
        lifted = {full[v,i^cover.voltages[tuple(sorted((u,v)))]] for v in cover.graph[u]}
        assert len(lifted)==6 and expected==lifted
        checked += len(lifted)
    for q in (9,37,57):
        try:
            LPSKleinCover(q)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid parameter accepted")
    packed = []
    rng = Random(11763)
    for _ in range(16):
        gauges = [rng.randrange(4) for v in cover.graph]
        wrong = [(u,v) for (u,v),c in cover.voltages.items() if c!=gauges[u]^gauges[v]]
        excluded = set()
        pairs = []
        for u,v in wrong:
            if u in excluded or v in excluded:
                continue
            pairs.append((u,v))
            excluded.update((u,v))
            excluded.update(cover.graph[u])
            excluded.update(cover.graph[v])
        assert len(pairs)*72>=len(wrong)>9*len(cover.graph)/16
        assert cover.graph.subgraph([v for e in pairs for v in e]).number_of_edges()==len(pairs)
        packed.append(len(pairs))
    return len(cover.graph),len(cover.voltages),checked,(min(packed),max(packed))


def fixture(with_fixed=False):
    graph = nx.complete_bipartite_graph(6,6)
    codes = {}
    for u,v in graph.edges():
        y = v-6
        twice = ((y<<1)&7)^(3 if y&4 else 0)
        codes[u,v] = ((u&y).bit_count()%2)+2*((u&twice).bit_count()%2)
    actions = klein_actions(with_fixed)
    return graph,codes,transported_walsh_source(graph,{e:actions[c] for e,c in codes.items()})


def exact_frustration(codes):
    # Project each four-point orbit onto a two-point orbit, then identify isomorphic copies.
    # Every good edge survives this map. Each of the resulting six labels is an actual bent type.
    neighbors = [[[] for _ in range(6)] for _ in range(6)]
    for i,j in product(range(6),repeat=2):
        code = codes[i,j+6]
        for char in (1,2,3):
            for bit in (0,1):
                neighbors[j][i].append(2*(char-1)+(bit^((char&code).bit_count()%2)))
    best = 0
    for left in product(range(6),repeat=6):
        score = 0
        for row in neighbors:
            counts = [0]*6
            for i,b in enumerate(left):
                counts[row[i][b]] += 1
            score += max(counts)
        best = max(best,score)
    return 36-best


def exact_frame_distance(codes):
    best = 36
    for left in product(range(4),repeat=6):
        matches = 0
        for v in range(6,12):
            votes = Counter(left[u]^codes[u,v] for u in range(6))
            matches += max(votes.values())
        best = min(best,36-matches)
    return best


def project_frame_controls(codes):
    group = tuple(map(active_indices,klein_actions()))
    plain = group[0]
    def compose(first,second):
        return tuple((1 if v>0 else -1)*second[abs(v)-1] for v in first)
    def normalize(frame):
        return tuple((1 if frame[0]>0 else -1)*v for v in frame)
    anchors = [tuple((i+1)*(-1 if (i&j).bit_count()%2 else 1) for i in range(16)) for j in (0,1,5)]
    rng = Random(447015)
    tests = agreeing = invalid = 0
    for trial in range(48):
        frames = []
        projected = []
        for vertex in range(12):
            anchor = anchors[rng.randrange(3)] if trial%3 else plain
            frame = compose(anchor,group[rng.randrange(4)])
            if vertex<6:
                frame = dual_return(frame)
                if trial%4==1 and vertex==2:
                    frame = tuple(-v if i==3 else v for i,v in enumerate(frame))
                try:
                    logical = dual_return(frame)
                except ValueError:
                    logical = plain
                    invalid += 1
            else:
                logical = frame
            frames.append(frame)
            orbit = [normalize(compose(logical,g)) for g in group]
            projected.append(orbit.index(min(orbit)))
        incorrect = 0
        for (u,v),code in codes.items():
            flat = [[0]*16 for _ in range(16)]
            for i,a in enumerate(frames[u]):
                for j,b in enumerate(frames[v]):
                    flat[abs(a)-1][abs(b)-1] = WALSH[i][j]*(1 if a*b>0 else -1)
            ok = all(flat[i][j]*flat[0][0]==WALSH[i][group[code][j]-1]
                     for i,j in product(range(16),repeat=2))
            hits = projected[u]^projected[v]==code
            assert not ok or hits
            agreeing += ok
            incorrect += not hits
            tests += 1
        assert incorrect>=17
    assert agreeing and invalid==12
    return tests,agreeing,invalid


def corrected_moments():
    # Enumerate ternary endpoint variables, keeping arbitrary exterior fields.
    checked = 0
    states = list(product(range(3),repeat=4))
    edges = [(0,1),(0,3),(2,1),(2,3)]
    for trial in range(9):
        base = [prod(F(1+(2*i+x+trial)%5,5) for i,x in enumerate(word)) for word in states]
        factors = [[F(1+(word[u]+2*word[v]+e+trial)%4,4) for word in states]
                   for e,(u,v) in enumerate(edges)]
        true = [b*prod(row[i] for row in factors) for i,b in enumerate(base)]
        for omitted in product((0,1),repeat=4):
            chart = [b*prod(row[i] for j,row in enumerate(factors) if not omitted[j]) for i,b in enumerate(base)]
            moment = sum(p*p/q for p,q in zip(true,chart))*sum(chart)/sum(true)**2
            assert 1<=moment<=4**sum(omitted)
            assert all(F(1,4**sum(omitted))<=p/q<=1 for p,q in zip(true,chart))
            checked += len(states)
    return checked


def signed_table_audit(rows,certificate,rng):
    checked = 0
    for _ in range(8):
        raw = tuple(rng.getrandbits(32) for _ in certificate.blocks)
        word = {abs(v):((x>>i)&1)^(v<0) for x,block in zip(raw,certificate.blocks)
                for i,v in enumerate(block)}
        total = 0
        for u,v,p,q,action in certificate.edges:
            b = power_sum(raw[u],permute_raw(raw[v],action))
            word[abs(p)],word[abs(q)] = rng.randrange(2),rng.randrange(2)
            field = (1-2*(word[abs(p)]^(p<0)))+(1-2*(word[abs(q)]^(q<0)))
            total += 256+field*b//2
        assert literal_loss(rows,word)==total
        checked += len(rows)
    return checked


def literal_cases():
    rng = Random(332701)
    graph,codes,negative = fixture()
    minimum = exact_frustration(codes)
    disputed = exact_frame_distance(codes)
    assert (minimum,disputed)==(10,17)
    frames = project_frame_controls(codes)
    checked = 0
    fixed_counts = []
    for mode in ("unfixed","fixed","noncommuting"):
        if mode=="noncommuting":
            actions = [bit_permutation(tuple(p)+(3,)) for p in permutations(range(3))]
            tape = Random(67391)
            rows = transported_walsh_source(graph,{e:tape.choice(actions) for e in graph.edges()})
        else:
            rows = negative if mode=="unfixed" else fixture(True)[2]
        names = sorted({abs(v) for r in rows for v in r})
        perm = names[:]
        rng.shuffle(perm)
        switch = dict(zip(names,[v*(-1 if rng.randrange(2) else 1) for v in perm]))
        rows = [tuple(rng.sample([switch[abs(v)]*(1 if v>0 else -1) for v in row],3)) for row in rows]
        rng.shuffle(rows)
        certificate = WalshOrbitCertificate(rows)
        checked += signed_table_audit(rows,certificate,rng)
        fixed_counts.append(len(certificate.fixed))
        if mode=="unfixed":
            assert certificate.minimum_bad_bound(3)==9
            try:
                FixedOrbitWalshLaw(rows)
            except ValueError as error:
                assert "no common bent" in str(error)
            else:
                raise AssertionError("empty phase set accepted")
        else:
            law = FixedOrbitWalshLaw(rows)
            for phase in law.phases:
                raw = tuple(phase[side]^(rng.randrange(2)*MASK) for side in law.shores)
                assert law.core_weight(raw)==1
            for u,v,_,_ in law.edges:
                for _ in range(8):
                    x,y = rng.getrandbits(32),rng.getrandbits(32)
                    assert law.edge_score(u,v,x,y)==law.edge_score(v,u,y,x)
            assert certificate.fixed
            if mode=="noncommuting":
                assert any(p[q[i]]!=q[p[i]] for _,tables in certificate.orbits
                           for p in tables for q in tables for i in range(len(p)))
    assert fixed_counts[:2]==[0,8]
    return 6**6,minimum,4**6,disputed,frames,checked,fixed_counts


def four_word_probe():
    matrices = []
    for perm in permutations(range(4)):
        p = bit_permutation(perm)
        for c in (0,1):
            cols = [y^(15 if c and x.bit_count()%2 else 0) for x,y in enumerate(p)]
            matrices.append(tuple(tuple(row[j] for j in cols) for row in WALSH))
    matrices += [tuple(tuple((-1 if i==2 else 1)*v for v in row) for i,row in enumerate(WALSH)),
                 tuple(tuple(-v for v in row) for row in WALSH)]
    checked = equal = 0
    for native,chart in product(matrices,repeat=2):
        probe = separating_probe(native,chart)
        if probe is None:
            assert all(native[0][0]*chart[0][0]==a*b for ra,rb in zip(native,chart) for a,b in zip(ra,rb))
            equal += 1
            continue
        u,v = probe
        for i,j in product(range(2),repeat=2):
            native_score,chart_score = (sum(a*b*x for a,row in zip(u,table) for b,x in zip(v,row))*i*j
                                        for table in (native,chart))
            assert native_score==2*i*j and chart_score==0
            checked += 1
    r = F(1,8)
    odds = relative_edge(r,2)/relative_edge(r,0)
    assert odds==(1+r*r)**2/(4*r*r)>16
    count = 0
    for a,b,c,d in product((F(1,4),F(1),F(4)),repeat=4):
        p = [F(1),a,b,a*b*odds]
        q = [F(1),c,d,c*d]
        ratios = [y*sum(p)/(x*sum(q)) for x,y in zip(p,q)]
        assert min(ratios)<F(1,2) or max(ratios)>2
        count += 1
    return equal,checked,count


def full_print(decorated,positive):
    _,_,rows = fixture(positive)
    rng = Random(447300+2*decorated+positive)
    printed,rename = scramble(rows,decorated,rng)
    if positive:
        law = FixedOrbitWalshLaw.from_printed(printed)
        word = law.sample_omitting([],rng)
        old = {v:word[abs(rename(v))]^(rename(v)<0) for row in rows for v in map(abs,row)}
        loss = literal_loss(printed,word)
        assert literal_loss(rows,old)==loss==3*len(rows)//32
        _,(lo,hi) = law.partition_factors(F(1,1<<2048))
        assert lo==8 and hi/lo<=1+F(1,1<<2048)
        zeroed = word.copy()
        for u in law.edges[0][:2]:
            for i,site in enumerate(law.blocks[u]):
                name = (1 if site>0 else -1)*law.output_coordinates[abs(site)]
                zeroed[abs(name)] = (i%2)^(name<0)
        class RejectRare:
            def getrandbits(self,bits):
                return (1<<bits)-1
        with patch.object(law,"sample_exact",side_effect=(word,zeroed)) as draws:
            assert law.sample_omitting([0],RejectRare()) is zeroed and draws.call_count==2
        return len(printed),len(word),loss
    cert = WalshOrbitCertificate.from_printed(printed)
    assert not cert.fixed and cert.minimum_bad_bound(3)==9
    return len(printed),len(cert.orbits),9


if __name__=="__main__":
    print("dual transports and full group orbit sizes",group_enumeration(),flush=True)
    print("growing-family q=17 base vertices, edges and literal Cayley lift arcs",cayley_arcs(),flush=True)
    print("scalar-equivalent tables, separated face scores and local field cases",four_word_probe(),flush=True)
    print("partially corrected word weights and full moments",corrected_moments(),flush=True)
    print("label and frame assignments/minima, signed row checks, fixed phases",
          literal_cases(),flush=True)
    for decorated,positive in product((False,True),repeat=2):
        print("shuffled microscopic rows, decorated, fixed sectors",decorated,positive,
              full_print(decorated,positive),flush=True)
