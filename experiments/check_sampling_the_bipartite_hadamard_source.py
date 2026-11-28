"""Check literal loss, dual orbits, marked gases, residual tickets and both microscopic lifts."""

from collections import Counter, deque
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

import networkx as nx

from affordable_source_cuts_on_walsh_expanders import edge_clauses, source_rows
from bounded_activity_chart_choice import partition_bounds
from check_recovering_signed_five_row_paths import literal_loss, scramble
from parity_scores_at_five_row_junctions import COLD, thermal_table
from sampling_the_bipartite_hadamard_source import (
    MASK, WALSH, BipartiteHadamardLaw, bent_phases, decode_bipartite_walsh,
    power_sum, project, relative_edge, transform,
)


def algebra():
    phases = bent_phases()
    ground = punctures = 0
    for mask in range(1 << 15):
        v = tuple(1-2*((mask >> i) & 1) for i in range(16))
        spectrum = transform(v)
        maximum = sum(map(abs,spectrum))
        assert maximum % 4 == 0 and maximum <= 64
        if maximum == 64:
            assert all(abs(a) == 4 for a in spectrum)
            ground += 1
        else:
            assert maximum <= 60
        for i in range(16):
            one_hole = sum(abs(a-v[i]*h) for a,h in zip(spectrum,WALSH[i]))
            assert one_hole <= 60
            punctures += 1
    assert ground == len(phases) == len({q for _,q in phases}) == 448
    for raw,dual in phases:
        assert abs(power_sum(raw,dual)) == 64
        for i in range(16):
            assert abs(power_sum(raw ^ (1 << (2*i)),dual)) == 60
    return 2*(1 << 15),ground,punctures,16*ground


def move(raw, indices, flips=0):
    value = 0
    for i,j in enumerate(indices):
        pair = (raw >> (2*j)) & 3
        value |= (pair ^ (3 if (flips >> i) & 1 else 0)) << (2*i)
    return value


def symmetry():
    identity = tuple(range(16))
    actions = [(identity,sum(1 << i for i in identity if i & 1),
                tuple(j ^ 1 for j in identity))]
    for bit in range(3):
        a,b = 1 << bit, 2 << bit
        perm = tuple(i ^ (a+b if bool(i & a) != bool(i & b) else 0) for i in identity)
        actions.append((perm,0,perm))
    actions.append((tuple(i ^ ((i & 2) >> 1) for i in identity),0,
                    tuple(i ^ ((i & 1) << 1) for i in identity)))
    queue = deque([bent_phases()[0][0]])
    seen = set(queue)
    while queue:
        raw = queue.popleft()
        for left,flips,_ in actions:
            after = project(move(raw,left,flips))
            if after not in seen:
                seen.add(after)
                queue.append(after)
    assert seen == {p for p,_ in bent_phases()}
    rng = Random(72802)
    tests = 0
    for _ in range(256):
        a,b = rng.getrandbits(32),rng.getrandbits(32)
        for left,flips,right in actions:
            assert power_sum(move(a,left,flips),move(b,right)) == power_sum(a,b)
            tests += 1
    return len(seen),tests


def literal_edges():
    clauses = list(edge_clauses(2,0,0,1,True))
    reads = [(abs(x)-1,abs(y)-1,abs(z)-1,x<0,y<0,z<0) for x,y,z in clauses]
    rng = Random(85213)
    pairs = [(rng.getrandbits(32),rng.getrandbits(32)) for _ in range(48)]
    for raw,dual in bent_phases()[::47]:
        pairs.extend(((raw,dual),(raw ^ 1,dual),(raw ^ 3,dual)))
    atoms = kernels = 0
    for a,b in pairs:
        interaction = power_sum(a,b)
        bits = [((raw >> i) & 1) ^ (i & 1) for raw in (a,b) for i in range(32)]
        losses = []
        for p,q in product((0,1),repeat=2):
            word = bits+[p,q]
            counts = Counter((word[x]^sx)+(word[y]^sy)+(word[z]^sz) for x,y,z,sx,sy,sz in reads)
            v = counts[0]
            assert v == 256+(q-p)*interaction
            assert [counts[j] for j in range(4)] == [v,1536-3*v,3*v,512-v]
            losses.append(v)
            atoms += 1
        for r in (F(1,5),F(2,3)):
            expected = sum(r**v for v in losses)/(r**192*(1+r**64)**2)
            assert expected == relative_edge(r,abs(interaction))
            odds = r**abs(interaction)
            for (p,q),v in zip(product((0,1),repeat=2),losses):
                wrong = (p != (interaction>0))+(q != (interaction<0))
                assert r**v/sum(r**v for v in losses) == odds**wrong/(1+odds)**2
            kernels += 1
    for decorated in (False,True):
        h0,h1,h2,h3 = thermal_table(decorated,COLD)
        r = h0*h2**3/(h1**3*h3)
        assert COLD < r < F(1,1 << 248)
    return len(clauses)*atoms,atoms,kernels


def miniature_gas():
    """Enumerate every atom of a four-site cycle with six actual raw words per site."""
    law = object.__new__(BipartiteHadamardLaw)
    law.n,law.shores,law.ratio = 4,(0,1,0,1),F(1,2)
    graph = nx.cycle_graph(law.n)
    law.neighbors = tuple(tuple(graph[v]) for v in graph)
    law.edges = tuple((u,v,0,0) for u,v in graph.edges)
    law.phases = bent_phases()[::221][:2]
    law.labels = tuple({phase[s]:i for i,phase in enumerate(law.phases)} for s in (0,1))
    alphabets = []
    for s in law.shores:
        bases = [p[s] for p in law.phases]+[0x55555555]
        alphabets.append(tuple(w ^ flip for w in bases for flip in (0,MASK)))
    atoms = {x:law.core_weight(x) for x in product(*alphabets)}
    charts = []
    for phase in law.phases:
        activities = {}
        enumerated = Counter()
        for x,w in atoms.items():
            support = frozenset(v for v,raw in enumerate(x) if project(raw) != phase[law.shores[v]])
            enumerated[support] += w/16
        for support in enumerated:
            components = list(nx.connected_components(graph.subgraph(support)))
            if any(len(c) > 2 for c in components):
                continue
            for component in map(frozenset,components):
                if component not in activities:
                    vs = tuple(sorted(component))
                    activities[component] = sum(law.component_term(phase,vs,words)
                                                for words in product(*(alphabets[v] for v in vs)))/2**len(vs)
            assert enumerated[support] == prod(activities[frozenset(c)] for c in components)
        charts.append(sum(w for s,w in enumerated.items()
                          if all(len(c)<=2 for c in nx.connected_components(graph.subgraph(s)))))
    assert charts[0] == charts[1]
    xi = charts[0]
    for budget in range(4):
        low,high = partition_bounds(law.neighbors,lambda c:activities.get(c,0),budget)
        assert low <= xi <= high
    residual = 0
    for x,w in atoms.items():
        if law.majority(x) is None:
            coin = 3**4*w
            assert 0 < coin <= 1
            probability = F(1,3*6**4)*coin/xi
            residual += 1
        else:
            probability = w/(3*16*xi)
        assert probability == w/(3*16*xi)
    assert 0 < residual < len(atoms)
    # The full single-site activity includes all 2^32 raw words, counted by their two-spin sums.
    dist = Counter({0:1})
    for _ in range(16):
        dist = Counter({s:dist[s-1]+2*dist[s]+dist[s+1] for s in range(min(dist)-1,max(dist)+2)})
    singleton = sum(mult*relative_edge(law.ratio,4*abs(j))**2 for j,mult in dist.items()
                    if abs(j)<16)/2
    assert sum(dist.values()) == 1 << 32 and law.activity(law.phases[0],{0}) == singleton
    return len(atoms),residual,len(activities),sum(dist.values()),4


def forced_tickets(law):
    """Replay a positive-probability nonmajority exit and a positive component filling."""
    class Script:
        def __init__(self, pending):
            self.pending = deque(pending)
            self.first_ticket = True
            self.inner = Random(6516)
        def randrange(self, stop):
            if self.first_ticket and stop == len(law.phases)+1:
                self.first_ticket = False
                return len(law.phases)
            return self.inner.randrange(stop)
        def getrandbits(self, size):
            if self.pending and size == 32:
                return self.pending.popleft()
            return 0
    a,b = law.phases[0],law.phases[1]
    tied = tuple((a if v%2 == 0 else b)[side] for v,side in enumerate(law.shores))
    assert law.majority(tied) is None
    old = law.ratio
    # A small dyadic denominator exercises the same certified cold envelope.
    law.ratio = F(1,1 << 249)
    assert law.draw_cores(Script(tied)) == tied
    v = 0
    changed = a[law.shores[v]] ^ 1
    filled = law.fill_chart(a,[{v}],Script((changed,)))
    assert filled[v] == changed and law.majority(filled) == 0
    assert law.component_term(a,(v,),(changed,)) == relative_edge(law.ratio,60)**6
    law.ratio = old
    return len(tied),len(filled)


def renamed_sources(graph):
    rows = source_rows(graph,True)
    rng = Random(292311+len(graph))
    names = sorted({abs(v) for row in rows for v in row})
    labels = names[:]
    rng.shuffle(labels)
    frame = {a:(b if rng.randrange(2) else -b) for a,b in zip(names,labels)}
    result = [tuple(rng.sample([frame[abs(v)]*(1 if v>0 else -1) for v in row],3)) for row in rows]
    rng.shuffle(result)
    return result


def decoded_controls():
    g = nx.complete_bipartite_graph(7,7)
    g.remove_edges_from((i,i+7) for i in range(7))
    rows = renamed_sources(g)
    law = BipartiteHadamardLaw(rows)
    cursor = Random(10899)
    compare = 0
    for _ in range(24):
        raw = tuple(cursor.getrandbits(32) for _ in law.blocks)
        word = {abs(v):((x >> i) & 1) ^ (v<0) for x,block in zip(raw,law.blocks)
                for i,v in enumerate(block)}
        predicted = 0
        for u,v,p,q in law.edges:
            word[abs(p)],word[abs(q)] = cursor.randrange(2),cursor.randrange(2)
            signed = (1-2*(word[abs(p)] ^ (p<0)))+(1-2*(word[abs(q)] ^ (q<0)))
            predicted += 256+signed*power_sum(raw[u],raw[v])//2
        assert predicted == literal_loss(rows,word)
        compare += len(rows)
    for i,phase in enumerate(law.phases):
        assert all(abs(power_sum(phase[law.shores[u]],phase[law.shores[v]])) == 64
                   for u,v,_,_ in law.edges)
        assert law.majority(tuple(phase[s] for s in law.shores)) == i
    low,high = law.partition_factors(F(1,1 << 2048))[1]
    assert low == len(law.phases) and 1 < high/low <= 1+F(1,1 << 2048)
    reject = 0
    # One edge is locally equivalent to Walsh after a permutation, but its alternate path disagrees.
    canonical = list(source_rows(g,True))
    u = min(g)
    for pos,row in enumerate(canonical[:2048]):
        x = abs(row[0])-32*u-1
        shifted = 32*u+(x ^ 2)+1
        canonical[pos] = ((1 if row[0]>0 else -1)*shifted,*row[1:])
    bad_inputs = (canonical, source_rows(g,False), [tuple(-v for v in rows[0])]+rows[1:])
    for bad in bad_inputs:
        try:
            decode_bipartite_walsh(bad)
        except ValueError:
            reject += 1
        else:
            raise AssertionError("signed slice inconsistency was accepted")
    return compare,len(law.phases)*len(law.edges),reject,forced_tickets(law)


def native_fixture(decorated):
    source = source_rows(nx.complete_bipartite_graph(6,6),True)
    rng = Random(610743+decorated)
    printed,rename = scramble(source,decorated,rng)
    law = BipartiteHadamardLaw.from_printed(printed)
    word = law.sample_exact(rng)
    old = {v:word[abs(rename(v))] ^ (rename(v)<0) for row in source for v in map(abs,row)}
    assert literal_loss(source,old) == literal_loss(printed,word) == 3*len(source)//32
    factors,(low,high) = law.partition_factors(F(1,1 << 2048))
    assert factors[0] == (2,len(source)+13) and factors[1][1] == len(source)//4
    assert factors[2][1] == 36 and low == 448 and high/low <= 1+F(1,1 << 2048)
    return len(printed),len(word),literal_loss(source,old)


if __name__ == "__main__":
    print("signed spectra, projective labels, one-hole spectra, attained gaps",*algebra())
    print("symmetry orbit and signed sparse-vector exchanges",*symmetry())
    print("literal rows, port assignments and summed kernels",*literal_edges())
    print("miniature atoms, residual atoms, connected activities, singleton words, count brackets",
          *miniature_gas())
    print("renamed row scores, dual edges, rejected inputs, forced ticket/filling",*decoded_controls())
    for decorated in (False,True):
        print("fully renamed microscopic input, decoration",decorated,native_fixture(decorated))
