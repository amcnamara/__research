"""Literal and finite controls for the recovered two-sheet cold Walsh sampler."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random

import networkx as nx

from check_recovering_signed_five_row_paths import literal_loss, scramble
from sampling_the_bipartite_hadamard_source import MASK, bent_phases, power_sum, project, relative_edge
from sampling_walsh_sources_with_two_sheet_twists import (
    IDENTITY,TwistedWalshLaw,dual_return,permute_raw,signed_ceiling,two_sheet_source)


SWAP = tuple((v&12)|((v&1)<<1)|((v&2)>>1) for v in range(16))


def orthogonal_involutions():
    odd = [v for v in range(16) if v.bit_count()%2]
    types = Counter()
    examined = 0
    for basis in permutations(odd,4):
        if any((a&b).bit_count()%2 for a,b in combinations(basis,2)):
            continue
        p = [0]
        for a in basis:
            p += [v^a for v in p]
        if any(p[p[i]]!=i for i in range(16)):
            continue
        action = tuple(j+1 for j in p)
        assert dual_return(action)==action
        fixed = 0
        for a,b in bent_phases():
            l,r = [project(permute_raw(v,action)) for v in (a,b)]
            assert (a==l)==(b==r) and (l,r) in bent_phases()
            fixed += l==a
            examined += 1
        types[sum(i==j for i,j in enumerate(p)),fixed] += 1
    assert types=={(16,448):1,(8,32):7,(4,32):12}
    return examined,sorted(types.items())


def small_cover():
    graph = nx.complete_bipartite_graph(3,3)
    twisted = {(i,3+i) for i in range(3)}
    assert signed_ceiling(graph,twisted,2)
    action = tuple(i+1 for i in SWAP)
    fixed = [a for a,b in bent_phases() if project(permute_raw(a,action))==a]
    first = next(a for a,b in bent_phases() if a not in fixed)
    second = project(permute_raw(first,action))
    phases = dict(bent_phases())
    labels = (fixed[0],fixed[1],first,second,None)
    moved = (0,1,3,2,4)
    edges = tuple(graph.edges())
    scores = {}
    lift_scores = {}
    for u,v in edges:
        table = {}
        for i,a in enumerate(labels):
            for j,b in enumerate(labels):
                raw_l = a if a is not None else 1
                raw_r = phases[b] if b is not None else 2
                left_sheets = (raw_l,permute_raw(raw_l,action))
                right_sheets = (raw_r,permute_raw(raw_r,action))
                toggle = int((u,v) in twisted)
                lift_scores[u,v,i,j] = tuple(abs(power_sum(left_sheets[s],right_sheets[s^toggle]))
                                              for s in (0,1))
                if (u,v) in twisted:
                    raw_r = permute_raw(raw_r,action)
                val = abs(power_sum(raw_l,raw_r))
                assert (val==64)==(i!=4 and i==(moved[j] if (u,v) in twisted else j))
                table[i,j] = val
        scores[u,v] = table
    checked = outside = squared = 0
    for word in product(range(5),repeat=6):
        bad = sum(scores[u,v][word[u],word[v]]!=64 for u,v in edges)
        counts = Counter(word)
        lifted_counts = [counts[j]+counts[moved[j]] for j in range(4)]
        if not any(n>6 for n in lifted_counts):
            assert 4*bad>=6 and counts[0]<=3 and counts[1]<=3
            outside += 1
        else:
            assert max(counts[0],counts[1])>3
        if not bad:
            assert word==(0,)*6 or word==(1,)*6
        if checked%83==0:
            base = lift = F(1)
            for u,v in edges:
                a,b = word[u],word[v]
                k = relative_edge(F(1,2),scores[u,v][a,b])
                base *= k
                # Saturated projected labels transform exactly on sheet two.
                if a!=4 and b!=4:
                    assert scores[u,v][moved[a],moved[b]]==scores[u,v][a,b]
                for magnitude in lift_scores[u,v,a,b]:
                    lift *= relative_edge(F(1,2),magnitude)
            assert lift==base**2
            squared += 1
        checked += 1
    orientations = sum(all(((a>>i)^(a>>(i+6)))&1==0 for i in range(6)) for a in range(1<<12))
    assert orientations==1<<6
    return checked,outside,squared,orientations


def fixture():
    graph = nx.complete_bipartite_graph(6,6)
    twists = {(u,v) for u,v in graph.edges() if (u&(v-6)).bit_count()%2}
    return graph,twists,two_sheet_source(graph,twists,SWAP)


def recovered():
    g,twists,rows = fixture()
    assert signed_ceiling(g,twists,3)
    rng = Random(35071)
    names = sorted({abs(v) for row in rows for v in row})
    permutation = names.copy()
    rng.shuffle(permutation)
    frame = {a:b*(1 if rng.randrange(2) else -1) for a,b in zip(names,permutation)}
    shuffled = [tuple(rng.sample([frame[abs(v)]*(1 if v>0 else -1) for v in row],3))
                for row in rows]
    rng.shuffle(shuffled)
    law = TwistedWalshLaw(shuffled)
    assert len(law.phases)==32 and law.residual_bits==340
    checks = 0
    for _ in range(24):
        raw = tuple(rng.getrandbits(32) for _ in law.blocks)
        word = {abs(v):((x>>i)&1)^(v<0) for block,x in zip(law.blocks,raw) for i,v in enumerate(block)}
        total = 0
        for u,v,p,q in law.edges:
            val = law.edge_score(u,v,raw[u],raw[v])
            assert val==law.edge_score(v,u,raw[v],raw[u])
            word[abs(p)],word[abs(q)] = rng.randrange(2),rng.randrange(2)
            field = (1-2*(word[abs(p)]^(p<0)))+(1-2*(word[abs(q)]^(q<0)))
            total += 256+field*val//2
        assert total==literal_loss(shuffled,word)
        checks += len(rows)
    for i,phase in enumerate(law.phases):
        raw = [phase[s]^(rng.randrange(2)*MASK) for s in law.shores]
        assert law.majority(raw)==i and law.core_weight(raw)==1
    plain = TwistedWalshLaw(two_sheet_source(g,set(),SWAP))
    assert len(plain.phases)==448 and plain.actions==(IDENTITY,IDENTITY)
    return checks,len(law.phases)*len(law.edges),len(law.twisted)


def native(decorated):
    _,_,rows = fixture()
    rng = Random(227381+decorated)
    printed,name = scramble(rows,decorated,rng)
    law = TwistedWalshLaw.from_printed(printed)
    word = law.sample_exact(rng)
    old = {v:word[abs(name(v))]^(name(v)<0) for row in rows for v in map(abs,row)}
    loss = literal_loss(printed,word)
    assert loss==literal_loss(rows,old)==3*len(rows)//32
    factors,(lo,hi) = law.partition_factors(F(1,1<<2048))
    assert factors[2][1]==36 and lo==32 and hi/lo<=1+F(1,1<<2048)
    return len(printed),len(word),loss


if __name__=="__main__":
    print("orthogonal involution/phase tests and fixed-coordinate/phase counts",
          *orthogonal_involutions(),flush=True)
    print("base words, no-majority charges, squared kernels and deck orientations",*small_cover(),flush=True)
    print("shuffled clause scores, phase edges and cycle twists",*recovered(),flush=True)
    for decorated in (False,True):
        print("full microscopic rows, original names and native loss",decorated,*native(decorated),flush=True)
