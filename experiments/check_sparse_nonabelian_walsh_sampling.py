"""A two-chord dihedral Walsh source, checked in its original signed port coordinates."""

from collections import Counter
from itertools import combinations, product
from math import prod
from random import Random
from unittest.mock import patch

import networkx as nx

from check_recovering_signed_five_row_paths import literal_loss, scramble
from sampling_the_bipartite_hadamard_source import MASK, bent_phases, power_sum, relative_edge, transform
from sampling_walsh_sources_with_two_sheet_twists import transported_walsh_source
from walsh_transport_on_four_sheet_expanders import bit_permutation


def fixture():
    graph = nx.Graph()
    graph.add_edges_from(product(range(0, 12, 2), range(1, 12, 2)))
    reflection = tuple(z ^ (15 if z.bit_count() % 2 else 0) for z in bit_permutation((0,3,2,1)))
    rotation = bit_permutation((1,2,3,0))
    actions = {(2,9): reflection, (1,8): rotation}
    # Choose a spanning tree avoiding both marked edges. Their fundamental returns
    # are the two generators, even though the second edge is printed odd-to-even.
    plain = graph.copy()
    plain.remove_edges_from(actions)
    assert nx.is_connected(plain)
    return graph, actions


def compose(a, b):
    return tuple(a[j] for j in b)


def named_action(raw, action):
    """Apply a recovered signed coordinate map directly to the 32 individual named bits."""
    out = 0
    for dest, signed in enumerate(action):
        for twin in (0,1):
            bit = (raw >> (2*(abs(signed)-1)+twin)) & 1
            out |= (bit ^ (signed < 0)) << (2*dest+twin)
    return out


def group_control():
    _, actions = fixture()
    a, b = actions.values()
    identity = tuple(range(16))
    b2 = compose(b,b)
    assert compose(a,a) == compose(b2,b2) == identity and b2 != identity
    assert compose(a,compose(b,a)) == compose(b2,b) != b
    group = {identity}
    pending = [identity]
    while pending:
        x = pending.pop()
        for y in (a,b):
            z = compose(x,y)
            if z not in group:
                pending.append(z)
                group.add(z)
    assert len(group) == 8
    labels = [y for _,y in bent_phases()]
    fixed = []
    for gen in (a,b):
        signed = tuple(i+1 for i in gen)
        fixed.append({y for y in labels if named_action(y,signed) in (y,y^MASK)})
    assert tuple(map(len,fixed)) == (32,4) and not fixed[0] & fixed[1]
    assert min(sum(y not in f for f in fixed) for y in labels) == 1
    return len(group), tuple(map(len,fixed)), len(fixed[0] & fixed[1])


def minimum_control(rows, graph, actions):
    # With full sign blocks, every edge incident to a nonbent block costs at least 8.
    norms = Counter()
    maximizing_mate = {}
    all_bits = (1 << 16)-1
    for mask in range(1 << 15):
        transformed = transform([1-2*((mask >> i) & 1) for i in range(16)])
        norm = sum(map(abs,transformed))
        norms[norm] += 1
        if norm == 56:
            assert all(transformed)
            sign_word = sum(int(c<0) << i for i,c in enumerate(transformed))
            maximizing_mate[mask] = min(sign_word,sign_word^all_bits)
    assert norms.pop(64) == 448 and max(norms) == 56
    phases = bent_phases()
    # Compare the actual signs of all nonzero Fourier coefficients, including flips
    # of the coordinate used to select the projective representative.
    single_flips = {}
    for left,right in phases:
        label,dual = [sum(((word >> (2*i)) & 1) << i for i in range(16)) for word in (left,right)]
        for i in range(16):
            flipped = label^(1<<i)
            key = min(flipped,flipped^all_bits)
            assert key not in single_flips
            single_flips[key] = min(dual,dual^all_bits)
    assert len(single_flips) == 7168 and single_flips == maximizing_mate
    right_labels = [b for _, b in phases]
    assert min(min(d, 16-d) for a,b in combinations(right_labels,2)
               for d in ((a^b).bit_count()//2,)) == 4

    plain = graph.copy()
    plain.remove_edges_from(actions)
    assert nx.edge_connectivity(plain) >= 2
    poles = Counter()
    witness = None
    for phase in phases:
        label = [1-2*((phase[1] >> (2*i)) & 1) for i in range(16)]
        scores = tuple(4*abs(sum(label[i]*label[j] for i,j in enumerate(p))) for p in actions.values())
        poles[scores] += 1
        if scores == (64,16):
            witness = phase
    perfect_on_one = {scores:k for scores,k in poles.items() if 64 in scores}
    assert perfect_on_one == {(64,16):24, (64,0):8, (0,64):4}
    assert min(128-sum(scores) for scores in poles) == 48

    # Attain the lower bound on the actual named rows, using the twin half-differences
    # of the ordinary printer and choosing each of its two original ports.
    word = {}
    spins = [[1-2*((witness[v%2] >> (2*i)) & 1) for i in range(16)] for v in range(12)]
    for v, row in enumerate(spins):
        for i, s in enumerate(row):
            word[32*v+2*i+1],word[32*v+2*i+2] = int(s < 0),int(s > 0)
    for index, (u,v) in enumerate(sorted(tuple(sorted(e)) for e in graph.edges())):
        perm = actions.get((u,v),range(16))
        score = sum((-1)**((i&j).bit_count()%2)*spins[u][i]*spins[v][perm[j]]
                    for i,j in product(range(16),repeat=2))
        first = 32*12+2*index+1
        word[first], word[first+1] = int(score>0), int(score<0)
    attained = literal_loss(rows,word)
    assert attained == 3*len(rows)//32+48 == 6960
    return sum(norms.values())+448, len(single_flips), sum(poles.values()), perfect_on_one, attained


def ordinary_scores(rows, law, graph, actions):
    """Compare literal losses before and after decoding and fitting the vertex frames."""
    edges = sorted(tuple(sorted(edge)) for edge in graph.edges())
    origin = [{(abs(name)-1)//32 for name in block} for block in law.blocks]
    assert all(len(ids) == 1 for ids in origin)
    origin = [next(iter(ids)) for ids in origin]
    assert sorted(origin) == list(range(12)) and len(law.disputed) == 2
    rng = Random(426361)
    phases = bent_phases()
    port_tests = literal_rows = untwisted = 0
    needs_conversion = False
    for trial in range(12):
        phase = rng.choice(phases)
        chart = tuple(phase[side] ^ (MASK*rng.randrange(2)) if trial % 2 else rng.getrandbits(32)
                      for side in law.shores)
        raw = tuple(named_action(x,g) for x,g in zip(chart,law.to_native))
        word = {abs(v): ((x >> i) & 1) ^ (v < 0) for block,x in zip(law.blocks,raw)
                for i,v in enumerate(block)}
        delta = [[word[32*v+2*i+2] - word[32*v+2*i+1] for i in range(16)] for v in range(12)]
        ratios = []
        for u,v,p,q in law.edges:
            edge = tuple(sorted((origin[u],origin[v])))
            left,right = edge
            ix = edges.index(edge)
            first = 32*12+2*ix+1
            assert {abs(p),abs(q)} == {first,first+1}
            perm = actions.get(edge,range(16))
            expected = sum((-1)**((i & j).bit_count() % 2)*delta[left][i]*delta[right][perm[j]]
                           for i,j in product(range(16),repeat=2))
            recovered = law.edge_score(u,v,raw[u],raw[v])
            flat = power_sum(chart[u],chart[v])
            if (u,v) not in law.disputed:
                assert abs(expected) == abs(flat)
                untwisted += 1
                needs_conversion |= abs(law.edge_score(u,v,chart[u],chart[v])) != abs(flat)
            if abs(expected) != abs(flat):
                ratios.append(relative_edge(law.ratio,abs(expected))/relative_edge(law.ratio,abs(flat)))
            for bit0,bit1 in product(range(2),repeat=2):
                word[first],word[first+1] = bit0,bit1
                field = sum(1-2*(word[abs(s)] ^ (s<0)) for s in (p,q))
                score = 256+(bit1-bit0)*expected
                assert 256+field*recovered//2 == score
                if trial < 2:
                    assert literal_loss(rows[ix*2048:(ix+1)*2048],word) == score
                    literal_rows += 2048
                port_tests += 1
        assert law.correction(chart,raw) == prod(ratios)
    assert needs_conversion
    return port_tests,literal_rows,untwisted


def microscopic(rows, decorated):
    from sparse_nonabelian_walsh_gauges import SparseGroupWalshLaw
    rng = Random(561390+decorated)
    printed,rename = scramble(rows, decorated, rng)
    law = SparseGroupWalshLaw.from_printed(printed)
    assert len(law.disputed) == 2
    coins = []

    def two_trials(p, rng):
        assert law.floor**2 <= p <= 1
        coins.append(p)
        if len(coins) == 1:
            assert p < 1
            return False
        return True

    # Drive two possible branches while leaving the homogeneous sampler and private
    # conditional at their registered temperature. The exact acceptance formula is
    # checked independently against all original edge scores above.
    with patch("sampling_sparse_klein_walsh_returns.bernoulli", side_effect=two_trials):
        word = law.sample_with_edge_budget(2,rng)
    assert len(coins) == 2
    old = {v:word[abs(rename(v))] ^ (rename(v)<0) for row in rows for v in map(abs,row)}
    score = literal_loss(printed,word)
    assert literal_loss(rows,old) == score > 3*len(rows)//32
    assert len(word) == max(abs(v) for row in rows for v in row)+1+(10+3*decorated)*len(rows)
    assert all(abs(name) in word for row in printed for name in row)
    return len(printed),len(word),score


if __name__ == "__main__":
    from sparse_nonabelian_walsh_gauges import SparseGroupWalshLaw
    print("Dihedral order, generator fixed counts, common phases:",group_control(),flush=True)
    graph,actions = fixture()
    rows = transported_walsh_source(graph,actions)
    print("Sign blocks, single-flip mates, bent phases, single-chord pole counts and attained raw minimum:",
          minimum_control(rows,graph,actions),flush=True)
    law = SparseGroupWalshLaw(rows)
    print("Signed port choices, literal rows, agreeing edge scores:",
          ordinary_scores(rows,law,graph,actions),flush=True)
    for decorated in (False,True):
        print("Complete original native rows, named sites and loss; decorated =",decorated,
              microscopic(rows,decorated),flush=True)
