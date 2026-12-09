"""Check input-only planar signed-pair repair and its original two-word verifier."""
from itertools import product
from pathlib import Path
from random import Random
from struct import iter_unpack
from tempfile import TemporaryDirectory

import networkx as nx

from check_corrupted_sat_rectangle_votes_and_cycles import inconsistent_cycle, tree_exteriors
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_received_rectangles_on_corrupted_signed_sat_rows import full_scores
from bank_conflicts_on_received_numbered_sat_stars import numbered_bank_pair
from charging_active_cycles_when_choosing_numbered_sat_banks import conditional_numbered_pair
from global_exterior_cuts_on_balanced_pivot_rows import global_word
from matching_individual_pairs_on_linear_signed_sat_stars import CoupledLoss
from matching_projected_tables_on_numbered_sat_squares import matched_numbered_pair
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from planar_frustration_on_recovered_sat_pairs import (
    PairSurface, active_rows, balance_components, factor_frame, planar_numbered_file, priced_exteriors,
)
from recovering_sat_rows_from_pivot_pair_rectangles import integrate, observations, rectangle_predictions


def signed_cost(active, bits, flip):
    return sum((bits[abs(a)] ^ flip) == int(a < 0) and (bits[abs(b)] ^ flip) == int(b < 0)
               for a, b in active)


def finite_controls():
    graphs = [nx.cycle_graph(4), nx.complete_graph(4), nx.ladder_graph(3),
              nx.Graph([(0,1),(1,2),(2,0),(2,3),(4,5),(5,6),(6,7),(7,4)])]
    rng = Random(5041)
    checked = balances = assignments = 0
    for graph in graphs:
        edges = sorted(tuple(sorted((u+1,v+1))) for u,v in graph.edges())
        surface = PairSurface(edges)
        names = sorted(surface.graph)
        for mask in range(1 << len(edges)):
            active, counts = [], {}
            for j,(a,b) in enumerate(edges):
                bit = (mask >> j) & 1
                side = rng.randrange(1,6)
                count = [rng.randrange(3)] * 2
                count[bit] += side if checked % 3 else 0
                counts[a,b] = count
                for parity,n in enumerate(count):
                    for _ in range(n):
                        s = rng.randrange(2)
                        active.append((-a if s else a, -b if 1^s^parity else b))
            bits, cost = surface.minimum(counts)
            best = min(sum(counts[e][1 ^ word[e[0]-1] ^ word[e[1]-1]] for e in edges)
                       for word in product(range(2),repeat=len(names)))
            assert cost == best == sum(signed_cost(active,bits,c) for c in (0,1))
            result = balance_components(bits,counts,active)
            graph2 = nx.Graph()
            graph2.add_nodes_from(names)
            graph2.add_edges_from(e for e in edges if counts[e][0]!=counts[e][1])
            cc = list(nx.connected_components(graph2))
            minimax = len(active)
            for flips in product(range(2),repeat=len(cc)):
                other = {v:bits[v]^flip for flip,component in zip(flips,cc) for v in component}
                values = [signed_cost(active,other,c) for c in (0,1)]
                assert sum(values)==cost
                minimax = min(minimax,max(values))
                balances += 1
            assert minimax==max(signed_cost(active,result,c) for c in (0,1))
            assignments += 1<<len(names)
            checked += 1
    try:
        PairSurface(nx.complete_bipartite_graph(3,3).edges())
    except ValueError as exc:
        assert 'nonplanar' in str(exc)
    else:
        raise AssertionError("a nonplanar graph passed the embedding check")
    print('Weighted signed tables',checked,'exhaustive site words',assignments,
          'component orientations',balances,flush=True)


def grid_rows(side, damaged, seed=7103, separated=False):
    """Producer only. A square grid with equal edge multiplicities and a common received pair."""
    assert side>=4 and side%2==0
    rng = Random(seed)
    def name(i,j):
        return 1+(side+1)*i+j
    first_free = (side+1)**2+1
    def extra():
        nonlocal first_free
        pair = first_free,first_free+1
        first_free += 2
        return pair
    common = extra()
    groups = []
    labels = {common:0}
    for direction,phase in product((0,1),repeat=2):
        edges = []
        for i in range(side+(direction==1)):
            for j in range(side+(direction==0)):
                if (i if direction==0 else j)%2!=phase:
                    continue
                a = name(i,j)
                b = name(i+(direction==0),j+(direction==1))
                edge = (a,b)
                if separated:
                    # A dual path between two nonadjacent, strictly interior faces.
                    labels[edge] = int(direction==0 and i==1 and 2<=j<=side-2)
                else:
                    labels[edge] = i%2 if direction==1 else 0
                edges.append(edge)
        for start in range(0,len(edges),15):
            block = edges[start:start+15]
            while len(block)<15:
                filler = extra()
                block.append(filler)
                labels[filler] = rng.randrange(2)
            local = [extra() for _ in range(14)]
            ones = min(14, 15-sum(labels[e] for e in block))
            for j,e in enumerate(local):
                labels[e] = int(j<ones)
            groups.append(block+[common]+local)
    sites = list(range(1,first_free))
    rng.shuffle(sites)
    rename = dict(enumerate(sites,1))
    rows = []
    for i,block in enumerate(groups):
        by_bit = [[e for e in block if labels[e]==b] for b in (0,1)]
        for b in by_bit:
            rng.shuffle(b)
        take = len(by_bit[1])//2
        negative = set(by_bit[1][:take]+by_bit[0][:15-take])
        for j in range(6):
            pivot = first_free+6*i+j
            z = j%2
            wrong = block[j] if damaged else None
            given = {e:z ^ labels[e] ^ (e==wrong) for e in block}
            equal = {e:given[e] != int(e in negative) for e in block}
            signs = {}
            for bank in (False,True):
                same = [e for e in block if (e in negative)==bank and equal[e]]
                assert len(same)>=6
                rng.shuffle(same)
                for k,e in enumerate(same):
                    signs[e] = (int(k>=len(same)//2),)*2
            order = block.copy()
            rng.shuffle(order)
            for e in order:
                if e in signs:
                    a,b = signs[e]
                else:
                    a = rng.randrange(2)
                    b = a^1
                u,v = map(rename.get,e)
                rows.append((-pivot if e in negative else pivot,-u if a else u,-v if b else v))
    return rows



def square_lanes(copies):
    """One unavoidable bad difference per lane, with all unflipped loss on the same orientation."""
    rows = []
    common = 116*copies+1,116*copies+2
    first_pivot = common[1]+1
    for tile in range(copies):
        for group in range(4):
            supports = []
            for lane in range(29):
                a = 116*tile+4*lane+1
                square = [(a,a+1),(a+1,a+2),(a+2,a+3),(a,a+3)]
                pos = (group-lane)%4
                e = square[pos]
                supports.append((e,int(pos==0),int((e[0]-a)%2)))
            supports.append((common,0,0))
            for copy in range(6):
                pivot = first_pivot+24*tile+6*group+copy
                z = copy%2
                for j,((u,v),y,shore_u) in enumerate(supports):
                    neg = int(j>=15)
                    equal_at = 1 ^ z ^ y ^ neg
                    su, sv = equal_at*shore_u, equal_at*(1-shore_u)
                    rows.append((-pivot if neg else pivot,-u if su else u,-v if sv else v))
    return rows


def lane_checks():
    for copies in (1,2,5):
        rows = square_lanes(copies)
        _, candidates = priced_exteriors(rows)
        for trial in candidates:
            groups = [rows[j:j+30] for j in range(0,len(rows),30)]
            values = []
            for c in (0,1):
                values.append(sum(min(sum((trial.bits[abs(a)]^c)==int(a<0) and
                                          (trial.bits[abs(b)]^c)==int(b<0)
                                          for p,a,b in star if (p<0)==s)
                                      for s in (False,True)) for star in groups))
            if trial.method=='active':
                assert trial.minimum==87*copies and max(values)<=3*((29*copies+1)//2)
            else:
                assert values==[87*copies,0]
        print('Square lanes',29*copies,'pivots',24*copies,'ordinary unbalanced',87*copies,0,
              'both certified',3*((29*copies+1)//2),flush=True)

def grid_checks():
    for side in (4,10,14,30):
        for damaged in (False,True):
            rows = grid_rows(side,damaged)
            count = len(rows)//30
            changed, trials = priced_exteriors(rows)
            assert changed == count*damaged
            exact = 3*side**2
            assert [t.minimum for t in trials if t.method=='repaired']==[exact,exact]
            active = [t.minimum for t in trials if t.method=='active']
            assert 2*min(active)<=exact+changed and 16*min(active)<45*count
            assert exact>45*count/16 or side==4
            print('Grid side',side,'pivots',count,'corrupted incidences',changed,
                  'minimum repaired',exact,'active',active,flush=True)


def cheap_face_join(surface, demands):
    """Pair adjacent odd faces. The tested nonbridge edges all have the same received weight."""
    edges = surface.edges
    needed = set()
    for e,(u,v) in zip(edges,surface.dual):
        if demands[e] and u!=v:
            needed.symmetric_difference_update((u,v))
    dual = nx.Graph()
    for index,(u,v) in enumerate(surface.dual):
        if u!=v and u in needed and v in needed:
            dual.add_edge(u,v,index=index)
    matching = nx.max_weight_matching(dual,maxcardinality=True)
    if 2*len(matching)!=len(needed):
        return None
    at = {dual[u][v]['index'] for u,v in matching}
    amended = {e:demands[e] ^ (index in at) for index,e in enumerate(edges)}
    bits = {}
    for component in nx.connected_components(surface.graph):
        root = min(component)
        bits[root] = 0
        for a,b in nx.bfs_edges(surface.graph,root):
            bits[b] = bits[a] ^ amended[tuple(sorted((a,b)))]
    assert all(bits[a]^bits[b]==s for (a,b),s in amended.items())
    return bits


def raw_replay(folder,kind,rows):
    pcount = len(rows)//30
    before = None
    for decorated in (False,True):
        path = folder/f'{kind}-{int(decorated)}.rows'
        digest = write_native(path,rows,decorated)
        changed, candidate, output = planar_numbered_file(path)
        wire = PackedNative(path)
        raw = wire.raw.rows
        printed = tuple(iter_unpack('<iii',wire.rows))
        def claimed_scores(bits, fixed=None):
            return tuple(word.score(wire.rows) for flip in (0,1)
                         for word,_ in (wire.word(bits,flip,fixed_pivots=fixed),))
        scores = tuple(sum(all(word[abs(v)]!=int(v>0) for v in row) for row in printed)
                       for word,_ in output)
        assert scores==tuple(c for _,c in output)
        values = {'planar':scores}
        _, candidates = priced_exteriors(raw)
        certificates = []
        for t in candidates:
            fixed = claimed_scores(t.bits,t.pivot_bits)
            opt = claimed_scores(t.bits)
            if t.method=='active':
                assert sum(fixed)==t.minimum
            certificates.append((t.method,t.gauge,t.minimum,fixed,opt))
        bp,be,h = observations(raw)
        corrected,_,_ = rectangle_predictions(bp,be,h,6)
        try:
            integrate(corrected)
        except ValueError as exc:
            assert 'do not integrate' in str(exc)
        else:
            raise AssertionError('frustrated exterior signs integrated')
        z,y = factor_frame(bp,be,corrected)
        surface = PairSurface(be)
        matches = [cheap_face_join(surface,{e:b^c for e,b in y.items()}) for c in (0,1)]
        costs = [claimed_scores(x) for x in matches if x]
        values['adjacent odd faces'] = min(costs,key=lambda a:(max(a),sum(a))) if costs else None
        if kind=='corridor':
            assert not costs
        words = list(tree_exteriors(raw))
        values['uncorrected spanning tree'] = min(map(claimed_scores,words),key=lambda a:(max(a),sum(a)))
        for method,reader in (('full fork',lambda p:matched_numbered_pair(p,4)),
                              ('conflict bank',numbered_bank_pair),('active cycles',conditional_numbered_pair)):
            values[method] = full_scores(printed,reader(printed))
        names = set(surface.graph)
        all_cut=global_word(raw,set(bp))
        values['all-edge cut'] = None if all_cut is None else claimed_scores({v:all_cut.word[v] for v in names})
        banks = [[[(a,b) for p,a,b in raw[30*i:30*i+30] if (p<0)==neg] for neg in (False,True)]
                 for i in range(pcount)]
        for reverse in (False,True):
            law = CoupledLoss(banks,names,{})
            if reverse:
                law.roots.reverse()
            bits,_,_,_=law.fill(False)
            values['reverse order' if reverse else 'forward order']=claimed_scores(bits)
        assert 16*max(scores)<45*pcount
        print('Complete native',kind,len(printed),digest,'P',pcount,'changed',changed,
              'selected',candidate.method,candidate.gauge,values,certificates,flush=True)
        assert before is None or before==values
        before = values


if __name__=='__main__':
    finite_controls()
    grid_checks()
    with TemporaryDirectory() as folder:
        root = Path(folder)
        lane_checks()
        raw_replay(root,'square-lanes',square_lanes(1))
        raw_replay(root,'even-cycle',inconsistent_cycle())
        raw_replay(root,'frustrated-grid',grid_rows(10,True))
        raw_replay(root,'corridor',grid_rows(10,True,separated=True))
