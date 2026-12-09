"""Check the two-word planar order, measured fields, connected lanes, and both literal files."""
from itertools import product
from pathlib import Path
from random import Random
from struct import iter_unpack
from tempfile import TemporaryDirectory

import networkx as nx

from bank_conflicts_on_received_numbered_sat_stars import numbered_bank_pair
from charging_active_cycles_when_choosing_numbered_sat_banks import conditional_numbered_pair
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_received_rectangles_on_corrupted_signed_sat_rows import original_costs, full_scores
from matching_individual_pairs_on_linear_signed_sat_stars import CoupledLoss
from matching_projected_tables_on_numbered_sat_squares import matched_numbered_pair
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from planar_frustration_on_recovered_sat_pairs import planar_numbered_file, priced_exteriors
from sweeping_planar_orders_for_two_native_sat_words import (
    active_instance, balanced_separator, best_native_prefix, ordered_numbered_file, pivot_options, planar_order, sweep,
)


def connected_lanes(copies=1, repeats=30):
    """Producer only. Connect every frustrated square by paid bridges and break all minimum ties."""
    fresh=116*copies+1
    def filler():
        nonlocal fresh
        value=(fresh,fresh+1,0,0)
        fresh+=2
        return value
    commons=[filler() for t in range(copies)]
    groups=[]
    for t in range(copies):
        for j in range(4):
            entries=[]
            for l in range(29):
                a=116*t+4*l+1
                pos=(j-l)%4
                u,v=[(a,a+1),(a+1,a+2),(a+2,a+3),(a,a+3)][pos]
                entries.append((u,v,int(pos==0),(u-a)%2))
            groups.append((entries+[commons[t]],repeats))
            extra=[item for item in entries if not item[2]]+[commons[t]]
            if t>0:
                extra.append(commons[t-1])
            while len(extra)<30: extra.append(filler())
            groups.append((extra,6))
        links=[]
        for l in range(29):
            a=116*t+4*l+1
            if a+4<=116*copies:
                links.append((a+3,a+4,0,1))
            else: links.append(filler())
        groups.append((links+[commons[t]],6))
    rows=[]
    p=fresh
    for roster,count in groups:
        for k in range(count):
            for j,(u,v,y,shore) in enumerate(roster):
                n=int(j>=15)
                c=1^(k%2)^y^n
                rows.append((-p if n else p,-u if c*shore else u,-v if c*(1-shore) else v))
            p+=1
    return rows


def fixed_scores(active, bits):
    return tuple(sum(all((bits[abs(lit)]^c)==int(lit<0) for lit in pair) for pair in active)
                 for c in (0,1))


def exhaustive_prices():
    rng = Random(61920)
    cases = positions = words = 0
    for graph in (nx.path_graph(5),nx.complete_graph(4),nx.ladder_graph(3),nx.wheel_graph(7)):
        edges = sorted((a+1,b+1) for a,b in graph.edges())
        for _ in range(64):
            active = []
            for a,b in edges:
                for _ in range(1+rng.randrange(6)):
                    active.append((rng.choice((-a,a)),rng.choice((-b,b))))
            rows = [(100,a,b) for a,b in active]
            host,counts,fields,seed,cost,conflict = active_instance(rows,{100:0})
            assert 3*cost<=len(active)+conflict
            vertices = sorted(host)
            optimum = min(sum(fixed_scores(active,dict(zip(vertices,word))))
                          for word in product(range(2),repeat=len(vertices)))
            assert optimum==cost
            words += 1<<len(vertices)
            shuffled = vertices.copy()
            rng.shuffle(shuffled)
            for order in (planar_order(host),shuffled):
                trial = sweep(host,counts,fields,seed,cost,conflict,order)
                bits = seed.copy()
                past = set()
                best = fixed_scores(active,bits)
                width = 0
                for v in order:
                    past.add(v)
                    bits[v] ^= 1
                    w = sum(int((u in past)!=(v in past))*data['weight'] for u,v,data in host.edges(data=True))
                    width = max(width,w)
                    values = fixed_scores(active,bits)
                    if (max(values),sum(values))<(max(best),sum(best)):
                        best=values
                assert trial.cutwidth==width and trial.fixed_costs==best==fixed_scores(active,trial.exterior)
                assert trial.field_bound==max(abs(sum((1 if lit>0 else -1) for pair in active
                                                      for lit in pair if abs(lit)==v)) for v in host)
                positions+=len(order)+1
            cases+=1
    print('Signed objectives',cases,'site words',words,'prefixes against direct literal scoring',positions,flush=True)


def separator_checks():
    count = 0
    for g in nx.graph_atlas_g():
        if len(g)<1 or not nx.is_connected(g) or not nx.check_planarity(g)[0]:
            continue
        sep = balanced_separator(g)
        assert len(sep)**2<=12*len(g)
        assert all(2*len(part)<=len(g) for part in nx.connected_components(g.subgraph(set(g)-sep)))
        assert sorted(planar_order(g))==sorted(g)
        count+=1
    grid_widths = []
    for side in (4,8,12,16):
        host=nx.convert_node_labels_to_integers(nx.grid_2d_graph(side,side))
        order=planar_order(host)
        past=set()
        boundary=width=0
        for v in order:
            boundary+=sum(-1 if u in past else 1 for u in host[v])
            width=max(width,boundary)
            past.add(v)
        assert width <= 48*side
        grid_widths.append(width)
    print('Verified all',count,'connected planar atlas graphs; unweighted square-grid sweep widths',grid_widths,flush=True)


def relabel(rows,seed):
    rng=Random(seed)
    names=sorted({abs(v) for _,a,b in rows for v in (a,b)})
    shuffled=names.copy()
    rng.shuffle(shuffled)
    mapping=dict(zip(names,shuffled))
    def f(lit):
        return mapping[abs(lit)]*(1 if lit>0 else -1)
    out=[]
    for j in range(0,len(rows),30):
        star=[(p,f(a),f(b)) for p,a,b in rows[j:j+30]]
        rng.shuffle(star)
        out+=star
    return out


def lane_trials(rows):
    _, earlier = priced_exteriors(rows)
    previous={tuple(sorted(original_costs(rows,t.bits))) for t in earlier}
    observed=[]
    names={abs(v) for _,a,b in rows for v in (a,b)}
    for label,gauge,z in pivot_options(rows,6):
        if label!='observed':
            continue
        graph,counts,fields,seed,price,conflict = active_instance(rows,z)
        for kind,order in (('sorted',sorted(graph)),('separator',planar_order(graph))):
            t=sweep(graph,counts,fields,seed,price,conflict,order)
            bits=dict.fromkeys(names,0)
            bits.update(t.exterior)
            observed.append((gauge,kind,t.minimum_sum,t.cutwidth,t.field_bound,t.fixed_costs,original_costs(rows,bits)))
    return previous,observed


def large_checks():
    for size in (1,2,4):
        rows=connected_lanes(size)
        old,records=lane_trials(rows)
        assert old=={(0,435*size)}
        assert all(16*max(r[-1])<45*150*size for r in records)
        print('Positive-bridge square chain',size,'old',old,'observed sweep records',records,flush=True)


def native_files(folder, seed):
    rows=connected_lanes(1)
    if seed is not None:
        rows=relabel(rows,seed)
    old,records=lane_trials(rows)
    assert old=={(0,435)}
    previous=None
    for decorated in (False,True):
        path=folder/f'order-{seed}-{int(decorated)}.rows'
        digest=write_native(path,rows,decorated)
        tag,trial,out=ordered_numbered_file(path)
        wire=PackedNative(path)
        printed=tuple(iter_unpack('<iii',wire.rows))
        def direct(results):
            return tuple(sum(not any(word[abs(l)]==int(l>0) for l in row) for row in printed)
                         for word,_ in results)
        def rescore(bits):
            return direct(tuple(wire.word(bits,f) for f in (0,1)))
        received=wire.raw.rows
        _,_,parent=planar_numbered_file(path)
        values={'ordered':direct(out),'pure join and flips':direct(parent)}
        all_names = sorted({abs(v) for _,a,b in received for v in (a,b)})
        plain = []
        for label,gauge,z in pivot_options(received,6):
            host,counts,fields,minimum_cut,_,_ = active_instance(received,z)
            initial = dict.fromkeys(all_names,0)
            initial.update(minimum_cut)
            bits,computed,step = best_native_prefix(received,initial,all_names)
            actual = rescore(bits)
            assert actual == computed
            plain.append((label,gauge,actual,step))
        if seed is None:
            assert any(cost==(0,0) for _,_,cost,_ in plain)
        else:
            assert [cost for _,_,cost,_ in plain]==[(435,0),(435,0),(435,0),(429,429)]
        values['all native name prefixes'] = plain
        assert sorted(values['pure join and flips'])==[0,435]
        for name,solver in (('full fork',lambda pp:matched_numbered_pair(pp,4)),
                            ('bank',numbered_bank_pair),('active cycles',conditional_numbered_pair)):
            values[name]=full_scores(printed,solver(printed))
        names={abs(v) for _,a,b in received for v in (a,b)}
        banks=[[[(a,b) for pv,a,b in received[j:j+30] if (pv<0)==s] for s in (False,True)]
               for j in range(0,len(received),30)]
        for reverse in (False,True):
            law=CoupledLoss(banks,names,{})
            if reverse:
                law.roots.reverse()
            bits,_,_,_=law.fill(False)
            values['reverse product' if reverse else 'forward product']=rescore(bits)
        assert 16*max(values['ordered'])<45*150
        print('Verified labels',seed,'rows',len(printed),digest,'selected',tag,trial.fixed_costs,values,
              'both observed frames',records,flush=True)
        assert previous is None or values==previous
        previous=values


if __name__=='__main__':
    exhaustive_prices()
    separator_checks()
    large_checks()
    with TemporaryDirectory() as folder:
        for seed in (None,9281):
            native_files(Path(folder),seed)
