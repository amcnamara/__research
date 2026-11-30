"""Check actual protected folded rows, their grid minors, and full numbered completions."""

from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random

from check_eliminating_signed_quartets_on_a_numbered_sat_quotient import score_every_clause
from check_sat_loss_at_five_row_junctions import print_native
from connected_five_clause_folded_sat_fixture import marked_counts, numbered_rows, path_charts
from eliminating_signed_quartets_on_a_numbered_sat_quotient import (
    eliminate_quartets, minimum_degree_order, opposite_positive_pairs,
)
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from high_girth_tables_for_balanced_pivot_sources import optimal_word


EVEN_TRIPLES = (0,3,5,6)
PROTECTED = sum(1<<y for y in range(64) if y%8 in EVEN_TRIPLES and y//8 in EVEN_TRIPLES)


@lru_cache(None)
def chart_mask(forbidden):
    return sum(1<<y for y in range(64) if y%8 != forbidden[0] and y//8 != forbidden[1])


@lru_cache(None)
def left_cells(axes):
    cells = [0]*4
    for y in range(64):
        address = ((y>>axes[0])&1) + 2*((y>>(3+axes[1]))&1)
        cells[address] |= 1<<y
    return tuple(cells)


def prescribed_pair(domain,axes,positive):
    cells = left_cells(axes)
    diagonal = cells[0] | cells[3]
    forced = domain & (diagonal if positive else ~diagonal)
    optional = domain ^ forced
    highest = 1 << (domain.bit_length()-1)
    difference = optional & ~(PROTECTED|highest)
    assert difference and difference & forced == 0
    return difference,forced,optional


def alternative_signed_rows():
    domains = [chart_mask(c) for c in product(range(8),repeat=2)]
    axis_list = list(product(range(3),repeat=2))
    distinct = set()
    flips = Counter()
    for domain,axes,positive in product(domains,axis_list,(False,True)):
        difference,forced,optional = prescribed_pair(domain,axes,positive)
        for cell in left_cells(axes):
            assert (domain & cell & PROTECTED).bit_count() >= 1
        raw_flips = domain ^ difference
        assert raw_flips & forced == forced
        count = (raw_flips & optional).bit_count()
        assert count <= 9 and optional.bit_count() in (24,25)
        assert not difference >> (domain.bit_length()-1)
        flips[count] += 1
        distinct.add(difference)
    # Test every alternative forbidden pair, left projection and nonconstant signed
    # query. Allow the stored difference even if that chart could never print both names.
    false_sets = Counter()
    for domain,axes in product(domains,axis_list):
        cells = left_cells(axes)
        for mask in range(1,15):
            forced = domain & sum(c for j,c in enumerate(cells) if mask>>j&1)
            assert forced & PROTECTED
            false_sets[(domain,forced)] += 1
    comparisons = 0
    for difference in distinct:
        assert difference & PROTECTED == 0
        for (domain,forced),weight in false_sets.items():
            # Same-signed exterior literals would require difference=1 throughout.
            assert difference & forced != forced
            if difference & forced == 0:
                assert ((difference ^ domain) & forced) == forced
            comparisons += weight
    return len(distinct),dict(sorted(flips.items())),comparisons


def allowed_positions(clauses):
    forbidden = []
    for row in clauses:
        names = sorted(map(abs,row))
        forbidden.append(sum(1<<names.index(abs(v)) for v in row if v<0))
    return chart_mask(tuple(forbidden))


def chart_axes(clauses,question):
    return tuple(sorted(map(abs,row)).index(v) for row,v in zip(clauses,question))


def grid_packet(cores,seed):
    rows = path_charts(cores)
    side = len(rows)
    vertices = list(product(range(side),repeat=2))
    rng = Random(seed)
    charts = {v:tuple(rows[i] for i in v) for v in vertices}
    canonical = {}
    for v,clauses in charts.items():
        domain = allowed_positions(clauses)
        canonical[v] = rng.getrandbits(64) & (domain^(1<<(domain.bit_length()-1)))
    frames = []
    edges = []
    incident = set()
    for v in vertices:
        for axis in range(2):
            if v[axis]+1 == side:
                continue
            w = list(v)
            w[axis] += 1
            w = tuple(w)
            black,white = (v,w) if sum(v)%2==0 else (w,v)
            question = tuple(min(set(map(abs,a)) & set(map(abs,b)))
                             for a,b in zip(charts[black],charts[white]))
            choices = []
            for central,positive in ((black,True),(white,False)):
                domain = allowed_positions(charts[central])
                axes = chart_axes(charts[central],question)
                delta,forced,optional = prescribed_pair(domain,axes,positive)
                a,b = canonical[central],canonical[central]^delta
                assert a != b and (a|b) & ~domain == 0
                assert max(a,b) < 1<<(domain.bit_length()-1)
                assert ((a^b^domain)&forced) == forced
                assert ((a^b^domain)&optional).bit_count() <= 9
                choices.append((central,a,b))
            left,right = divmod((2*len(frames))%225,15)
            slots = {2*left:0,2*left+1:2,30+2*right:1,31+2*right:3}
            fresh = iter(range(4,60))
            frame = []
            for j in range(60):
                center,a,b = choices[j>=30]
                index = slots[j] if j in slots else next(fresh)
                frame.append(((center,a if j%2==0 else b,index),(-1)**(j%2)))
            assert len({key[-1] for key,_ in frame}) == 60
            incident.update(key for key,_ in frame)
            frames.append(frame)
            edges.append(((black,canonical[black],0),(white,canonical[white],1)))
    keys = sorted(incident)
    names = list(range(1,len(keys)+1))
    rng.shuffle(names)
    signed = {key:name*rng.choice((-1,1)) for key,name in zip(keys,names)}
    inventory = []
    for frame in frames:
        entries = tuple(signed[key]*s for key,s in frame)
        inventory += [(entries,1),(tuple(-v for v in entries),1)]
    grid_edges = [(abs(signed[b]),abs(signed[w])) for b,w in edges]
    coordinates = {abs(name):key[0] for key,name in signed.items()}
    return inventory,grid_edges,side,coordinates


def filled_width(counts,order):
    graph = {v:set() for v in order}
    for scope,weights in counts.items():
        if weights[0] != weights[1]:
            for v in scope:
                graph[v].update(set(scope)-{v})
    width = 0
    for v in order:
        adjacent = graph.pop(v)
        width = max(width,len(adjacent))
        for w in adjacent:
            graph[w].update(adjacent-{w})
            graph[w].remove(v)
    return width


def grid_words():
    totals = Counter()
    widths = []
    for cores in (2,3,5,8,12):
        inventory,edges,r,coordinates = grid_packet(cores,95206+cores)
        counts = marked_counts(inventory,1)
        joined = set()
        for scope,weights in counts.items():
            assert len(weights) == 1
            joined.update((a,b) for a in scope for b in scope if a!=b)
        assert all((a,b) in joined for a,b in edges)
        assert len(edges) == 2*r*(r-1)
        sites = {v for scope in counts for v in scope}
        order = minimum_degree_order(counts,sites)
        width = filled_width(counts,order)
        assert width >= r-1
        widths.append((r,width))
        totals["actual grid adjacencies"] += len(edges)
        totals["signed marked scopes"] += len(counts)
        for t in range(2,r+1):
            prices = [0]*t
            total_weight = 0
            total_span = 0
            for scope,weights in counts.items():
                weight = sum(weights.values())*(1+sum(scope)%37)
                ys = [coordinates[v][1] for v in scope]
                lo,hi = min(ys),max(ys)
                assert hi-lo <= 2
                total_weight += weight
                total_span += weight*(hi-lo)
                for shift in range(t):
                    if (lo+shift)//t != (hi+shift)//t:
                        prices[shift] += weight
            assert sum(prices) == total_span and t*min(prices) <= 2*total_weight
            totals["weighted shifted cuts"] += len(prices)
        if cores > 5:
            continue
        rows = numbered_rows(inventory,1)
        all_sites = {abs(v) for frame,_ in inventory for v in frame}
        equations = [(abs(a),abs(b),1^(a<0)^(b<0)) for p,a,b in rows if p>0]
        word,algebraic = opposite_positive_pairs(all_sites,equations,counts,require_floor=False)
        recorded = 0
        for j in range(len(inventory)):
            left,right = divmod(j%225,15)
            raw = rows[30*j+left][1:]+rows[30*j+15+right][1:]
            recorded += (sum(word[abs(v)]^(v<0) for v in raw)%2 != 1)
        assert recorded == algebraic
        # A private partner occurring only once can make its whole elimination message
        # constant. These actual sparse packets distinguish table simplification from width.
        numeric = eliminate_quartets(counts,order,7)
        assert numeric.loss == 0 and numeric.width <= 7
        for flip,decorated in product((0,1),(False,True)):
            raw = optimal_word(rows,{v:b^flip for v,b in word.items()})
            assert all(any(raw[abs(a)] == int(a>0) for a in row) for row in rows)
            _,_,blocks = print_native(rows,decorated)
            flat = [row for block in blocks for row in block]
            full = lift_named_word(rows,raw,decorated)
            assert score_every_clause(flat,full) == 0
            totals["zero-loss physical words"] += 1
            totals["individual physical clauses"] += len(flat)
            totals["individual original clauses"] += len(rows)
    return widths,dict(totals)


def path_congestion():
    tested = 0
    for d in (2,3,4):
        for r in range(2,6 if d==2 else 4):
            vertices = list(product(range(r),repeat=d))
            congestion = Counter()
            for a,b in product(vertices,repeat=2):
                path = [a]
                for i in range(d):
                    step = 1 if a[i] < b[i] else -1
                    for k in range(a[i]+step,b[i]+step,step):
                        path.append((*b[:i],k,*a[i+1:]))
                assert path[-1] == b
                congestion.update(set(path))
            assert max(congestion.values()) <= d*r**(d+1)
            tested += len(vertices)**2
    return tested


@lru_cache(None)
def exact_width(graph):
    if len(graph) <= 1:
        return 0
    answer = len(graph)-1
    for v,neighbors in enumerate(graph):
        degree = neighbors.bit_count()
        if degree >= answer:
            continue
        smaller = []
        for w,row in enumerate(graph):
            if w == v:
                continue
            if row>>v&1:
                row |= neighbors & ~(1<<w)
            smaller.append((row & ((1<<v)-1)) | ((row>>(v+1))<<v))
        answer = min(answer,max(degree,exact_width(tuple(smaller))))
    return answer


def exact_deletion_prices():
    stats = Counter()
    for height,width in ((2,2),(2,3),(3,3)):
        n = height*width
        edges = [(i,j) for i in range(n) for j in range(i+1,n)
                 if abs(i//width-j//width)+abs(i%width-j%width) == 1]
        weights = [1+(13*a+7*b)%23 for a,b in edges]
        prices = [sum(weights)]*(min(height,width)+1)
        min_count = [len(edges)]*len(prices)
        for retained in range(1<<len(edges)):
            graph = [0]*n
            paid = 0
            for i,(a,b) in enumerate(edges):
                if retained>>i&1:
                    graph[a] |= 1<<b
                    graph[b] |= 1<<a
                else:
                    paid += weights[i]
            structural = exact_width(tuple(graph))
            lost = len(edges)-retained.bit_count()
            assert min(height,width) <= structural+lost
            for b in range(structural,len(prices)):
                prices[b] = min(prices[b],paid)
                min_count[b] = min(min_count[b],lost)
            stats["exact subgraph widths"] += 1
        assert prices[0] == sum(weights) and prices[-1] == 0
        assert min_count[1] == len(edges)-(n-1)
        # A graph has treewidth <=1 exactly when it is a forest. Compute an
        # independent optimum by selecting a maximum-weight spanning tree.
        groups = {v:{v} for v in range(n)}
        kept = 0
        for weight,(a,b) in sorted(zip(weights,edges),reverse=True):
            if groups[a] is groups[b]:
                continue
            merged = groups[a]|groups[b]
            for v in merged:
                groups[v] = merged
            kept += weight
        assert prices[1] == sum(weights)-kept
        assert all(p >= min(weights)*max(0,min(height,width)-b) for b,p in enumerate(prices))
        stats["exact width budgets"] += len(prices)
    for u in range(2,65):
        r = 7**(u-2)
        assert 16*r-(4**u//2+1) >= u
        for b in (1,7,64,1009):
            side = 1
            while side**(u-1) < 4*u*(b+1):
                side += 1
            assert side**(u-1)-2*u*(b+1) >= side**(u-1)//2
            stats["tiling and reserve budgets"] += 1
    return dict(stats)


if __name__ == "__main__":
    print("right-name differences, optional flips, alternate signed row comparisons",alternative_signed_rows(),flush=True)
    print("literal grid widths and physical words",grid_words(),flush=True)
    print("ordered coordinate paths",path_congestion(),flush=True)
    print("signed deletion budget controls",exact_deletion_prices(),flush=True)
