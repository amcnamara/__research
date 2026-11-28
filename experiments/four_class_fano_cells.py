"""Compile coherent Fano boundary costs into exact or nearest plane Ising cells."""

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import lcm, prod
from pathlib import Path
from random import Random

from high_load_fano_ports import PrintedSharing, available_packets, graph_components
from shared_fano_nae_exteriors import minimum_orientation, wire_packets


def sign(value):
    return (value > 0) - (value < 0)


def coefficient(table, subset):
    return F(sum(v*prod(s[i] for i in subset) for s,v in table.items()),len(table))


@dataclass
class Cell:
    constant: F
    pairs: dict
    spokes: tuple
    defect: F

    def energy(self, spins):
        pairs = sum(value*spins[i]*spins[j] for (i,j),value in self.pairs.items())
        return self.constant + pairs - abs(sum(h*s for h,s in zip(self.spokes,spins)))


def compile_cell(table, planar):
    n = len(next(iter(table)))
    assert 1 <= n <= 4 and len(table) == 2**n
    assert all(v == table[tuple(-x for x in s)] for s,v in table.items())
    pairs = {edge:coefficient(table,edge) for edge in combinations(range(n),2)}
    q = coefficient(table,range(4)) if n == 4 else F(0)
    target = q
    spokes = [F(0)]*n
    if n == 4 and planar:
        u,v = pairs[0,2],pairs[1,3]
        target = sign(u*v)*min(abs(u),abs(v))
        if target:
            small,large = sorted(((0,2),(1,3)),key=lambda edge: abs(pairs[edge]))
            for edge,weight in ((small,2*abs(target)), (large,abs(target)+abs(pairs[large]))):
                i,j = edge
                spokes[i],spokes[j] = weight,-sign(pairs[edge])*weight
    elif q:
        spokes = [2*abs(q)]*4
        spokes[3] *= sign(q)
    absolute = {s:abs(sum(h*x for h,x in zip(spokes,s))) for s in table}
    for edge in pairs:
        pairs[edge] += coefficient(absolute,edge)
    if planar and n == 4:
        assert not (pairs[0,2] and pairs[1,3])
        assert not any(spokes) or (not pairs[0,2] and not pairs[1,3])
    result = Cell(coefficient(table,())+coefficient(absolute,()),
                  {e:j for e,j in pairs.items() if j},tuple(spokes),abs(q-target))
    assert all(result.energy(s) == value+(target-q)*prod(s) for s,value in table.items())
    return result


def compile_paired_cells(total_table):
    """Realize one even four-sign table in two disks with the same boundary order."""
    u = coefficient(total_table, (0, 2))
    v = coefficient(total_table, (1, 3))
    q = coefficient(total_table, range(4))
    v1, v2 = (v+q)/2, (v-q)/2
    u1 = max(abs(v1), u+abs(v2))
    u2 = u-u1
    # The two disk quartics are v1 and -v2. Leave all rim terms in the first.
    second = {s: u2*s[0]*s[2] + v2*s[1]*s[3] - v2*prod(s) for s in total_table}
    first = {s: value-second[s] for s, value in total_table.items()}
    cells = compile_cell(first, True), compile_cell(second, True)
    assert all(cell.defect == 0 for cell in cells)
    return cells


def sharing_components(model):
    labels = graph_components([(j.left,j.right) for j in model.joins])
    groups = defaultdict(list)
    for j in model.joins:
        groups[labels[j.left]].append(j)
    return list(groups.values())


def table_for(joins, roots):
    result = {}
    for spins in product((1,-1),repeat=len(roots)):
        values = dict(zip(roots,spins))
        conflicts = [(j.left,j.right) for j in joins if
                     int(values[j.u] != values[j.v]) != j.parity]
        result[spins] = minimum_orientation(conflicts)[1]
    return result


def plane_spins(weights):
    import networkx as nx
    scale = lcm(*(j.denominator for j in weights.values()))
    graph = nx.Graph()
    for (a,b),j in weights.items():
        if j:
            graph.add_edge(a,b,weight=int(scale*j))
    spins = {}
    for ids in nx.connected_components(graph):
        g = graph.subgraph(ids)
        ok, embedding = nx.check_planarity(g)
        if not ok:
            raise ValueError("Expanded coupling support is nonplanar")
        face, number = {}, 0
        for u in embedding:
            for v in embedding[u]:
                if (u,v) in face:
                    continue
                walk = embedding.traverse_face(u,v)
                for x,y in zip(walk,walk[1:]+walk[:1]):
                    face[x,y] = number
                number += 1
        dual = nx.Graph()
        dual.add_nodes_from(range(number))
        odd = set()
        for a,b,data in g.edges(data=True):
            j = data["weight"]
            left,right = face[a,b],face[b,a]
            if left == right:
                continue
            if j > 0:
                odd.symmetric_difference_update((left,right))
            edge = tuple(sorted((a,b)))
            if not dual.has_edge(left,right) or abs(j) < dual[left][right]["weight"]:
                dual.add_edge(left,right,weight=abs(j),primal=edge)
        metric = nx.Graph()
        paths = {}
        for u in sorted(odd):
            dist,routes = nx.single_source_dijkstra(dual,u,weight="weight")
            for v in odd:
                if u < v:
                    metric.add_edge(u,v,weight=dist[v])
                    paths[u,v] = routes[v]
        violated = set()
        for u,v in nx.min_weight_matching(metric,weight="weight"):
            route = paths[tuple(sorted((u,v)))]
            for x,y in zip(route,route[1:]):
                violated.symmetric_difference_update((dual[x][y]["primal"],))
        root = min(ids)
        pending = [root]
        spins[root] = 1
        while pending:
            a = pending.pop()
            for b in g[a]:
                j = g[a][b]["weight"]
                relation = sign(j) if tuple(sorted((a,b))) in violated else -sign(j)
                if b not in spins:
                    spins[b] = relation*spins[a]
                    pending.append(b)
                else:
                    assert spins[b] == relation*spins[a]
    return spins


def solve(rows, *, optimize_orders=False, aggregate_errors=False, paired_disks=False):
    import networkx as nx
    model = PrintedSharing(rows)
    parts = sharing_components(model)
    incidence = nx.Graph()
    quartets = defaultdict(list)
    for i,joins in enumerate(parts):
        roots = {v for j in joins for v in (j.u,j.v)}
        if len(roots) > 4:
            raise ValueError("More than four classes in a sharing component")
        if len(roots) == 4:
            quartets[frozenset(roots)].append(i)
        incidence.add_edges_from((-i-1,v) for v in roots)
    planar, embedding = nx.check_planarity(incidence)
    if not planar:
        raise ValueError("The class/component incidence graph is nonplanar")
    printed_count = len(parts)
    pairs = [indices for indices in quartets.values() if len(indices) == 2] if paired_disks else []
    singletons = [indices[0] for indices in quartets.values() if len(indices) == 1]
    if paired_disks and singletons:
        augmented = incidence.copy()
        extra_pairs = list(zip(singletons, range(printed_count, printed_count+len(singletons))))
        for i, j in extra_pairs:
            augmented.add_edges_from((-j-1, root) for root in incidence[-i-1])
        if nx.check_planarity(augmented)[0]:
            incidence = augmented
            pairs.extend(extra_pairs)
            # An empty sharing component contributes the zero table on its four neighbors.
            parts.extend([] for _ in extra_pairs)
    paired_indices = {i for indices in pairs for i in indices}
    choose_orders = optimize_orders or aggregate_errors or paired_disks
    if choose_orders:
        from selecting_the_planar_fano_boundary_orders import minimum_orders, signed_cell_errors
        representatives = {}
        errors_by_hub = defaultdict(Counter)
        for i, joins in enumerate(parts):
            hub = -i-1
            roots = tuple(incidence[hub])
            if len(roots) == 4 and i not in paired_indices:
                # Hubs on the same four classes see the same unoriented order.
                owner = representatives.setdefault(frozenset(roots), hub) if aggregate_errors else hub
                errors_by_hub[owner].update(signed_cell_errors(table_for(joins, roots), roots))
        costs = {hub: {order: abs(error) for order, error in errors.items()}
                 for hub, errors in errors_by_hub.items()}
        _, best_bound, embedding = minimum_orders(incidence, costs)
    weights = Counter()
    const, defect = F(0), F(0)
    rotations = [list(embedding.neighbors_cw_order(-i-1)) for i in range(len(parts))]
    # Both members of a pair have this order up to reversal and cyclic shift.
    compile_orders = rotations.copy()
    for i, j in pairs:
        compile_orders[j] = compile_orders[i]
    tables = [table_for(joins, roots) for joins, roots in zip(parts, compile_orders)]
    replacements = {}
    for i, j in pairs:
        total = {s: value+tables[j][s] for s, value in tables[i].items()}
        replacements[i], replacements[j] = compile_paired_cells(total)
    residuals = Counter()
    paired_bound = F(0)
    for i, (table, roots) in enumerate(zip(tables, compile_orders)):
        hub = -i-1
        cell = compile_cell(table,True)
        if aggregate_errors and len(roots) == 4:
            positive = (1, 1, 1, 1)
            residuals[frozenset(roots)] += table[positive] - cell.energy(positive)
        defect += cell.defect
        cell = replacements.get(i, cell)
        paired_bound += cell.defect
        const += cell.constant
        for (a,b),v in cell.pairs.items():
            weights[tuple(sorted((roots[a],roots[b])))] += v
        for a,v in enumerate(cell.spokes):
            if v:
                weights[hub,roots[a]] += v
    spins = plane_spins(weights)
    value = const+sum(j*spins.get(a,1)*spins.get(b,1) for (a,b),j in weights.items())
    cores = {r:int(spins.get(r,1) < 0) for r in model.cores}
    word,loss = model.complete(cores)
    assert abs(loss-value) <= defect
    result = {"word":word,"native_loss":loss,"planar_minimum":str(value),
              "summed_uniform_error":str(defect),"coherent_lower_bound":str(value-defect),
              "boundary_orders":rotations[:printed_count]}
    if paired_disks:
        assert paired_bound == best_bound and abs(loss-value) <= paired_bound
        result["auxiliary_disks"] = len(parts)-printed_count
        result["paired_disk_error_bound"] = str(paired_bound)
        result["coherent_lower_bound"] = str(value-paired_bound)
    elif aggregate_errors:
        bound = sum(map(abs, residuals.values()), F(0))
        assert bound == best_bound and abs(loss-value) <= bound
        result["combined_uniform_error_bound"] = str(bound)
        result["coherent_lower_bound"] = str(value-bound)
    if choose_orders:
        result["incidence_rotation"] = embedding.get_data()
    return result


def positive(side, seed):
    n = (side+1)**2
    banks = available_packets(n)
    rng,joins = Random(seed),[]
    for i,j in product(range(side),repeat=2):
        a = i*(side+1)+j
        sites = [a,a+1,a+side+2,a+side+1]
        packets = [banks[v].pop() for v in sites]
        phases = [rng.choice((-1,1)) for _ in sites]
        for u,v in ((0,2),(0,3),(1,2),(1,3),(2,3)):
            joins.append((packets[u],packets[v],-phases[u]*phases[v]))
    return wire_packets(2*n,joins,seed)


def crossing(rim=False,seed=None):
    banks = available_packets(4) if rim else [[(i,4+j) for j in range(4)] for i in range(4)]
    joins = []
    def join_banks(i,j,m,n,phase):
        left = [banks[i].pop() for _ in range(m)]
        right = [banks[j].pop() for _ in range(n)]
        joins.extend((x,y,phase) for x in left for y in right)
        return left[0]
    a = join_banks(0,2,3,3,1)
    b = join_banks(1,3,3,3,1)
    joins.append((a,b,1))
    if rim:
        target = [1,1,-1,1]
        for i in range(4):
            j = (i+1)%4
            join_banks(i,j,2,3,target[i]*target[j])
    return wire_packets(8 if rim else 4,joins,seed)


def two_hidden_controls():
    # Two paths from terminal 2 to 4 enclose the edge between their hubs.
    # Terminals 1 and 3 attach on opposite sides of the paths.
    edges = ((0,4),(1,4),(3,4),(1,5),(2,5),(3,5),(4,5))
    patterns = list(product((1,-1),repeat=4))
    products = {s:[tuple((s+h)[a]*(s+h)[b] for a,b in edges)
                   for h in product((1,-1),repeat=2)] for s in patterns}
    for weights in product((-1,0,1),repeat=len(edges)):
        table = {s:min(sum(j*t for j,t in zip(weights,terms)) for terms in families)
                 for s,families in products.items()}
        u,v,q = (coefficient(table,part) for part in ((0,2),(1,3),(0,1,2,3)))
        assert q == sign(u*v)*min(abs(u),abs(v))
    return 3**len(edges)


def controls(plane):
    rng = Random(772)
    patterns = list(product((1,-1),repeat=4))
    for _ in range(200):
        vals = {s:rng.randrange(-8,9) for s in patterns if s[0] > 0}
        table = {s:vals[s if s[0] > 0 else tuple(-x for x in s)] for s in patterns}
        assert compile_cell(table,False).defect == 0
        disk = compile_cell(table,True)
        assert max(abs(disk.energy(s)-table[s]) for s in patterns) == disk.defect
    model = PrintedSharing(crossing())
    part, = sharing_components(model)
    roots = [model.dsu.root(5+137*i)[0] for i in range(4)]
    table = table_for(part,roots)
    disk = compile_cell(table,True)
    minima = Counter()
    for s,f in table.items():
        first,second = int(s[0] != s[2]),int(s[1] != s[3])
        assert f == 3*(first+second)+first*second*int(s[0] != s[1])
        bits = dict.fromkeys(model.cores,0)
        bits.update({r:int(x < 0) for r,x in zip(roots,s)})
        assert model.complete(bits)[1] == f
        if disk.energy(s) == F(3,2):
            minima[f] += 1
    assert disk.defect == F(3,2) and minima == {0:4,3:8}
    assert compile_cell(table_for(part,[roots[i] for i in (0,2,1,3)]),True).defect == 0
    print("General complementary tables:",200,"crossing table:",[v for s,v in table.items() if s[0]==1])
    print("Optimal uniform error:",disk.defect,"native losses among nearest-table minima:",dict(minima))
    print("Planar two-hidden-sign networks exhaustively checked:",two_hidden_controls())
    if plane:
        edges = [(i,j) for i in range(9) for j in range(i+1,9) if
                 (j-i == 3 or (i%3 != 2 and j-i in (1,4)))]+[(4,9)]
        for _ in range(12):
            weights = {e:F(rng.randrange(-3,4),8) for e in edges}
            states = plane_spins(weights)
            value = sum(j*states.get(a,1)*states.get(b,1) for (a,b),j in weights.items())
            assert value == min(sum(j*s[a]*s[b] for (a,b),j in weights.items())
                                for s in product((1,-1),repeat=10))
        for side in (1,2,3):
            for seed in (7,91):
                result = solve(positive(side,seed))
                assert result["native_loss"] == 0 and F(result["summed_uniform_error"]) == 0
        for seed in (None,5,27):
            rows = crossing(True,seed)
            result = solve(rows)
            assert result["native_loss"] == 3 and F(result["planar_minimum"]) == F(3,2)
            assert F(result["summed_uniform_error"]) == F(3,2)
            m = PrintedSharing(rows)
            active = sorted({v for j in m.joins for v in (j.u,j.v)})
            costs = []
            for bits in product((0,1),repeat=4):
                cores = dict.fromkeys(m.cores,0)
                cores.update(zip(active,bits))
                costs.append(m.complete(cores)[1])
            assert min(costs) == 2
        print("Six plane grid lifts solved; three forced-rim lifts gave exact native minimum 2 and projected loss 3.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--rows",type=Path,help="JSON list of printed signed triples")
    source.add_argument("--table",type=Path,help="Eight costs with first sign +, other signs ordered + then -")
    parser.add_argument("--plane",action="store_true",help="Run the NetworkX plane-solver fixtures")
    parser.add_argument("--best-orders", action="store_true",
                        help="With --rows, minimize the summed disk error over compatible planar embeddings")
    parser.add_argument("--best-aggregate-orders", action="store_true",
                        help="With --rows, combine signed errors on identical class sets before minimizing")
    parser.add_argument("--paired-disks", action="store_true",
                        help="With --rows, pair all quartets if planar, otherwise pair repeated scopes and minimize the remaining error")
    args = parser.parse_args()
    if args.rows:
        print(json.dumps(solve([tuple(r) for r in json.loads(args.rows.read_text())],
                               optimize_orders=args.best_orders, aggregate_errors=args.best_aggregate_orders,
                               paired_disks=args.paired_disks)))
    elif args.table:
        costs = json.loads(args.table.read_text(),parse_float=F)
        if len(costs) != 8:
            raise ValueError("Supply eight complementary boundary costs in the specified order")
        data = {}
        for tail,v in zip(product((1,-1),repeat=3),costs):
            s = (1,)+tail
            data[s] = data[tuple(-x for x in s)] = F(v)
        answer = {}
        for planar in (False,True):
            c = compile_cell(data,planar)
            answer["disk" if planar else "unrestricted"] = {
                "constant":str(c.constant),"spokes":list(map(str,c.spokes)),
                "pairs":[[i+1,j+1,str(v)] for (i,j),v in c.pairs.items()],
                "uniform_error":str(c.defect)}
        print(json.dumps(answer))
    else:
        controls(args.plane)


if __name__ == "__main__":
    main()
