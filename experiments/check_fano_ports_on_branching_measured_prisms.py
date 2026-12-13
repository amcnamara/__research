"""Disjoint physical implementation of signed Fano restrictions on a thick tree of checks."""

from itertools import combinations, product
from math import isqrt
from random import Random
from types import SimpleNamespace

import networkx as nx

from all_matching_sizes_on_measured_sat_prism_ports import MonomerShore
from branching_syndrome_tables_on_the_measured_sat_prism import BranchShore, Boundaries
from check_received_binary_feature_words_on_a_planar_sat_prism import expect_error
from conditioned_cyclic_planar_sat_spin_words import assignment_syndrome
from readout_frontier import basis_insert
from random_column_bases_on_affine_sat import columns_of
from signed_prism_ports_as_general_perfect_matchings import GeneralShore
from shore_syndrome_intersections_on_numbered_sat_prisms import ShoreTrellis


def port_instance(height, thickness, tail, *, roots_only=False, linked=False, seed=83714):
    """The size parameters and the signed partition below are for production only."""
    tree = nx.balanced_tree(3, height)
    graph = nx.lexicographic_product(tree, nx.complete_graph(thickness))
    graph = nx.convert_node_labels_to_integers(graph)
    checks = [[] for _ in graph]
    columns = []

    def column(*coords):
        i = len(columns)
        for j,c in enumerate(coords):
            checks[c].append((i,j))
        columns.append(sum(1<<v for v in coords))
        return i

    unary = []
    for v in graph:
        unary.append(column(v))
        if linked:
            # Vary the unary multiplicity even after summing all parallel columns.
            for _ in range(v % thickness):
                column(v)
        elif not roots_only or v == 0:
            a,b = len(checks),len(checks)+1
            checks.extend([[],[]])
            for mask in (2,3,4,5,6,7):
                column(*(j for t,j in enumerate((v,a,b)) if mask>>t & 1))
    links = {}
    for u,v in graph.edges:
        links[frozenset((u,v))] = column(u,v)
        if linked and u % thickness == v % thickness:
            column(u,v)
    if linked:
        # Every Fano row now meets the cross-cluster graph itself.
        for i in range(0,len(graph),thickness):
            for triple in combinations(range(i,i+thickness),3):
                column(*triple)
    last = 0
    for _ in range(tail):
        nxt = len(checks)
        checks.append([])
        column(last,nxt)
        last = nxt
    tap = column(last)
    assert tail >= 1
    minimum = (len(columns)+2)//3
    width = max(2,2*(isqrt(minimum)//2))
    depth = (minimum+width-1)//width
    side = width*depth
    prism = nx.circular_ladder_graph(side)
    edges = list(prism.edges())
    colors = nx.bipartite.color(prism)
    assignment = Random(seed).sample(range(len(edges)),len(columns))

    def position(i,slot):
        edge = assignment[i]
        u,_ = edges[edge]
        return len(prism)+12*edge+(0 if colors[u] else 5)+(3,4,2)[slot]

    rows = [(tuple(position(i,j) for i,j in incident),sum(j==2 for _,j in incident)%2)
            for incident in checks]
    # The row with the last chain link and T stays last. Only its RHS will change.
    rung = next(i for i,(u,v) in enumerate(edges) if abs(u-v) == side)
    rows.insert(0, ((len(prism)+12*rung,),colors[edges[rung][1]]))
    for r,c in product(range(depth),range(width)):
        u,v = r*width+c, side+c*depth+r
        rows.insert(0, ((u,v),colors[u]^colors[v]))
    probe = position(tap,1)
    sites = [v for row,_ in rows for v in row]
    assert len(set(sites)) == len(sites) and probe not in sites
    return SimpleNamespace(prism=prism, rows=rows, probe=probe, columns=columns,
                           nodes=len(graph), unary=unary, links=links, assignment=assignment)


def typed(job, sign):
    p = job.prism
    colors = nx.bipartite.color(p)
    old = sum(1<<v for v in p if colors[v])
    logical = [(max(scope),sum(1<<v for v in scope),b ^ (sign if i == len(job.rows)-1 else 0))
               for i,(scope,b) in enumerate(job.rows)]
    law = SimpleNamespace(n=len(p), ends=list(p.edges))
    fiber = SimpleNamespace(columns=tuple(columns_of(((m,b) for _,m,b in logical),
                                                     law.n+12*len(law.ends))),
                            target=sum(b<<i for i,(_,m,b) in enumerate(logical)))
    return law,old,logical,fiber


def check_ports():
    for h,t,d,only in [(0,1,4,False),(1,1,4,True),(1,1,2,False),(1,2,3,False)]:
        job = port_instance(h,t,d,roots_only=only)
        for sign in (0,1):
            law,old,logical,fiber = typed(job,sign)
            expect_error(lambda: GeneralShore(law,old,logical), "more than two")
            expect_error(lambda: MonomerShore(law,old,logical), "arity at least three")
        print("Old edges, Fano-containing columns, rows, both signed port readers declined",
              len(law.ends),len(job.columns),len(logical))


def best_linear_width(columns):
    """Optimize over the full Boolean lattice of prefixes on the short controls."""
    m = len(columns)
    full = (1<<m)-1
    rank = bytearray(1<<m)
    best = bytearray(1<<m)
    for key in range(1,full+1):
        live = key
        basis = {}
        while live:
            bit = live & -live
            basis_insert(basis,columns[bit.bit_length()-1])
            live ^= bit
        rank[key] = len(basis)
    for key in range(1,full+1):
        live = key
        price = m
        while live:
            bit = live & -live
            price = min(price,best[key^bit])
            live ^= bit
        best[key] = max(price,rank[key]+rank[full^key]-rank[full])
    return best[full]


def split_witness(job,h,t,order):
    """Select disjoint crossing triples by median old unary times."""
    time = {e:i for i,e in enumerate(order)}
    tree = nx.balanced_tree(3,h)
    def select(v):
        kids = sorted((select(child) for child in tree[v] if child>v))
        if not kids:
            return sorted(time[job.unary[v*t+i]] for i in range(t))[(t-1)//2],v,[]
        (a,first,_),(b,middle,links),(c,last,_) = kids
        assert a < b < c
        return b,middle,links+[nx.shortest_path(tree,first,last)]
    cut,_,paths = select(0)
    assert len(paths)==h
    left = {i for i,e in enumerate(job.unary) if time[e]<=cut}
    common = {}
    for path in paths:
        for u,v in zip(path,path[1:]):
            first = [i+u*t for i in range(t) if i+u*t in left]
            last = [j+v*t for j in range(t) if j+v*t not in left]
            if min(len(first),len(last)) >= (t+1)//2:
                break
        else:
            raise ArithmeticError("no opposed cluster medians")
        for u,v in zip(first,last):
            edge = job.links[frozenset((u,v))]
            a,b,c = job.columns[job.unary[u]],job.columns[job.unary[v]],job.columns[edge]
            assert a^b == c
            assert basis_insert(common,b if time[edge]<=cut else a)
    assert len(common)>=h*((t+1)//2)
    return len(common)


def growing():
    for h,t,d,only in [(0,1,4,False),(1,1,4,True),(1,1,3,False),
                       (1,2,5,False),(2,3,7,False),(3,4,8,False),(4,4,9,False)]:
        job = port_instance(h,t,d,roots_only=only)
        for rhs in range(2):
            law,old,logical,fiber = typed(job,rhs)
            model = BranchShore(law,old,fiber,max(3,2*t))
            assert all(len(row)==1<<w for row,w in zip(model.tables,model.cuts.widths,strict=True))
            assert model.count > 0
            for j in (0,model.count//2,model.count-1):
                assert assignment_syndrome(fiber.columns,model.unrank(j))==fiber.target
            if not only and h<=2:
                expect_error(lambda: GeneralShore(law,old,logical), "more than two")
        order = list(range(len(job.columns)))
        rng = Random(930)
        for _ in range(12):
            rng.shuffle(order)
            split_witness(job,h,t,order)
        optimum = best_linear_width(job.columns) if len(job.columns)<=18 else None
        if optimum is not None:
            assert optimum >= h*((t+1)//2)
        print("Height, thickness, edges, recovered width, peak, count bits, all-order floor, short optimum",
              h,t,len(law.ends),model.width,max(map(len,model.tables)),model.count.bit_length(),
              h*((t+1)//2),optimum,flush=True)


def full_alphabets():
    tests = words = cuts = 0
    rng = Random(71182)
    for length,rank in product(range(1,7),(0,1,3,5)):
        law = SimpleNamespace(n=length+1,ends=list(nx.path_graph(length+1).edges()))
        old = sum(1<<v for v in range(0,law.n,2))
        columns = [rng.getrandbits(rank) for _ in range(law.n+12*length)]
        for required in range(1<<rank):
            fiber = SimpleNamespace(columns=columns,target=required)
            prior = ShoreTrellis(law,old,fiber,rank)
            branch = BranchShore(law,old,fiber,rank)
            assert prior.count == branch.count
            assert {prior.unrank(j) for j in range(prior.count)} == {
                    branch.unrank(j) for j in range(branch.count)}
            tests += 1
            words += prior.count
        # Measure every intersection independently in the original coordinates.
        groups = [{i} for i in range(length)]
        result = Boundaries(branch.labels,None)
        for i,j in result.joins:
            groups.append(groups[i]|groups[j])
        for sub,w in zip(groups,result.widths,strict=True):
            def space(part):
                vals = {0}
                for i in part:
                    for s in branch.labels[i]:
                        vals |= {a^s for a in vals}
                return vals
            assert len(space(sub)&space(set(range(length))-sub)) == 1<<w
            cuts += 1
    print("Full ternary target, word and cut controls",tests,words,cuts)


if __name__ == "__main__":
    full_alphabets()
    check_ports()
    growing()
