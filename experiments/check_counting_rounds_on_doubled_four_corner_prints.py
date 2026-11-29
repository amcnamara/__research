"""Check low-port switches, signed sheet maps, and verifier decisions for the refinement-round gap."""

from collections import Counter, defaultdict
from itertools import product
from math import isqrt
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from counting_logic_through_reference_hubs import expand_base
from counting_rounds_on_doubled_four_corner_prints import (
    background_graph, ball_gauge, layer_edges, limited_ball, outer_packets, pinned_pair_test,
    remove_short_mixed_cycles, short_mixed_edges, source_clauses, with_low_ports,
)
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift, clause_gate_blocks
from stable_signed_colors_on_robust_reprints import translated_links


def packet_layout():
    counts = Counter()
    for batch_size,layers in ((1,4),(2,8)):
        side = 576*batch_size
        rows = side*batch_size
        width = rows//layers
        edges = layer_edges(width,layers,Random(rows+3))
        rhs = [Random(9941+i).randrange(2) for i in range(rows)]
        baseline = None
        for planted in (False,True):
            small = [defaultdict(list) for _ in range(2)]
            refs = []
            for row,sheet,sites in outer_packets(edges,rhs,width,batch_size,planted):
                local = expand_base([(sites,rhs[row])])
                old = {2*v-1+j:(i,j) for i,v in enumerate(sites) for j in (0,1)}
                lengths = Counter()
                local_ref = []
                for c,block in enumerate(clause_gate_blocks(local)):
                    for g,(x,y,z,_) in enumerate(block):
                        for m,w in enumerate((0,x,0,y,z,z)):
                            if w in old:
                                i,j = old[w]
                                owner = sheet^(rhs[row] if i==1 and planted else 0)
                                base = edges[row][i] if i<2 else 0
                                small[owner][i,base,j].append((row,c,g,m))
                                lengths[i,j] += 1
                            if w==0:
                                local_ref.append((row,c,g,m))
                assert len(local_ref)==288 and len(lengths)==6 and set(lengths.values())=={24}
                refs.extend(local_ref)
            assert small[0]==small[1]
            if baseline is None:
                baseline = small[0]
            else:
                assert small[0]==baseline
            assert len(refs)==side*side
            for i,mark in enumerate(refs):
                x,y = divmod(i,side)
                image = x*side+(y+side//2)%side
                assert refs[image]==mark
            counts['actual reference positions'] += len(refs)
            counts['old occurrence comparisons'] += sum(map(len,small[0].values()))
    return dict(counts)


def switching():
    counts = Counter()
    for width,degree,length in ((32,3,4),(64,3,5),(96,4,5),(256,3,6)):
        rows = width*degree
        fixed = [set() for _ in range(rows)]
        for u in range(rows):
            w = (u+1)%rows
            fixed[u].add(w)
            fixed[w].add(u)
        edges = layer_edges(width,degree,Random(669+width))
        graph = with_low_ports(fixed,edges,width)
        before = len(short_mixed_edges(graph,len(fixed),length))
        new,swaps = remove_short_mixed_cycles(fixed,edges,width,length)
        for base in range(0,rows,width):
            for shore in (0,1):
                assert sorted(x[shore] for x in new[base:base+width])==list(range(width))
        graph = with_low_ports(fixed,new,width)
        assert before and swaps and not short_mixed_edges(graph,len(fixed),length)
        rhs = [Random(913+i).randrange(2) for i in range(rows)]
        for center in range(len(graph)):
            gauge = ball_gauge(graph,center,(length-1)//2,rhs,len(fixed)+width)
            assert gauge is not None
            for u,d in gauge.items():
                for v in graph[u]:
                    if v not in gauge or u>v:
                        continue
                    change = rhs[u] if u<rows and v>=rows+width else 0
                    for sheet in (0,1):
                        assert (sheet^d^change)==(sheet^gauge[v])
                        counts['paired sheet adjacencies'] += 1
        counts['marked short-cycle edges before'] += before
        counts['distant switches'] += len(swaps)
        counts['paired local balls'] += len(graph)
    return dict(counts)


def native_background():
    graph = background_graph(1)
    rows = 576
    assert all(len(graph[i])==336 for i in range(rows))
    assert max(len(n) for n in graph[rows:])<=9
    high_side = isqrt(24*rows-1)+1
    assert len(graph)==rows+576**2//2+2*high_side**2
    width = rows//4
    edges = layer_edges(width,4,Random(1003))
    graph = with_low_ports(graph,edges,width)
    rhs = [Random(81+i).randrange(2) for i in range(rows)]
    coherent = [b%2 for _,b in edges]
    full = checked = conflicts = 0
    for u in (0,170,290,575,len(graph)-1,len(graph)-width):
        assert ball_gauge(graph,u,1,rhs,len(graph)-width) is not None
        assert ball_gauge(graph,u,3,coherent,len(graph)-width) is not None
        gauge = ball_gauge(graph,u,2,rhs,len(graph)-width)
        if gauge is not None:
            full += 1
            checked += len(gauge)
        else:
            conflicts += 1
    assert conflicts>0
    return len(graph),sum(map(len,graph))//2,full,checked,conflicts


def high_names(width):
    return [2*(1+4*width+r)-1+j for r in (0,1) for j in (0,1)]


def exact_small_words():
    rows_seen = words = 0
    for rhs in ((0,0),(0,1),(1,0),(1,1)):
        for planted in (False,True):
            clauses = source_clauses([(0,0)]*2,rhs,1,1,planted)
            masks = [(sum(1<<(abs(a)-1) for a in c if a>0),
                      sum(1<<(abs(a)-1) for a in c if a<0)) for c in clauses]
            optimum = min(sum(not ((p&u) or (n&~u)) for p,n in masks) for u in range(1<<12))
            word = pinned_pair_test(clauses,high_names(1))
            assert (word is not None)==(optimum==0)
            assert optimum==(0 if planted or len(set(rhs))==1 else 16)
            rows_seen += len(clauses)
            words += 1<<12
    return rows_seen,words


def long_translate_links(q):
    def transpose(v):
        a,b = divmod(v,q)
        return q*b+a
    return [(transpose(a),transpose(b),c) for a,b,c in translated_links(q)]


def native_switch():
    """At one outer row the 24-square reference uses the long half-translation for its two packets."""
    args = ([(0,0)],[1],1,1)
    start = RobustMatchingLift(source_clauses(*args,False),13,reference_links=long_translate_links)
    finish = RobustMatchingLift(source_clauses(*args,True),13,reference_links=long_translate_links)
    assert len(start.hubs[0])==24**2
    target = set(finish.base)
    assert len(target)==len(finish.base)
    totals = Counter()
    for d in (0,1):
        half = len(start.gates)//2
        gate_map = [((g+d*half)%(2*half)) for g in range(2*half)]
        modules = {6*g+i:6*k+i for g,k in enumerate(gate_map) for i in range(6)}
        wires = {0:0}
        for old_r in (0,1):
            for shore in range(3):
                for j in (0,1):
                    def old_wire(r):
                        return 2*(1+2*shore+r)-1+j
                    wires[old_wire(old_r)] = old_wire(old_r^d^(shore==1))
        for g,k in enumerate(gate_map):
            z = start.gates[g][2]
            if z:
                wires[z] = finish.gates[k][2]
        for w,path in start.hubs.items():
            dest = finish.hubs[wires[w]]
            assert len(path)==len(dest)
            for j,m in enumerate(path):
                index = (j+d*(len(path)//2))%len(path) if w==0 else j
                modules[m] = dest[index]
        assert len(set(modules.values()))==len(finish.modules)
        fibers = {}
        for u,v in modules.items():
            for l,r in zip(start.modules[u],finish.modules[v]):
                for f,k in zip(l,r):
                    assert fibers.setdefault(f,k)==k
        assert len(fibers)==start.fibers==len(set(fibers.values()))
        for sites,mask in start.base:
            assert (tuple(fibers[v] for v in sites),mask) in target
        totals['ordered signed groups'] += len(start.base)
        totals['fiber images'] += len(fibers)
        for i in range(0,len(start.base),max(1,len(start.base)//128)):
            sites,mask = start.base[i]
            for parity in (0,3,5,6):
                first = [1+2*f+((parity>>j)&1) for j,f in enumerate(sites)]
                second = [1+2*fibers[f]+((parity>>j)&1) for j,f in enumerate(sites)]
                for signs in product((-1,1),repeat=3):
                    if (sum(s<0 for s in signs)&1)==((mask>>parity)&1):
                        continue
                    for decorated in (False,True):
                        a,_,(before,) = print_native([tuple(s*x for s,x in zip(signs,first))],decorated)
                        b,_,(after,) = print_native([tuple(s*x for s,x in zip(signs,second))],decorated)
                        perm = dict(zip(first,second))
                        for left,right in zip(before,after):
                            image = tuple((1 if z>0 else -1)*(perm[abs(z)] if abs(z)<a else b+abs(z)-a)
                                          for z in left)
                            assert image==right
                        totals['native signed clauses compared'] += len(before)
    return dict(totals)


if __name__=='__main__':
    print('Every-batch occurrence order',packet_layout(),flush=True)
    print('Short mixed cycles and lift balls',switching(),flush=True)
    print('Actual folded 576-square and shared high grids',native_background(),flush=True)
    print('Exhaustive old clauses and words on both promises',exact_small_words(),flush=True)
    print('Genuine side-thirteen group, fiber and microscopic maps',native_switch(),flush=True)
