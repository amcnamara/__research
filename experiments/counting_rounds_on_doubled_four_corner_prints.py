"""Layered two-sheet XOR sources, their physical synchronization skeleton, and local gauge tests."""

from collections import defaultdict, deque
from itertools import product
from math import isqrt

from counting_logic_through_reference_hubs import expand_base
from sampler_local_views import mgg_edges
from stable_signed_colors_on_robust_reprints import reference_translate


def layer_edges(width, layers, rng):
    """In each layer every low variable has one port on each of its own shore's slots."""
    edges = []
    for _ in range(layers):
        left, right = list(range(width)), list(range(width))
        rng.shuffle(left)
        rng.shuffle(right)
        edges.extend(zip(left,right))
    return edges


def packet_variables(width, edge, sheet, charge, planted):
    a,b = edge
    return (1+2*a+sheet, 1+2*(width+b)+(sheet^(charge if planted else 0)), 1+4*width+sheet)


def outer_packets(edges, rhs, width, batch_size, planted):
    if len(edges)!=len(rhs) or len(edges)%batch_size:
        raise ValueError("expected a whole number of paired batches")
    for start in range(0,len(edges),batch_size):
        for sheet in (0,1):
            for row in range(start,start+batch_size):
                yield row,sheet,packet_variables(width,edges[row],sheet,rhs[row],planted)


def source_clauses(edges, rhs, width, batch_size, planted):
    return [c for row,_,sites in outer_packets(edges,rhs,width,batch_size,planted)
            for c in expand_base([(sites,rhs[row])])]


def background_graph(batch_size):
    """One vertex per paired row, reference orbit, or hub of a high-copy wire in the quotient."""
    q = 576*batch_size
    rows = q*batch_size
    high_count = 24*rows
    high_side = isqrt(high_count-1)+1
    ref_start = rows
    high_start = ref_start+q*q//2
    graph = [set() for _ in range(high_start+2*high_side**2)]

    def add(u,v):
        if u!=v:
            graph[u].add(v)
            graph[v].add(u)

    def orbit(index):
        x,y = divmod(index,q)
        return ref_start+x*(q//2)+y%(q//2)

    for u,v in mgg_edges(q):
        add(orbit(u),orbit(v))
    for row in range(rows):
        batch,local = divmod(row,batch_size)
        for j in range(288):
            index = q*batch+288*local+j
            assert orbit(index)==orbit(reference_translate(index,q))
            add(row,orbit(index))
    for low_bit in (0,1):
        start = high_start+low_bit*high_side**2
        for u,v in mgg_edges(high_side):
            add(start+u,start+v)
        for row in range(rows):
            for j in range(24):
                add(row,start+24*row+j)
    return graph


def with_low_ports(background, edges, width):
    graph = [n.copy() for n in background]+[set() for _ in range(2*width)]
    start = len(background)
    for row,(a,b) in enumerate(edges):
        for v in (start+a,start+width+b):
            graph[row].add(v)
            graph[v].add(row)
    return graph


def limited_ball(graph, roots, distance, omitted=None):
    found = dict.fromkeys(roots,0)
    pending = deque(found)
    while pending:
        u = pending.popleft()
        if found[u]==distance:
            continue
        for v in graph[u]:
            if v in found or (u,v)==omitted or (v,u)==omitted:
                continue
            found[v] = found[u]+1
            pending.append(v)
    return found


def short_mixed_edges(graph, start, length):
    return [(v,row) for v in range(start,len(graph)) for row in sorted(graph[v])
            if v in limited_ball(graph,[row],length-1,omitted=(row,v))]


def remove_short_mixed_cycles(background, edges, width, length):
    """Switch two ports in the same shore and layer as in the counting argument."""
    graph = with_low_ports(background,edges,width)
    start = len(background)
    result = [list(e) for e in edges]
    switches = []
    while True:
        bad = short_mixed_edges(graph,start,length)
        if not bad:
            return [tuple(e) for e in result],switches
        v,c = bad[0]
        shore = (v-start)//width
        near = limited_ball(graph,[c,v],length)
        forbidden = set(bad)
        layer = c//width
        for f in range(width*layer,width*(layer+1)):
            w = start+shore*width+result[f][shore]
            if f not in near and w not in near and (w,f) not in forbidden:
                break
        else:
            raise ValueError("finite instance has no distant clean edge of the required layer")
        for x,y in ((v,c),(w,f)):
            graph[x].remove(y)
            graph[y].remove(x)
        for x,y in ((v,f),(w,c)):
            graph[x].add(y)
            graph[y].add(x)
        result[c][shore],result[f][shore] = result[f][shore],result[c][shore]
        switches.append((c,f,shore))


def ball_gauge(graph, center, radius, rhs, second_low_shore):
    """Return the actual sheet exchange at every vertex of a ball, or None on a conflict."""
    inside = limited_ball(graph,[center],radius)
    phase = {center:0}
    pending = [center]
    while pending:
        x = pending.pop()
        for y in graph[x]:
            if y not in inside:
                continue
            row,v = sorted((x,y))
            change = rhs[row] if row<len(rhs) and v>=second_low_shore else 0
            wanted = phase[x]^change
            if y not in phase:
                phase[y] = wanted
                pending.append(y)
            elif phase[y]!=wanted:
                return None
    return phase


def pinned_pair_test(clauses, high_names):
    """Use the actual signed clauses. On the four-corner family an admissible pin suffices."""
    for bits in product((0,1),repeat=len(high_names)):
        pins = dict(zip(high_names,bits))
        graph = defaultdict(list)
        for row in clauses:
            h, = (v for v in row if abs(v) in pins)
            if pins[abs(h)]^(h<0):
                continue
            a,b = (v for v in row if abs(v) not in pins)
            difference = 1^int(a<0)^int(b<0)
            graph[abs(a)].append((abs(b),difference))
            graph[abs(b)].append((abs(a),difference))
        word = dict(pins)
        consistent = True
        for start in graph:
            if start in word:
                continue
            word[start] = 0
            todo = [start]
            while todo:
                u = todo.pop()
                for v,change in graph[u]:
                    if v not in word:
                        word[v] = word[u]^change
                        todo.append(v)
                    elif word[v]!=(word[u]^change):
                        consistent = False
        if consistent and all(any(word[abs(v)]^(v<0) for v in c) for c in clauses):
            return word
    return None
