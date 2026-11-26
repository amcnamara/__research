"""Exact small checks of label projections and forced reciprocal lines on cycles."""

from itertools import combinations, product

from homogeneous_grid_bias import rank


def row_saving(p, q):
    d = min(p, q)
    residual = []
    for x, z in product(range(p), range(q)):
        columns = 0
        for w, y in product(range(p), range(q)):
            desired = x == w and z == y
            row = (x == y < d) and (z == w < d)
            if desired ^ row:
                columns |= 1 << (w*q+y)
        residual.append(columns)
    assert p*q-rank(residual) == d*(d+1)//2


def verify_projection_loss():
    checks = 0
    # H blocks of p directions: all binary spaces on at most six coordinates.
    from homogeneous_grid_bias import spaces
    for H,p in [(2,2),(3,1),(3,2),(2,3)]:
        for W in spaces(H*p):
            losses = []
            for s in range(H):
                block = [1 << i for i in range(p*s,p*(s+1))]
                losses.append(len(W)+p-rank((*W,*block)))
            assert sum(losses) <= len(W)
            assert min(losses) <= len(W)//H
            checks += 1
    for p,q in product(range(1,9),repeat=2):
        row_saving(p,q)
    return checks


def sequence_length(depth):
    return (4**(depth+1)-1)//3


def gate_at(t, quantifiers, lut, target=0):
    """Compute one elementary toggle from its binary index, without expanding."""
    prefix = 0
    for i,q in enumerate(quantifiers):
        child = sequence_length(len(quantifiers)-i-1)
        if t == 2*child:
            return q, target, 1+2*i, 2+2*i
        if t < child:
            bit = 0
        elif t < 2*child:
            t -= child
            bit = 1
        elif t <= 3*child:
            t -= 2*child+1
            bit = 1
        else:
            t -= 3*child+1
            bit = 0
        target = 1+2*i+bit
        prefix = 2*prefix+bit
    return "constant",target,lut >> prefix & 1,0


def tiny_gate(g, w):
    op,target,a,b = g
    if op == "constant":
        val = a
    else:
        x, y = (w >> a) & 1, (w >> b) & 1
        val = (x & y) if op == "all" else (x | y)
    return w ^ (val << target)


def qbf(quantifiers, lut):
    truth = [(lut >> i) & 1 for i in range(1 << len(quantifiers))]
    for q in reversed(quantifiers):
        truth = [(a & b if q == "all" else a | b) for a,b in zip(truth[::2],truth[1::2])]
    return truth[0]


def check_cycle(quantifiers, lut):
    depth = len(quantifiers)
    n = 1 << (2*depth)  # scratch states, before adding lane bit
    T = sequence_length(depth)+2
    seq = [("constant",0,0,0)] + [gate_at(i,quantifiers,lut) for i in range(T-2)]
    seq += [("constant",0,0,0)]
    assert seq == seq[::-1]

    def neighbors(v):
        kind,t,w = v
        if kind == "capR":
            return [("node",T,2*w),("node",T,2*w+1)]
        if kind == "capL":
            return [("node",0,2*w+1),("node",0,2*((w+1)%n))]
        left = ("node",t-1,tiny_gate(seq[t-1],w)) if t else ("capL",0,(w//2-1+(w&1))%n)
        right = ("node",t+1,tiny_gate(seq[t],w)) if t<T else ("capR",0,w//2)
        return [left,right]

    def color(v):
        k,t,_ = v
        return (t%2 if k == "node" else (1-T%2 if k == "capR" else 1))

    first = ("node",0,0)
    previous,current = first,("node",1,0)
    target = {("node",T-1,0),("node",T,0)}
    seen = {first}
    here = None
    while current != first:
        assert current not in seen
        seen.add(current)
        if {previous,current} == target:
            here = len(seen)-2
        nbs = neighbors(current)
        assert previous in nbs
        assert all(color(v) != color(current) for v in nbs)
        other, = (v for v in nbs if v != previous)
        previous,current = current,other
    assert len(seen) == 2*n*(T+1)+2*n
    assert here == (T+2 if qbf(quantifiers,lut) else T-1)
    return len(seen)


def check_qbf():
    instances = nodes = 0
    for d in (0,1,2,3):
        tables = range(1 << (1 << d)) if d <= 2 else (0,0xff,0xb2,0x71)
        quantifiers = list(product(("all","any"),repeat=d))
        if d == 3:
            quantifiers = [("any","all","any"),("all","any","all")]
        for qs, table in product(quantifiers,tables):
            nodes += check_cycle(qs, table)
            instances += 1
    return instances,nodes


def check_switches():
    checks = 0
    for size in (12,18,26):
        edges = [(i,(i+1)%size) for i in range(size)]
        for a,b in combinations(range(size),2):
            if not 2 < b-a < size-2 or (a+b)%2 == 0:
                continue
            new = {tuple(sorted(edge)) for i,edge in enumerate(edges) if i not in (a,b)}
            new |= {tuple(sorted((a,b))),tuple(sorted(((a+1)%size,(b+1)%size)))}
            pos = {}
            path = [a,b]
            while len(path)<size:
                w, = (j for j in range(size) if tuple(sorted((j,path[-1]))) in new and j != path[-2])
                path.append(w)
            assert len(set(path)) == size
            for t,u in enumerate(path):
                v = path[(t+1)%size]
                assert (u-v)%2
                pos[tuple(sorted((u,v)))] = t
            inside = tuple(sorted(edges[a+1]))
            outside = tuple(sorted(edges[(b+1)%size]))
            assert (pos[inside]-pos[outside])%2 != (a-b)%2
            checks += 1
    return checks


if __name__ == "__main__":
    print("projection spaces and 64 rectangular transpose blocks:", verify_projection_loss())
    print("quantified examples and actual cycle vertices:", check_qbf())
    print("bipartite switches reversing marked parity:", check_switches())
