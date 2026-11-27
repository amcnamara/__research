"""Finite exact tests for propagating signed requests on an acyclic pivot graph."""

from collections import defaultdict, deque
from functools import lru_cache
from itertools import product
from random import Random


def loss(row, word):
    sites, signs, prices = row
    bits = [(word >> v & 1) ^ s for v,s in zip(sites,signs)]
    return prices[bits[0]] if len(set(bits)) == 1 else 0


def events(order, extra):
    position = {v:i for i,v in enumerate(order)}
    starts = defaultdict(list)
    for row in extra:
        starts[min(row[0],key=position.get)].append(row)
    for v in order:
        for row in starts[v]:
            yield "row",row
        yield "site",v


def arcs(row):
    sites, signs, _ = row
    return [(v,1 ^ signs[0] ^ s) for v,s in zip(sites[1:],signs[1:])]


def flow_size(n, owners, used, origins):
    # Vertex-split integer residual network. An unused site may be an endpoint
    # but cannot forward flow; unit vertex capacity includes sources and sinks.
    source,sink = 2*n,2*n+1
    residual = [dict() for _ in range(2*n+2)]
    def add(u,v):
        residual[u][v] = 1
        residual[v].setdefault(u,0)
    for v in range(n):
        add(2*v,2*v+1)
        if v in origins:
            add(source,2*v)
        if v not in used:
            add(2*v+1,sink)
        elif v in owners:
            for w,_ in arcs(owners[v]):
                add(2*v+1,2*w)
    flow = 0
    while True:
        previous = {source:None}
        queue = deque([source])
        while queue and sink not in previous:
            u = queue.popleft()
            for v,c in residual[u].items():
                if c and v not in previous:
                    previous[v] = u
                    queue.append(v)
        if sink not in previous:
            return flow
        v = sink
        while v != source:
            u = previous[v]
            residual[u][v] -= 1
            residual[v][u] += 1
            v = u
        flow += 1


def solve(order,owners,extra,calculate_flow=True):
    n = len(order)
    states = {(0,0):(0,0,0)}
    used,origins = set(),set()
    maxwidth = maxlive = 0
    for kind,item in events(order,extra):
        next_states = {}
        def remember(req,val,score,known,word):
            key = (req,val)
            prior = next_states.get(key)
            if prior is None or score < prior[0]:
                next_states[key] = (score,known,word)
        if kind == "row":
            row = item
            origins.update(row[0])
            mask = sum(1 << v for v in row[0])
            choices = [sum(b << v for b,v in zip(pattern,row[0])) for pattern in product(range(2),repeat=3)]
            for (req,val),(score,known,word) in states.items():
                for bits in choices:
                    if not (bits ^ val) & req & mask:
                        remember(req|mask,val|bits,score+loss(row,bits),known,word)
        else:
            u = item
            used.add(u)
            bit = 1 << u
            for (req,val),(score,known,word) in states.items():
                if not req & bit:
                    remember(req,val,score,known,word)
                    continue
                b = int(bool(val & bit))
                req &= ~bit
                val &= ~bit
                word |= b << u
                known |= bit
                if u not in owners:
                    remember(req,val,score,known,word)
                    continue
                row = owners[u]
                remember(req,val,score+row[2][b ^ row[1][0]],known,word)
                for v,d in arcs(row):
                    target = (b ^ d) << v
                    if not req & ((val ^ target) & (1 << v)):
                        remember(req | (1 << v),val|target,score,known,word)
        states = next_states
        live = max(req.bit_count() for req,_ in states)
        maxlive = max(maxlive,live)
        if calculate_flow:
            width = flow_size(n,owners,used,origins)
            assert live <= width
            maxwidth = max(maxwidth,width)
    score,known,word = states[(0,0)]
    for u in reversed(order):
        if u in owners and not known >> u & 1:
            v,d = arcs(owners[u])[0]
            word |= ((word >> v & 1) ^ d) << u
    assert sum(loss(row,word) for row in [*owners.values(),*extra]) == score
    return score,word,maxwidth,maxlive


def random_control(rng):
    ncases = cuts = 0
    for n in range(3,10):
        for k in range(36):
            def row(sites):
                return tuple(sites),tuple(rng.randrange(2) for _ in sites),tuple(rng.randrange(5) for _ in (0,1))
            owners = {}
            for v in range(n-2):
                if rng.randrange(6):
                    owners[v] = row([v,*rng.sample(range(v+1,n),2)])
            extra = [row(rng.sample(range(n),3)) for _ in range(k%5)]
            score,_,_,_ = solve(range(n),owners,extra)
            brute = min(sum(loss(r,x) for r in [*owners.values(),*extra]) for x in range(1 << n))
            assert score == brute
            ncases += 1
            cuts += n+len(extra)
    return ncases,cuts


def strip_control(rng):
    owners,extra = {},[]
    current = [0,1,2]
    size = 3
    for height in [6]+[1]*36:
        def random_row(sites):
            return tuple(sites),tuple(rng.randrange(2) for _ in sites),(rng.randrange(1,6),rng.randrange(1,6))
        extra.append(random_row(current))
        if len(extra) == 1:
            # Force a strictly positive weighted optimum at this one entry.
            extra.clear()
            extra.extend((tuple(current),(0,a,b),(2+a,4-b)) for a,b in product(range(2),repeat=2))
        for change in [1]*height+[-1]*height:
            length = len(current)+change
            following = list(range(size,size+length))
            size += length
            for i,v in enumerate(current):
                children = (following[i%length],following[(i+1)%length])
                owners[v] = random_row((v,*children))
            current = following
    optimum,_,width,live = solve(range(size),owners,extra)
    excess = len(owners)+len(extra)-size
    assert width == live == 3 and excess == 37 and optimum >= 2
    return size,optimum,width,excess


def cyclic_control(rng):
    tested = nontrivial = 0
    for n in range(4,8):
        for rep in range(24):
            owners = {}
            for v in range(n):
                if rng.randrange(5):
                    sites = (v,*rng.sample([w for w in range(n) if w != v],2))
                    owners[v] = sites,tuple(rng.randrange(2) for _ in sites),(rng.randrange(4),rng.randrange(4))
            extra = [(tuple(rng.sample(range(n),3)),(0,rep%2,0),(1,3)) for _ in range(rep%3)]
            reach = []
            for v in range(n):
                seen = {v}
                queue = [v]
                while queue:
                    w = queue.pop()
                    if w in owners:
                        for t,_ in arcs(owners[w]):
                            if t not in seen:
                                seen.add(t)
                                queue.append(t)
                reach.append(seen)
            components = {tuple(sorted(w for w in reach[v] if v in reach[w])) for v in range(n)}
            # Reachable-set size is strictly decreasing on condensation arcs.
            components = sorted(components,key=lambda c:-len(reach[c[0]]))
            nontrivial += any(len(c)>1 for c in components)
            cmasks = [sum(1 << v for v in c) for c in components]
            base = [(min(sum(loss(owners[v],x) for v in c) for x in range(1 << n))
                     if all(v in owners for v in c) and reach[c[0]] == set(c) else 0)
                    for c in components]

            @lru_cache(None)
            def visit(i,req,val,known,assigned):
                if i == len(components):
                    assert not req
                    return 0
                local = req & cmasks[i]
                if not local:
                    return (0 if known else base[i])+visit(i+1,req,val,0,0)
                bit = local & -local
                v = bit.bit_length()-1
                b = int(bool(val & bit))
                known |= bit
                assigned |= b << v
                req ^= bit
                val &= ~bit
                if v not in owners:
                    return visit(i,req,val,known,assigned)
                row = owners[v]
                answer = row[2][b ^ row[1][0]]+visit(i,req,val,known,assigned)
                for w,d in arcs(row):
                    wbit = 1 << w
                    wanted = (b ^ d) << w
                    if known & wbit:
                        if not (wanted ^ assigned) & wbit:
                            answer = min(answer,visit(i,req,val,known,assigned))
                    elif not (wanted ^ val) & wbit & req:
                        answer = min(answer,visit(i,req|wbit,val|wanted,known,assigned))
                return answer

            rootmask = sum(1 << v for v in {u for r in extra for u in r[0]})
            value = min(sum(loss(r,x) for r in extra)+visit(0,rootmask,x,0,0)
                        for x in range(1 << n) if not x & ~rootmask)
            truth = min(sum(loss(r,x) for r in [*owners.values(),*extra]) for x in range(1 << n))
            assert value == truth
            tested += 1
    return tested,nontrivial


def packet(sites, signs, start):
    a,b,c = sites
    sa,sb,sc = signs
    p1,p2,u1,u2,z = range(start,start+5)
    rows = [((p1,a,b),(0,1^sa,1^sb)), ((p2,a,b),(0,1^sa,1^sb)),
            ((u1,p1,c),(0,1,1^sc)), ((u2,p2,c),(0,1,1^sc)),
            ((z,u1,u2),(0,0,0)), ((z,u1,u2),(1,0,0))]
    return [(s,g,(1,1)) for s,g in rows]


def packet_control(rng):
    fibers = 0
    for signs in product(range(2),repeat=3):
        rows = packet((0,1,2),signs,3)
        for old in range(8):
            truth = loss(((0,1,2),signs,(1,1)),old)
            assert min(sum(loss(r,old | y << 3) for r in rows) for y in range(32)) == truth
            fibers += 1
    # On this K4 crossing test every two-two old cut has both unprocessed
    # endpoints exposed. Independently sample topological schedules.
    edges = [(u,v) for u in range(4) for v in range(u+1,4)]
    owners,extra = {},[]
    n = 4+len(edges)
    for i,(u,v) in enumerate(edges):
        rows = packet((u,v,4+i),(0,0,0),n)
        n += 5
        owners.update({r[0][0]:r for r in rows[:-1]})
        extra.append(rows[-1])
    indegrees = [0]*n
    for row in owners.values():
        for v,_ in arcs(row):
            indegrees[v] += 1
    schedules = 60
    for _ in range(schedules):
        degrees = indegrees.copy()
        ready = [v for v,d in enumerate(degrees) if not d]
        order = []
        while ready:
            u = ready.pop(rng.randrange(len(ready)))
            order.append(u)
            if u in owners:
                for v,_ in arcs(owners[u]):
                    degrees[v] -= 1
                    if not degrees[v]:
                        ready.append(v)
        used,origins = set(),set()
        for kind,item in events(order,extra):
            if kind == "row":
                origins.update(item[0])
            else:
                used.add(item)
                if len({0,1,2,3} & used) == 2:
                    assert flow_size(n,owners,used,origins) >= 2
                    break
        else:
            raise AssertionError("old cut not reached")
    return fibers,schedules


if __name__ == "__main__":
    rng = Random(1455)
    cases,cuts = random_control(rng)
    print(f"{cases} raw optimum and extracted-word comparisons; {cuts} live-demand flow caps.")
    size,optimum,width,excess = strip_control(rng)
    print(f"{size}-site strip: Hall excess at least {excess}, flow width {width}, weighted optimum {optimum}.")
    cyclic,nontrivial = cyclic_control(rng)
    print(f"{cyclic} component-optimum comparisons, {nontrivial} with nontrivial strong components.")
    fibers,schedules = packet_control(rng)
    print(f"{fibers} exact fixed-word packet minima; {schedules} topological crossing-cut tests.")
