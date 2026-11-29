"""Original cold evidence tables, matching boundaries and exact native Ising reductions."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

from check_native_sampling_after_summing_private_leaves import full_atom, words
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from evidence_on_private_leaf_bonds import (BITS, COLD, CoreForest, DegreeTwoCore, EvidenceDeletion, ObservedLeafLaw,
                                            cross_ratio, influence_upper, marked_edge_distance,
                                            signed_table, thermal_table)


def signed_atom_controls(decorated, rng):
    src = (-1, 2, -3)
    _, last, blocks = print_native((src,), decorated)
    masks = literal_masks(blocks[0])
    counts = defaultdict(Counter)
    for word in range(1 << last):
        counts[word & 7][loss(masks, word)] += 1
    masses = {b: sum(n*COLD**j for j, n in hist.items()) for b, hist in counts.items()}
    checks = 0
    for signs in product((-1, 1), repeat=3):
        row = tuple((i+1)*s for i, s in enumerate(signs))
        flips = sum((a != b) << i for i, (a, b) in enumerate(zip(src, row)))
        for leaf in (None, 0, 1):
            pins = {} if leaf is None else {3: leaf}
            law = ObservedLeafLaw([row], decorated, pins, leaves=[3])
            for pair in range(4):
                expected = sum(masses[(pair | (b << 2)) ^ flips]
                               for b in BITS if leaf is None or b == leaf)
                assert law.weight({1: pair & 1, 2: pair >> 1}) == expected
                checks += 1
            full_atom(law, law.sample(rng))
    return (1 << last), checks, 24


def enumerated_cores(decorated, rng):
    rows = ((-1, 5, 2), (2, -3, -6), (-4, 7, 3), (4, 1, -8), (-1, 2, -9))
    leaves = (5, 6, 7, 8, 9)
    covered = draws = conditionals = 0
    for t in (COLD, F(3, 8)):
        for pins in ({}, {5: 0, 6: 0}, {2: 1, 7: 0, 9: 1}, {1: 1, 2: 0, 3: 0, 4: 1, 8: 1}):
            law = ObservedLeafLaw(rows, decorated, pins, t, leaves)
            deletion = EvidenceDeletion(law)
            n = len(law.ports)
            measures = {tuple(w.values()): law.weight(w) for w in words(law.ports)}
            z = sum(measures.values())
            assert law.relative_partition(F(1, 10**8)) == z
            for bits, weight in measures.items():
                free = dict(zip(law.ports, bits))
                raw_sum = 0
                for fill in words([v for v in leaves if v not in pins]):
                    raw = pins | free | fill
                    raw_sum += prod(law.h[sum(raw[abs(lit)] ^ (lit < 0) for lit in row)]
                                    for row in rows)
                assert weight == raw_sum * (1 << (len(rows)+1))
                assert deletion.word_probability(n, free)[1] == weight / z
                fields = dict(deletion.initial)
                for i, v in enumerate(law.ports):
                    arms = [sum(m for b, m in measures.items() if b[:i+1] == bits[:i]+(a,))
                            for a in BITS]
                    assert deletion.conditional_odds(v, fields, n) == arms[1]/arms[0]
                    deletion.pin(v, bits[i], fields)
                    conditionals += 1
                covered += 1
            for draw in (deletion.sample(rng), law.sample(rng)):
                full_atom(law, draw)
                draws += 1
    return covered, conditionals, draws


def truncated_cycle(decorated, rng):
    n = 11
    rows = tuple((i+1, -((i+1) % n + 1), (-1)**i*(n+i+1)) for i in range(n))
    pins = {n+1: 0, n+6: 1}
    law = ObservedLeafLaw(rows, decorated, pins)
    solver = EvidenceDeletion(law)
    assert solver.nmarks == 2 and solver.separation == 5
    depth = solver.depth(F(1, 8))
    assert 1 < depth < n-1
    # Transfer by first bit yields the true rare-prefix likelihood at that site.
    zparts = []
    for b in BITS:
        fixed = ObservedLeafLaw(rows, decorated, pins | {1: b})
        zparts.append(CoreForest(fixed).partition())
    q = solver.conditional_odds(1, solver.initial, depth)
    exact = zparts[1]/zparts[0]
    assert q != exact and F(7, 8) <= q/exact <= F(8, 7)
    estimate = solver.partition(F(1, 4))
    assert F(3, 4) <= estimate/sum(zparts) <= F(5, 4)
    full_atom(law, solver.sample(rng))
    return depth


def pin_geometry(decorated):
    h = thermal_table(decorated, COLD)
    g = tuple(a+b for a, b in zip(h, h[1:]))
    weak, true, false = [influence_upper(cross_ratio(signed_table(b, 1, 1)))
                         for b in (g, h[1:], h[:3])]
    assert 0 <= true < weak < false
    assert false == 1 and (true == 0) == decorated
    upper = F(79446 if decorated else 115744, 10**6)
    assert upper-F(1, 10**6) < weak < upper
    d = 7 if decorated else 5
    assert (2*d-3)*upper < 1 < (2*(d+1)-3)*(upper-F(1, 10**6))
    d = 13 if decorated else 9
    distance = 54 if decorated else 29
    assert ((d-1)*upper)**distance < upper < ((d-1)*upper)**(distance-1)
    # A subdivided complete graph reaches the stated degree and separates its pins.
    edges = list(combinations(range(1, d+2), 2))
    path_length = distance if distance % 2 else distance+1
    last = d+1
    paths = []
    for i, (u, v) in enumerate(edges):
        chain = [u, *range(last+1, last+path_length), v]
        last += path_length-1
        paths.extend((a, b, j == path_length//2)
                     for j, (a,b) in enumerate(zip(chain, chain[1:])))
    rows = tuple(((-1)**(i%3)*a, (-1)**(i%5)*b, last+i+1)
                 for i, (a,b,marked) in enumerate(paths))
    pins = {last+i+1: 0 for i, (_,_,marked) in enumerate(paths) if marked}
    law = ObservedLeafLaw(rows, decorated, pins)
    solver = EvidenceDeletion(law)
    assert solver.degree == d and solver.nmarks == len(edges) and solver.separation == path_length
    depth = solver.depth(F(1, 8))
    assert 0 < depth < len(law.ports)//2
    for edge, length in (([(1,2,1), (1,2,1)], 1), ([(1,2,1), (3,4,1)], None),
                         ([(1,2,1), (2,3,0), (3,4,1)], 2)):
        assert marked_edge_distance(edge) == length
    return len(rows), len(pins), depth


def full_matching_draw(decorated, rng):
    degree = 7 if decorated else 5
    n = 8
    edges = [(v,v+n//2,True) for v in range(1,n//2+1)]
    edges += [(v, v % n+1, False) for v in range(1,n+1) for _ in range((degree-1)//2)]
    rows = [(v, w if marked or v%2 else -w, n+i+1)
            for i,(v,w,marked) in enumerate(edges)]
    pins = {n+i+1:0 for i,(_,_,marked) in enumerate(edges) if marked}
    law = ObservedLeafLaw(rows,decorated,pins)
    solver = EvidenceDeletion(law)
    assert solver.degree == degree and solver.nmarks == n//2 and solver.separation == 2
    z = sum(law.weight(x) for x in words(law.ports))
    relative = law.relative_partition(F(1,4))/z
    assert F(3,4) <= relative <= F(5,4)
    full_atom(law, law.sample(rng))
    return len(rows), len(pins), 2**n


def box_controls(decorated):
    h = thermal_table(decorated,COLD)
    g = tuple(a+b for a,b in zip(h,h[1:]))
    children = 7 if decorated else 5
    low = tuple(map(F, (".000306624","2.562660902") if decorated else (".004273533","2.413543685")))
    high = tuple(map(F, (".000381272","3.823040825") if decorated else (".005359799","3.600584078")))
    def weak(y):
        return (g[1]+g[0]*y)/(g[2]+g[1]*y)
    def strong(x):
        return (h[1]+h[2]*x)/(h[0]+h[1]*x)
    def step(x,y):
        return weak(y)**children, strong(x)*weak(y)**(children-1)
    def root(x,y):
        odds = strong(x)*weak(y)**children
        return odds/(1+odds)
    assert all(a>b for a,b in zip(step(*low), high))
    assert all(a<b for a,b in zip(step(*high), low))
    assert root(*low)-root(*high) > F(1094 if decorated else 1130, 10000)
    def donor(b):
        return (b[1]+b[2])/(b[0]+b[1])
    endpoints = (donor(g)*donor(h[1:])/donor(h[:3]), donor(g)*donor(h[:3])/donor(h[1:]))
    assert endpoints[0] < low[1] < high[1] < endpoints[1]
    return root(*low)-root(*high), endpoints, weak, strong


def boundary_print(decorated, switches, limit=1):
    """Return named clauses and pins. The two settings change the same remote leaves."""
    h = 7 if decorated else 5
    edges, roots, connectors = [], [], []
    last = 0
    def fresh():
        nonlocal last
        last += 1
        return last
    for switch in switches:
        root = fresh()
        roots.append(root)
        donors = []
        todo = [(root, None, 0)]
        while todo:
            v, arrival, level = todo.pop()
            if level >= limit and arrival == 'weak':
                # High means positive first pin is false and negative second pin is true.
                high = switch ^ (level % 2)
                for sign, evidence in ((1,1-high), (-1,high), (1,None)):
                    w = fresh()
                    edges.append((sign*v, w, evidence))
                    donors.append(w)
            else:
                if arrival != 'strong':
                    w = fresh()
                    edges.append((v,w,0))
                    todo.append((w,'strong',level+1))
                for _ in range(h - (arrival == 'weak')):
                    w = fresh()
                    edges.append((-v,-w,None))
                    todo.append((w,'weak',level+1))
        connectors.append((donors[0],donors[-1]))
    for (_, u), (v, _) in zip(connectors, connectors[1:]):
        for a,b in product((-1,1), repeat=2):
            edges.append((a*u,b*v,None))
    rows, pins = [], {}
    for i,(u,v,evidence) in enumerate(edges):
        leaf = last+i+1
        rows.append((u,v,leaf))
        if evidence is not None:
            pins[leaf] = evidence
    return rows,pins,roots


def boundary_controls(decorated):
    gap, ends, weak, strong = box_controls(decorated)
    h = 7 if decorated else 5
    root_probs = []
    for switch in BITS:
        rows, pins, roots = boundary_print(decorated, [switch])
        law = ObservedLeafLaw(rows, decorated, pins)
        matches = [v for u,w,marked in law.active if marked for v in (u,w)]
        assert len(matches) == len(set(matches))
        forest = CoreForest(law)
        odds = strong(weak(ends[switch])**h) * weak(ends[1-switch])**h
        expected = odds/(1+odds)
        assert forest.one(roots[0],0) == expected
        root_probs.append(expected)
    p, q = max(root_probs), min(root_probs)
    assert p-q > gap
    # Constant signed bridges preserve both root marginals in the real connected print.
    rows,pins,roots = boundary_print(decorated,[1,0])
    law = ObservedLeafLaw(rows,decorated,pins)
    forest = CoreForest(law)
    assert all(forest.parent[v] is None for v in roots)
    assert [forest.one(v,0) for v in roots] == list(reversed(root_probs))
    return float(gap), tuple(float(x) for x in root_probs), len(rows)


def minimax_controls():
    count = 0
    for p, q in ((F(56,100), F(44,100)), (F(63,100),F(51,100)), (F(2,9),F(1,7))):
        m, d = (p+q)/2, (p-q)/2
        c = 1+d**2/(m*(1-m))
        alpha = F(1,2)+d*(2*m-1)/(4*m*(1-m))
        for k in range(1,5):
            for bits in product(BITS,repeat=k):
                mid = prod(m if b else 1-m for b in bits)
                mix = 0
                for hs in product(BITS, repeat=k):
                    prior = prod(alpha if s else 1-alpha for s in hs)
                    a = [p if s else q for s in hs]
                    atom = prod(x if b else 1-x for b,x in zip(bits,a))
                    mix += prior * atom**2
                assert mix == c**k * mid**2
                count += 1
    return count


def ising_controls(decorated):
    from collections import deque
    from itertools import pairwise
    checks = 0
    for n in (5, 6, 7, 8, 9):
        edges = sorted({tuple(sorted((i, (i+j) % n))) for i in range(n) for j in (1,2)})
        adj = defaultdict(deque)
        for u,v in edges:
            adj[u].append(v)
            adj[v].append(u)
        tour, stack, used = [], [0], set()
        while stack:
            u = stack[-1]
            if not adj[u]:
                tour.append(stack.pop())
            else:
                v = adj[u].popleft()
                key = tuple(sorted((u,v)))
                if key not in used:
                    used.add(key)
                    stack.append(v)
        assert len(tour) == 2*n+1 and tour[0] == tour[-1]
        rows = [(s*(u+1),s*(v+1),n+i+1) for i,(u,v) in enumerate(pairwise(tour))
                for s in [(-1)**i]]
        assert all(sum(1 for row in rows if v in row[:2]) == 2 for v in range(1,n+1))
        pins = {row[2]: 0 for row in rows}
        law = ObservedLeafLaw(rows, decorated, pins)
        h = law.h
        fugacity_squared = h[0]*h[2]/h[1]**2
        assert 0 < fugacity_squared < F(1,2**240)
        normalized = (1 << (len(rows)+1))*h[1]**len(rows)
        for x in words(law.ports):
            equal = sum(x[u+1] == x[v+1] for u,v in edges)
            assert equal % 2 == 0 and law.weight(x) == normalized*fugacity_squared**(equal//2)
            checks += 1
    return checks


def cycle_transfers(decorated, rng):
    edges = [(1,2), (2,3), (3,1), (4,5), (5,6), (6,7), (7,4), (8,9)]
    rows = [(v,(-1)**i*w,10+i) for i,(v,w) in enumerate(edges)]
    count = 0
    for status in (1,2,3):
        pins = {leaf: 0 for _,_,leaf in rows if leaf % status == 0}
        law = ObservedLeafLaw(rows,decorated,pins)
        engine = DegreeTwoCore(law)
        exact = sum(law.weight(x) for x in words(law.ports))
        assert engine.partition() == exact == law.relative_partition(F(1,3))
        full_atom(law, engine.sample(rng))
        count += 2**len(law.ports)
    return count


def cubic_ising_and_matching_controls(decorated):
    checks = matching_checks = patched = feasible = 0
    for n in (4,6,8):
        ring = [(i,(i+1)%n) for i in range(n)]
        chords = [(i,i+n//2) for i in range(n//2)]
        edges = ring + chords
        adjacency = [[v for u,v in edges if u == i]+[u for u,v in edges if v == i]
                     for i in range(n)]
        matchings = (chords, ring[0::2], ring[1::2])
        for matching in matchings:
            rows = [(s*(v+1),s*(w+1),n+i+1) for i,(v,w) in enumerate(edges)
                    for s in [1 if (v,w) in matching else -1]]
            law = ObservedLeafLaw(rows,decorated,{row[2]:0 for row in rows})
            h = law.h
            lam2, b2 = h[0]*h[2]/h[1]**2, h[0]/h[2]
            assert 0 < lam2 < F(1,2**240) and F(1,4) < h[1]/h[2] < 1
            ref = law.weight(dict.fromkeys(law.ports,0))
            if n == 4:
                full_atom(law, law.sample(Random(87)))
            for x in words(law.ports):
                equal = sum(x[v+1] == x[w+1] for v,w in edges)
                rhs = b2**sum(x.values()) * lam2**(equal-len(edges))
                assert law.weight(x)**2 == ref**2*rhs
                ok = all((x[abs(v)] ^ (v<0)) or (x[abs(w)] ^ (w<0)) for v,w,_ in rows)
                assert ok == (equal == 0)
                feasible += ok
                checks += 1
        # Every source in a paired deletion has at least d-2 allowable neighbors,
        # even for a perfect matching which is not invariant under swapping the sheets.
        for perm in product(*adjacency):
            if len(set(perm)) != n:
                continue
            protected = {(i,n+v) for i,v in enumerate(perm)}
            allowed = [(v,w) for v,w in edges if (v,n+w) not in protected and (w,n+v) not in protected]
            assert all(sum(i in e for e in allowed) >= 1 for i in range(n))
            matching_checks += n
            for v,w in allowed:
                retained = {(i,n+j) for i,nb in enumerate(adjacency) for j in nb}
                retained -= {(v,n+w),(w,n+v)}
                assert protected <= retained
                joined = list(retained) + [(a+2*n,b+2*n) for a,b in retained]
                joined += [(a,a+2*n) for a in (v,w,n+v,n+w)]
                assert set(Counter(x for edge in joined for x in edge).values()) == {3}
                assert all(a!=b for a,b in joined)
                patched += 1
    return checks, matching_checks, patched, feasible


def padded_prefix_controls(decorated):
    clauses = ((1,-2,3),)
    _, last, blocks = print_native(clauses,decorated)
    masks = literal_masks(blocks[0])
    padded_width = 256*len(masks)
    cells = defaultdict(Counter)
    # Pin the source leaf false, then observe a mixed group of private and source sites.
    probes = [1,last,2,5]
    for word in range(1 << last):
        if word >> 2 & 1:
            continue
        key = tuple((word >> (j-1)) & 1 for j in probes)
        cells[key][loss(masks,word)] += 1
    true = {bits:sum(n*COLD**j for j,n in hist.items()) for bits,hist in cells.items()}
    counts = {bits:sum(n*(1 << (padded_width-256*j)) for j,n in hist.items())
              for bits,hist in cells.items()}
    xi = F(1,40*len(probes))
    checks = 0
    for depth in range(len(probes)):
        for prefix in product(BITS,repeat=depth):
            child = [sum(v for key,v in counts.items() if key[:depth+1] == prefix+(b,)) for b in BITS]
            mass = [sum(v for key,v in true.items() if key[:depth+1] == prefix+(b,)) for b in BITS]
            assert all(x == y * 2**padded_width for x,y in zip(child,mass))
            for a,b in product((1-xi,1+xi),repeat=2):
                guess = [a*child[0], b*child[1]]
                for j in BITS:
                    assert (1-xi)**2 * guess[j]/sum(guess) >= (1-4*xi)*mass[j]/sum(mass)
                    checks += 1
    assert (1-4*xi)**len(probes) >= F(9,10)
    return checks


def main():
    rng = Random(77132)
    for d in (False, True):
        print("decorated",d,"literal words, pin masses, full draws",signed_atom_controls(d,rng), flush=True)
        print("core atoms, conditional ratios, full draws",enumerated_cores(d,rng), flush=True)
        print("truncated cycle depth",truncated_cycle(d,rng), flush=True)
        print("separated rows, false leaves, depth",pin_geometry(d), flush=True)
        print("matching rows, pins, core atoms",full_matching_draw(d,rng),flush=True)
        print("boundary gap, real root probabilities, connected rows",boundary_controls(d),flush=True)
        print("balanced four-regular physical weights",ising_controls(d),flush=True)
        print("degree-two transfer atoms",cycle_transfers(d,rng),flush=True)
        print("cubic weights, surviving matching addresses, joins, feasible words",
              cubic_ising_and_matching_controls(d),flush=True)
        print("padded native prefix coin bounds",padded_prefix_controls(d),flush=True)
    print("adversarial product minimax cells",minimax_controls())


if __name__ == "__main__":
    main()
