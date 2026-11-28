"""Test a single oriented native switch graph with masks and symbolic switch weights."""
from itertools import product
from math import atan2
from random import Random

from odd_characteristic_equations_on_a_free_mask import multiply as binary_multiply

# GF(9), theta^2=-1; integers 0,1,2 embed the base field.
def field_add(a, b):
    return (a % 3+b % 3) % 3 + 3*((a//3+b//3) % 3)


def field_mul(a, b):
    return (a % 3*(b % 3)-a//3*(b//3)) % 3 + 3*((a % 3*(b//3)+a//3*(b % 3)) % 3)


ADD = [[field_add(i,j) for j in range(9)] for i in range(9)]
MUL = [[field_mul(i,j) for j in range(9)] for i in range(9)]
NEG = [MUL[2][i] for i in range(9)]
INV = [0]+[next(j for j in range(1,9) if MUL[i][j] == 1) for i in range(1,9)]


def pfaffian(matrix):
    size = len(matrix)
    if size % 2:
        return 0
    result = 1
    for i in range(0, size, 2):
        j = next((k for k in range(i+1, size) if matrix[i][k]), None)
        if j is None:
            return 0
        if j != i+1:
            matrix[i+1], matrix[j] = matrix[j], matrix[i+1]
            for row in matrix:
                row[i+1], row[j] = row[j], row[i+1]
            result = NEG[result]
        pivot = matrix[i][i+1]
        result = MUL[result][pivot]
        for j in range(i+2, size):
            a, b = matrix[i][j], matrix[i+1][j]
            if a == b == 0:
                continue
            a, b = MUL[INV[pivot]][NEG[a]], MUL[INV[pivot]][b]
            for k in range(j+1, size):
                change = ADD[MUL[a][matrix[i+1][k]]][MUL[b][matrix[i][k]]]
                if change:
                    matrix[j][k] = ADD[matrix[j][k]][change]
                    matrix[k][j] = NEG[matrix[j][k]]
    return result


def logical_fan(n):
    pos = [(0,3)]+[(v,0) for v in range(1,n+1)]
    clauses = [((0,i,i+1), (2,2,1), ((2*i+1)/3,1)) for i in range(1,n)]
    return pos, list(range(n+1)), clauses


def positive_ladder(n):
    pos, clauses = [], []
    def site(x,y):
        pos.append((x,y))
        return len(pos)-1
    def test(a,b,c,x,y):
        clauses.append(((a,b,c),(1,1,1),(x,y)))
    refs = [site(10*i,6) for i in range(n-1)]
    live = [site(10*i,0) for i in range(n)]
    for i in range(n-1):
        left = 10*i
        neg = site(left+7,0)
        test(refs[i],live[i],neg,left+1,2)
        a, z = site(left+8.5,0.4),site(left+8.5,-0.4)
        test(a,neg,z,left+7.75,0)
        test(a,live[i+1],z,left+9.25,0)
        if i+1 < n-1:
            p,q = site(left+5,6.7),site(left+5,6.2)
            test(refs[i],refs[i+1],p,left+5,7)
            test(refs[i],refs[i+1],q,left+5,6.06)
            test(p,q,refs[i+1],left+6.5,6.28)
    return pos, [refs[0]]+live, clauses


def planar_switch(specification, site_twist=0):
    positions, boundary, clauses = specification
    pos = positions.copy()
    assert len(boundary) % 2 == 0  # no unused collector outlet needed in these controls
    def point(x, y):
        pos.append((x,y))
        return len(pos)-1
    ports = {v: [] for v in range(len(pos))}
    old = []
    ordinary = {}
    def edge(u, v, weight=1, switch=None):
        old.append((u, v, weight, switch))
        return len(old)-1
    twisted = {v for j,v in enumerate(boundary[1:]) if site_twist >> j & 1}
    for row, weights, coords in clauses:
        c = point(*coords)
        ordinary[c] = [edge(c,v,NEG[weight] if v in twisted else weight)
                       for v,weight in zip(row,weights)]
    collector = point(-2,-300*len(boundary))
    ports[collector] = []
    for index, i in enumerate(boundary):
        x,y = pos[i]
        cx,cy = pos[collector]
        switch = point((x+cx)/2, (y+cy)/2)
        ordinary[switch] = [edge(switch,i,1,(index,False)),edge(switch,collector,1,(index,True))]
    for e, (u,v,_,_) in enumerate(old):
        for k in (u,v):
            if k in ports:
                ports[k].append(e)
    def cyclic(v, edges):
        def direction(e):
            u, w, _, _ = old[e]
            p = w if v == u else u
            return atan2(pos[p][1]-pos[v][1], pos[p][0]-pos[v][0])
        return sorted(edges, key=direction)
    rotation, connectors, raw = [], {}, []
    def vertices(k):
        first = len(rotation)
        rotation.extend([] for _ in range(k))
        return tuple(range(first,first+k))
    def raw_edge(u, v, weight=1, switch=None):
        raw.append((u,v,weight,switch))
        return len(raw)-1
    for v, edges in ordinary.items():
        a, = vertices(1)
        rotation[a] = [('old',e) for e in cyclic(v,edges)]
        for e in edges:
            connectors[v,e] = a
    for v, edges in ports.items():
        edges = cyclic(v,edges)
        d = len(edges)
        groups = [vertices(min(d,3)) for _ in range(max(1,d-2))]
        inside = {}
        for group in groups:
            for k, a in enumerate(group):
                if len(group) > 2 or k == 0:
                    b = group[(k+1) % len(group)]
                    if a != b:
                        j = raw_edge(a,b)
                        inside[a,b] = inside[b,a] = j
        outer = {}
        for left, right in zip(groups,groups[1:]):
            j = raw_edge(left[-1],right[0])
            outer[left[-1]] = outer[right[0]] = ('raw',j)
        available = [a for group in groups for a in group if a not in outer]
        assert len(available) == len(edges)
        for a, e in zip(available,edges):
            outer[a] = ('old',e)
            connectors[v,e] = a
        for group in groups:
            for k, a in enumerate(group):
                neighbors = [group[(k+1) % len(group)],group[k-1]]
                rotation[a] = [outer[a]]+[('raw',inside[a,b]) for b in dict.fromkeys(neighbors) if b != a]
    old_to_raw = [raw_edge(connectors[u,e],connectors[v,e],weight,switch)
                  for e,(u,v,weight,switch) in enumerate(old)]
    for a, labels in enumerate(rotation):
        rotation[a] = [old_to_raw[e] if kind == 'old' else e for kind,e in labels]
    faces, seen = [], set()
    for u, edges in enumerate(rotation):
        for e in edges:
            if (u,e) in seen:
                continue
            at, along = u, e
            face = []
            while (at,along) not in seen:
                seen.add((at,along))
                a,b,_,_ = raw[along]
                v = a if at == b else b
                face.append((along,at < v))
                index = rotation[v].index(along)
                at, along = v, rotation[v][(index+1) % len(rotation[v])]
            faces.append(face)
    assert len(rotation)-len(raw)+len(faces) == 2
    equations = {}
    for face in faces[1:]:
        row, rhs = 0, 1
        for e, forward in face:
            row ^= 1 << e
            rhs ^= forward
        for k in sorted(equations):
            if row >> k & 1:
                row ^= equations[k][0]
                rhs ^= equations[k][1]
        if row:
            k = (row & -row).bit_length()-1
            equations[k] = (row,rhs)
        else:
            assert not rhs
    flips = 0
    for k in sorted(equations,reverse=True):
        row, rhs = equations[k]
        flips |= (rhs ^ ((row & flips).bit_count() % 2)) << k
    signed = [(min(u,v),max(u,v),2*w % 3 if flips >> j & 1 else w,switch)
              for j,(u,v,w,switch) in enumerate(raw)]
    return len(rotation), signed


def evaluate(model, scalars, mask=None):
    size, edges = model
    matrix = [[0]*size for _ in range(size)]
    if mask is not None:
        reference = mask.bit_count() % 2
    for u,v,w,switch in edges:
        if switch is not None:
            i, selected = switch
            if mask is not None:
                required = (mask >> (i-1)) & 1 if i else reference
                if selected != required:
                    continue
            elif selected and i:
                w = MUL[w][scalars[i-1]]
        matrix[u][v] = ADD[matrix[u][v]][w]
        matrix[v][u] = NEG[matrix[u][v]]
    return pfaffian(matrix)


def list_modes(model, n, rng):
    calls = 0
    def visit(prefix):
        nonlocal calls
        for _ in range(12):
            point = prefix + tuple(rng.randrange(9) for _ in range(n-len(prefix)))
            calls += 1
            if evaluate(model,point):
                break
        else:
            return []
        if len(prefix) == n:
            return [prefix]
        return visit(prefix+(1,)) + visit(prefix+(2,))
    return visit(()), calls


def hashed_candidates(replies, n):
    # x^6+x+1 is irreducible. 64 exceeds (n-1)n in our fixtures.
    q, modulus = 64, 0b1000011
    assert (n-1)*n < q
    found = set()
    for t in range(q):
        powers = [1]
        for _ in range(1,n):
            powers.append(binary_multiply(powers[-1], t, modulus))
        masks = [sum(((power & u).bit_count() % 2) << i for i,power in enumerate(powers))
                 for u in range(q)]
        # Fast Walsh transforms, with common normalizer q suppressed in ratios.
        def buckets(shift):
            vals = [replies[h ^ shift] for h in masks]
            length = 1
            while length < q:
                for start in range(0,q,2*length):
                    for j in range(start,start+length):
                        a,b = vals[j],vals[j+length]
                        vals[j],vals[j+length] = (a+b) % 3,(a-b) % 3
                length *= 2
            return vals
        baseline = buckets(0)
        neighbors = [buckets(1 << i) for i in range(n)]
        for j,c in enumerate(baseline):
            if c and all(row[j] for row in neighbors):
                found.add(sum((row[j] != c) << i for i,row in enumerate(neighbors)))
    return found


def canonical_fill(bits):
    n = len(bits)
    assignment = [0]*(n-1) + list(bits)
    for i in range(n-1):
        assignment.extend((1-bits[i+1], 0, 1))
        if i+1 < n-1:
            assignment.extend((1,1))
    return assignment


def coupled_control():
    n, side = 3, 4
    count = side*side
    model = planar_switch(positive_ladder(n))
    local = [evaluate(model,None,h) for h in range(1 << n)]
    rng = Random(20261128)
    orders, spectra = [], []
    for _ in range(count):
        order = list(range(n))
        rng.shuffle(order)
        orders.append(order)
        spectra.append([local[sum(((h >> order[i]) & 1) << i for i in range(n))]
                        for h in range(1 << n)])
    def score(h):
        value = 1
        for row,mask in zip(spectra,h):
            value = value*row[mask] % 3
        return value
    choices = []
    for v in range(count):
        h = [0]*count
        projected = []
        for index in range(1 << n):
            h[v] = index
            projected.append(score(h))
        candidates = hashed_candidates(projected,n)
        # On the finite control the exact local coefficient is checked by direct inversion.
        found = [x for x in candidates if sum(value*(-1)**((x & i).bit_count())
                                               for i,value in enumerate(projected)) % 3]
        assert len(found) == n+1
        choices.append(found)
    # Only these edge tables are given to the transport solver.
    planted_label = rng.randrange(n+1)
    maps = []
    for domain in choices:
        perm = domain.copy()
        rng.shuffle(perm)
        maps.append(perm)
    cycle = [j for j in range(n+1) if j != planted_label]
    twist = dict(zip(cycle,cycle[1:]+cycle[:1]))
    twist[planted_label] = planted_label
    edges = [(v,w) for v in range(count) for w in (v+1,v+side)
             if w < count and (w == v+side or v//side == w//side)]
    adjacency = [[] for _ in range(count)]
    for index,(u,v) in enumerate(edges):
        table = {maps[u][j]:maps[v][twist[j] if index == 0 else j] for j in range(n+1)}
        adjacency[u].append((v,table))
        adjacency[v].append((u,{b:a for a,b in table.items()}))
    accepted = []
    for root in choices[0]:
        reached = {0:root}
        order = [0]
        consistent = True
        for u in order:
            for v,rule in adjacency[u]:
                candidate = rule[reached[u]]
                if v in reached:
                    consistent &= reached[v] == candidate
                else:
                    reached[v] = candidate
                    order.append(v)
        if consistent:
            accepted.append([reached[v] for v in range(count)])
    assert accepted == [[perm[planted_label] for perm in maps]]
    for word,order in zip(accepted[0],orders):
        assignment = canonical_fill([(word >> j) & 1 for j in order])
        assert all(len({assignment[v] for v in row}) == 2 for row,_,_ in positive_ladder(n)[2])
    assert abs(score([0]*count)) > 0
    return count,len(edges),(n+1)**count


def independent_controls():
    spec = positive_ladder(3)
    pos, boundary, clauses = spec
    counts = {}
    for word in product(range(2), repeat=len(pos)):
        if all(len({word[v] for v in row}) == 2 for row, _, _ in clauses):
            label = tuple(word[v] ^ word[boundary[0]] for v in boundary[1:])
            counts[label] = counts.get(label,0)+1
    assert len(counts) == 8  # true integer support before using extra verifier checks
    assert {v for v,w in counts.items() if w % 3} == {(1,)*j+(0,)*(3-j) for j in range(4)}
    old = planar_switch(spec)
    base = [evaluate(old,None,m) for m in range(8)]
    degree = [sum(v in row for row,_,_ in clauses) for v in boundary[1:]]
    for twist in range(8):
        new = planar_switch(spec,twist)
        constant = sum(d*((twist >> j) & 1) for j,d in enumerate(degree))
        for mask in range(8):
            assert evaluate(new,None,mask) == base[mask] * (-1)**(constant+(mask & twist).bit_count()) % 3
    # Independent rank-two update of the all-ones skew matrix in base characteristic.
    for n in (3,6,7,9):
        c = (n+1) % 3
        for h in range(1 << n):
            subset = [i+1 for i in range(n) if h >> i & 1]
            if len(subset) % 2:
                subset.append(n+1)
            matrix = [[(1+2*(i-j)*c) % 3 if i < j else (-1-2*(j-i)*c) % 3 if j < i else 0
                       for j in subset] for i in subset]
            target = sum((-1)**((h & ((1 << j)-1)).bit_count()) for j in range(n+1))
            assert c*pfaffian(matrix) % 3 == target % 3


def native_controls():
    results = []
    for n, build in ((3,logical_fan),(5,logical_fan),(7,logical_fan),(3,positive_ladder),(5,positive_ladder)):
        model = planar_switch(build(n))
        prefixes = [((2,)*j+(1,)*(n-j)) for j in range(n+1)]
        scale = None
        signed = []
        for mask in range(1 << n):
            pf = evaluate(model,None,mask)
            signed.append(pf)
            exact = sum((-1)**((mask & ((1 << j)-1)).bit_count()) for j in range(n+1)) % 3
            if exact:
                if scale is None:
                    scale = pf*exact % 3
                assert scale and pf == scale*exact % 3
            else:
                assert not pf
        for j in range(n+1):
            dot = sum((p if p < 2 else -1) * (-1)**((mask & ((1 << j)-1)).bit_count())
                      for mask,p in enumerate(signed))
            assert abs(dot) == 1  # normalizing divides by 2^n
        candidates = hashed_candidates(signed,n)
        assert {(1 << j)-1 for j in range(n+1)} <= candidates
        modes, calls = list_modes(model,n,Random(100+n))
        assert set(modes) == set(prefixes)
        # Logarithmically many parity checks leave many words before applying the filter.
        addresses = list(range(1 << n.bit_length()))
        Random(900+n).shuffle(addresses)
        columns = [a ^ b for a,b in zip(addresses[:n],addresses[1:n+1])]
        hidden = n//2+1
        required = addresses[0] ^ addresses[hidden]
        accepted = []
        for signs in modes:
            bits = [int(v == 2) for v in signs]
            syndrome = 0
            for bit,column in zip(bits,columns):
                if bit:
                    syndrome ^= column
            if build == positive_ladder:
                assignment = canonical_fill(bits)
                assert all(len({assignment[v] for v in row}) == 2 for row,_,_ in build(n)[2])
            if syndrome == required:
                accepted.append(signs)
        assert accepted == [prefixes[hidden]]
        results.append((build.__name__,n,model[0],calls))
    return results


if __name__ == '__main__':
    panels,edges,modes = coupled_control()
    print(f'{panels} coupled positive panels, {edges} bijections, {modes} global modes, one verified word.')
    independent_controls()
    for name, n, size, calls in native_controls():
        print(f'{name}: {n} live bits, {size}-vertex native graph, {2**n} oriented mask minors, '
              f'{n+1} modes in {calls} prefix evaluations, every real correlation 1/{2**n} in magnitude.')
