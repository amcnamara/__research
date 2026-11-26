"""Check backward-cut parity, moment filtering of cubic binary CSP, and separating matrices."""

from itertools import combinations, product
from random import Random

from quadratic_pair_dichotomy import image, parity, rank
from flat_normal_witnesses import COLORS, TABLE, odd_zero_sum


def affine(row, word):
    mask, bit = row
    return parity(mask & word) ^ bit


def output(rows, i, z):
    return affine(rows[2*i],z) | (affine(rows[2*i+1],z) << 1)


def prefix_valid(rows, k, z):
    return all(bool(output(rows,i,z)) != bool(z >> (3*i) & 7) for i in range(k))


def backward_rank(rows, p):
    return rank([mask >> (3*p) for mask,_ in rows[:2*p]])


def parity_query(rows, p, prefix):
    n = len(rows) // 2
    r = backward_rank(rows,p)
    ans = 0
    for size in range(min(n-p,r)+1):
        for sites in combinations(range(p,n),size):
            for normal in product(range(8), repeat=size):
                z = prefix | sum(v << (3*i) for i,v in zip(sites,normal))
                if prefix_valid(rows,p,z) and all(output(rows,i,z)==0 for i in sites):
                    ans ^= 1
    return ans


def witness(rows):
    n = len(rows)//2
    z = 0
    for i in range(n):
        for v in range(8):
            new = z | (v << (3*i))
            if parity_query(rows,i+1,new):
                z = new
                break
        else:
            raise AssertionError('no odd transition')
    assert prefix_valid(rows,n,z)
    return z


def test_prefix(rng):
    comparisons = constructions = 0
    for n in range(1,5):
        for _ in range(5):
            rows = [(rng.getrandbits(3*n),rng.randrange(2)) for _ in range(2*n)]
            counts = [{} for _ in range(n+1)]
            for z in range(1 << (3*n)):
                if prefix_valid(rows,n,z):
                    for p in range(n+1):
                        u = z & ((1 << (3*p))-1)
                        counts[p][u] = counts[p].get(u,0)^1
            for p in range(n+1):
                for u in range(1 << (3*p)) if p<3 else [rng.getrandbits(3*p) for _ in range(18)]:
                    assert parity_query(rows,p,u)==counts[p].get(u,0)
                    comparisons += 1
            witness(rows)
            constructions += 1
    return comparisons,constructions


def source_network(domains, constraints):
    # Each pattern incidence uses its own private source coordinate.
    slots = [0]*len(domains)
    sources = {(v,a):i for i,(v,a) in enumerate((v,a) for v,d in enumerate(domains) for a in d)}
    layer = []
    for v,w,allowed in constraints:
        a_slot, b_slot = slots[v], slots[w]
        slots[v] += 1
        slots[w] += 1
        layer.append([(3*sources[v,a]+a_slot,3*sources[w,b]+b_slot) for a,b in allowed])
    assert all(s==3 for s in slots)
    return len(sources),layer


def sentinel_instance(ns, layer):
    probes = 3*len(layer)
    sentinels = (probes+1)//2
    rows = [(0,0)]*(2*(sentinels+ns))
    detector = sentinels+ns
    for e,pairs in enumerate(layer):
        group = list(range(detector,detector+len(pairs)))
        for h in range(3):
            rows[3*e+h] = (sum(1 << (3*i+h) for i in group),1)
        for j,k in pairs:
            rows.extend([(1 << (3*sentinels+j),1),(1 << (3*sentinels+k),1)])
        detector += len(pairs)
    prefix = sum(1 << (3*i) for i in range(sentinels))
    return rows,sentinels,prefix


def actual_detector_tables(ns,layer):
    # Summing over the actual seven possible normals of each active detector.
    # Cache the XOR distribution after exactly h active detectors in a group.
    counts = [[1]+[0]*7]
    for _ in range(max(map(len,layer),default=0)):
        previous = counts[-1]
        counts.append([sum(previous[g ^ z] for z in range(1,8)) for g in range(8)])
    answer = 0
    for blocks in product(range(1,8), repeat=ns):
        word = sum(z << (3*i) for i,z in enumerate(blocks))
        par = 1
        for group in layer:
            active = sum((word >> a & 1) & (word >> b & 1) for a,b in group)
            par &= counts[active][7] % 2
        answer ^= par
    return answer


def test_csp(rng):
    comparisons = direct = 0
    # Two pattern vertices joined by three differently constrained parallel edges.
    # Their repeated incidences are distinct, as in the cubic equality-copy construction.
    for size in (1,2):
        domains = [range(size),range(size)]
        pairs = list(product(*domains))
        for test in range(20):
            edges = [(0,1,[p for p in pairs if rng.randrange(2)]) for _ in range(3)]
            ns, layer = source_network(domains,edges)
            expected = sum(all(p in group for _,_,group in edges) for p in pairs)%2
            assert actual_detector_tables(ns,layer) == expected
            rows,p,prefix = sentinel_instance(ns,layer)
            assert max(backward_rank(rows,i) for i in range(len(rows)//2+1)) <= 9
            if size == 1:
                tail = len(rows)//2-p
                true = sum(prefix_valid(rows,len(rows)//2,prefix | (w << (3*p)))
                           for w in range(1 << (3*tail))) % 2
                assert true == expected
                direct += 1
            comparisons += 1
    return comparisons,direct


def test_clique(rng):
    # Each position is an occurrence in a color's equality cycle.
    verified = 0
    for h in (4,5):
        occurrences = [(u,v) for u in range(h) for v in range(h) if u!=v]
        for _ in range(15):
            allowed = {(u,v):set(p for p in product((0,1),repeat=2) if rng.randrange(2))
                       for u,v in combinations(range(h),2)}
            constraints = []
            for i in range(h):
                indices = [occurrences.index((i,j)) for j in range(h) if j!=i]
                constraints.extend((a,b,{(0,0),(1,1)}) for a,b in zip(indices,indices[1:]+indices[:1]))
            for (u,v), pairs in allowed.items():
                constraints.append((occurrences.index((u,v)),occurrences.index((v,u)),pairs))
            _,layer = source_network([range(2)]*len(occurrences),constraints)
            assert len(layer)*2 == 3*h*(h-1)
            direct = sum(all((x[u],x[v]) in pairs for (u,v),pairs in allowed.items())
                         for x in product((0,1),repeat=h))
            # Propagate all equality constraints and enumerate on their components.
            eqs = constraints[:len(occurrences)]
            comps = [{i} for i in range(len(occurrences))]
            for a,b,_ in eqs:
                left, right = next(c for c in comps if a in c),next(c for c in comps if b in c)
                if left != right:
                    left.update(right)
                    comps.remove(right)
            induced = [next(i for i,c in enumerate(comps) if j in c) for j in range(len(occurrences))]
            counted = sum(all((x[induced[a]],x[induced[b]]) in pairs for a,b,pairs in constraints)
                          for x in product((0,1),repeat=len(comps)))
            assert counted == direct
            verified += 1
    return verified


def separating(blocks):
    rows = []
    for g in range(blocks):
        for i in range(6):
            start = g*18
            first = sum(1 << (start+3*j+i%2) for j in range(6))
            second = (4 << (start+3*((i-1)%6))) ^ (5 << (start+3*((i-2)%6)))
            if i%2==0:
                first ^= sum(1 << (18*h+2) for h in range(g))
                if g==0:
                    first ^= 1 << (18*(blocks-1)+2)
            rows.extend([(first,0),(second,0)])
    return rows


def test_one_bit():
    # Sentinel, three edge sites, then the three guards in topological order.
    rows = [(1 << 18,1),(0,0)] + [(0,0)]*6
    for pos in range(3):
        j = 2-pos
        next_bit = (1 << (3*(3+pos)),1) if pos else (0,0)
        rows.extend([next_bit,(sum(1 << (3*e+j) for e in (1,2,3)),0)])
    assert max(backward_rank(rows,j) for j in range(8)) == 1
    accepted = 0
    for normals in product(range(1,8), repeat=3):
        edge_word = 1 | sum(v << (3*i) for i,v in enumerate(normals,1))
        extensions = sum(prefix_valid(rows,7,edge_word | (guard_word << 12))
                         for guard_word in range(1 << 9))
        assert extensions == (64 if normals[0] ^ normals[1] ^ normals[2] == 0 else 0)
        accepted += bool(extensions)
    return accepted


def check_table_weight():
    tau = set(a for points in COLORS for a in odd_zero_sum(points))
    supported = [u | (z << 4) | ((TABLE[u] if z == 0 else 0) << 7)
                 for z in range(8) for u in tau]
    monomials = [0] + [1 << i for i in range(9)] + [1 << i | 1 << j for i,j in combinations(range(9),2)]
    for mask in monomials:
        assert (sum(w & mask == mask for w in supported) % 2) == (mask == 3 << 7)
    assert all(sum(TABLE[u] == c for u in tau)%2 for c in [1,2,3]) and len(tau)%2
    return len(monomials)


if __name__=='__main__':
    rng = Random(328053)
    print('prefix comparisons, exact witnesses',test_prefix(rng))
    print('cubic detector parity tests, whole normal-cube enumerations',test_csp(rng))
    print('parsimonious clique/equality-cycle checks',test_clique(rng))
    for blocks in (2,3,6):
        rows = separating(blocks)
        print('sites, backward width, overall rank',len(rows)//2,
              max(backward_rank(rows,p) for p in range(len(rows)//2+1)),rank([r for r,_ in rows]))
    print('one-bit width: pinned triangle edge assignments accepting of 343',test_one_bit())
    print('fixed seven-input table weighted moments',check_table_weight())
