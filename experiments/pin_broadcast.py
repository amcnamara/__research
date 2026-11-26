"""Check affine witness sections, reciprocal feedback and adversarial pin contexts."""

from itertools import combinations
from random import Random

from quadratic_pair_dichotomy import bits, image, parity, rank, solve_columns


def graph(n, mask):
    rows = [0]*n
    for j,(u,v) in enumerate(combinations(range(n),2)):
        if mask >> j & 1:
            rows[u] |= 1 << v
            rows[v] |= 1 << u
    return rows


def even(rows, x, marks=0):
    return all(parity(rows[i] & x) == (marks >> i & 1) for i in bits(x))


def diagonal_completion(rows):
    cols = list(rows)
    for i in range(len(rows)):
        mask = (2 << i)-1
        if rank([c & mask for c in cols[:i+1]]) == i:
            cols[i] ^= 1 << i
        assert rank([c & mask for c in cols[:i+1]]) == i+1
    return cols


def transpose(columns, word):
    return sum(parity(c & word) << i for i,c in enumerate(columns))


def section_checks(rng):
    words = charts = 0
    for n in range(1,8):
        for r in range(1,6):
            for _ in range(5):
                A = graph(n,rng.getrandbits(n*(n-1)//2))
                B = graph(r,rng.getrandbits(r*(r-1)//2))
                C = [rng.getrandbits(n) for _ in range(r)]
                support = rng.randint(1,(1<<n)-1)
                sites = list(bits(support))
                compact = lambda x: sum((x >> j & 1) << i for i,j in enumerate(sites))
                expand = lambda y: sum((y >> i & 1) << j for i,j in enumerate(sites))
                packed_A = [compact(A[j]) for j in sites]
                D = diagonal_completion(packed_A)
                injections = [compact(c) for c in C]
                slope = [expand(solve_columns(D,c)) for c in injections]
                correction = [transpose(C,col) for col in slope]
                assert all((correction[i]>>j & 1)==(correction[j]>>i & 1)
                           for i,j in combinations(range(r),2))
                base = rng.getrandbits(r)
                baseline = image(A,support)^image(C,base)
                marks_out = rng.getrandbits(r)
                pins = sum(1 << j for j in rng.sample(sites,rng.randrange(min(3,len(sites))+1)))
                good = 0
                for z in range(1<<r):
                    x = support ^ image(slope,z^base)
                    assert even(A,x,baseline ^ image(C,z))
                    if x & pins != pins:
                        continue
                    good += 1
                    raw_external = image(B,z)^transpose(C,x)^marks_out
                    reduced_external = image(B,z)^transpose(C,support)^image(correction,z^base)^marks_out
                    assert raw_external == reduced_external
                    words += 1
                assert good * (1 << pins.bit_count()) >= 1 << r
                charts += 1
    return charts,words


def add_edge(rows,a,b):
    rows[a] |= 1 << b
    rows[b] |= 1 << a


def context_checks(rng):
    worked = connected = 0
    for r in range(2,8):
        for _ in range(25):
            n = rng.randint(2,8)
            k = rng.randint(1,min(3,r-1,n))
            a = graph(n,rng.getrandbits(n*(n-1)//2))
            port_edges = graph(r,rng.getrandbits(r*(r-1)//2))
            full_i, full_p = (1<<n)-1,(1<<r)-1
            # Complete cross-edge margins to make the all-ones local witness even.
            cross = [rng.getrandbits(n-1) for j in range(r-1)]
            for j,c in enumerate(cross):
                cross[j] |= (parity(c)^parity(port_edges[j])) << (n-1)
            cross.append(image(a,full_i) ^ image(cross,(1<<len(cross))-1))
            assert all(parity(c)==parity(port_edges[j]) for j,c in enumerate(cross))
            outside_pins = rng.randrange(k+1)
            pins_i = sum(1 << j for j in rng.sample(range(n),k-outside_pins))
            pins_p = sum(1 << j for j in rng.sample(range(r),outside_pins))
            mat = diagonal_completion(a)
            slope = [solve_columns(mat,c) for c in cross]
            misses = [w for w in range(1,1<<r) if not (w & pins_p) and not (image(slope,w) & pins_i)]
            assert len(misses) >= (1 << (r-k))-1
            z = full_p ^ rng.choice(misses)
            x = full_i ^ image(slope,z ^ full_p)
            assert even(a,x,image(cross,z)) and x & pins_i == pins_i and z & pins_p == pins_p
            defect = z & (transpose(cross,x) ^ image(port_edges,z))
            odd = list(bits(defect))
            assert len(odd)%2==0
            host = [0]*r
            active = z
            for j,h in zip(odd[::2],odd[1::2]):
                middle = len(host)
                host.append(0)
                add_edge(host,j,middle)
                add_edge(host,h,middle)
                active |= 1 << middle
            u = next(bits(full_p ^ z))
            v = (u+1)%r
            add_edge(host,u,v)
            assert max(row.bit_count() for row in host) <= 2
            # The host and gadget may both own port edge uv; union is simple.
            def validate_host():
                assert host[u] == 1 << v
                joint = [h | (port_edges[i] if i < r else 0) for i,h in enumerate(host)]
                assert even(joint,active,transpose(cross,x))
            validate_host()
            worked += 1
            todo = set(range(len(host)))
            components = []
            while todo:
                nodes = {min(todo)}
                queue = list(nodes)
                for j in queue:
                    for h in bits(host[j]):
                        if h not in nodes:
                            nodes.add(h)
                            queue.append(h)
                ends = sorted(h for h in nodes if host[h].bit_count()<=1)
                if len(ends)==1:
                    ends += ends
                if u in ends:
                    components.insert(0,(u,next(h for h in ends if h!=u)))
                else:
                    components.append(tuple(ends))
                todo -= nodes
            for (_,j),(h,_) in zip(components,components[1:]):
                middle = len(host)
                host.append(0)
                add_edge(host,j,middle)
                add_edge(host,h,middle)
            validate_host()
            assert sum(row.bit_count() for row in host)==2*(len(host)-1)
            assert max(row.bit_count() for row in host)<=2
            connected += 1
    return worked,connected


def cycle_checks():
    checked = 0
    for n in range(3,10):
        rows = [1 << ((i-1)%n) | 1 << ((i+1)%n) for i in range(n)]
        bad_pairs = {(1 << i) | (1 << ((i+1)%n)) for i in range(1,n)}
        for m in range(1<<n):
            actual = any(even(rows,x,m) for x in range(3,1<<n,4))
            assert actual == (m.bit_count()!=1 and m not in bad_pairs)
            checked += 1
    return checked


def suite_checks(rng):
    queries = negatives = same = 0
    for r in (2,3,4):
        full = (1 << r)-1
        for _ in range(50):
            n = rng.randrange(1,5)
            A = graph(n,rng.getrandbits(n*(n-1)//2))
            B = graph(r,rng.getrandbits(r*(r-1)//2))
            C = [rng.getrandbits(n) for _ in range(r)]
            ip = rng.getrandbits(n)
            bp = rng.getrandbits(r)
            k = ip.bit_count()+bp.bit_count()
            local = [(z,x) for z in range(1<<r) for x in range(1<<n)
                     if z & bp == bp and x & ip == ip and even(A,x,image(C,z))]

            def glued(u):
                available = list(combinations([i for i in range(r) if i!=u],2))
                rows = list(B)+[0]*len(available)
                for j,(p,q) in enumerate(available,r):
                    add_edge(rows,j,p)
                    add_edge(rows,j,q)
                if u is not None:
                    add_edge(rows,u,(u+1)%r)
                return any(even(rows,z | (aux << r),transpose(C,x)) for z,x in local
                           for aux in range(1 << len(available)))

            positive = glued(None)
            assert positive == bool(local)
            forced = full if local else 0
            for z,_ in local:
                forced &= z
            if local:
                assert forced.bit_count() <= k
            for u in range(r):
                answer = glued(u)
                assert answer==positive or (forced >> u & 1)
                same += answer==positive
                negatives += 1
            queries += 1
    return queries,negatives,same


if __name__=='__main__':
    rng = Random(849116)
    print('affine sections, flat points with feedback',section_checks(rng))
    print('linear-forest and connected path countercontexts',context_checks(rng))
    print('pinned cycle exact mark responses',cycle_checks())
    print('fixed-suite attachments, negative comparisons, identical replies',suite_checks(rng))
