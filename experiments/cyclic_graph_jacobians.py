"""Verify graph Jacobian transfers, cubic harmonic replacement and fixed-prime tower tests."""
from itertools import combinations, product
from math import gcd
from random import Random

from cyclic_euler_norms import bits, compile_cyclic, gcdbin, times
from semilinear_shift_grouping import independent


def taps(f, N):
    symmetric = times(f, sum(1 << (-j % N) for j in bits(f)), N)
    return sorted({(3*j+delta) % (3*N) for j in bits(symmetric) for delta in (-1,1)})


def laplacian(n, edges):
    rows = [0]*n
    for a,b in edges:
        v = (1 << a) ^ (1 << b)
        rows[a] ^= v
        rows[b] ^= v
    return rows


def cayley(n, steps, bipartite=False):
    if bipartite:
        return [(v, n+(v+s)%n) for v in range(n) for s in [0]+steps]
    return [(v, (v+s)%n) for v in range(n) for s in steps if s < n-s]


def path_ports(n, edges):
    ports = [[] for _ in range(n)]
    for edge, (a,b) in enumerate(edges):
        ports[a].append(2*edge)
        ports[b].append(2*edge+1)
    graph = [(2*j,2*j+1) for j in range(len(edges))]
    vertices = 2*len(edges)
    for incident in ports:
        for left,right in zip(incident,incident[1:]):
            graph.extend([(left,vertices),(vertices,right)])
            vertices += 1
    return vertices, graph


def graph_tests():
    count = total_ports = 0
    for L in (3, 5, 7):
        for f in range(1,1 << L):
            if f.bit_count() % 2 == 0:
                continue
            inv = sum(1 << (-j % L) for j in bits(f))
            union = gcdbin(times(f,inv,L), (1 << L) | 1).bit_length()-1
            N = 3*L
            steps = taps(f,L)
            assert 1 in steps and N-1 in steps and 0 not in steps
            for bipartite in (False,True):
                n = N*(1+bipartite)
                edges = cayley(N,steps,bipartite)
                assert n-len(independent(laplacian(n,edges))) == 1+3*union
                if L <= 5 and f < 8:
                    m,split = path_ports(n,edges)
                    assert m-len(independent(laplacian(m,split))) == 1+3*union
                    total_ports += 1
                count += 1
    guarded = 0
    for n in (1,2):
        for other in ([],[(-1,)],[(1,)],[(1,-n)]):
            clauses=[(n,)] + other
            f,L,_,C=compile_cyclic(n,clauses)
            sat=sum(all(any(((w >> (abs(v)-1)) & 1) == (v>0) for v in c) for c in clauses)
                    for w in range(1 << n))
            g = sum(1 << j for j in taps(f,L))
            assert gcdbin(g,(1 << (3*L)) | 1).bit_length()-2 == 6*C*sat
            guarded += 1
    return count,total_ports,guarded


def prism_tests():
    prism=[(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(0,3),(1,4),(2,5)]
    def tree(edges):
        # Rank of the incidence columns detects a spanning tree on six vertices.
        return len(independent([(1 << a) ^ (1 << b) for a,b in edges])) == 5
    trees=[set(edges) for edges in combinations(prism,5) if tree(edges)]
    assert len(trees)==75 and sum((0,1) in t for t in trees)==40
    D=prism[1:]
    L=laplacian(6,D)
    tests=0
    for u,v,a in product((0,1),repeat=3):
        words=[]
        for z in range(64):
            x=(z >> 0)&1
            y=(z >> 1)&1
            residual=sum(((z & row).bit_count() % 2) << i for i,row in enumerate(L))
            if residual == ((u^x) | ((v^y)<<1)) and x==a:
                words.append(y)
        assert words == ([a] if u==v else [])
        tests+=1
    return len(trees), tests


def remainder(a,p):
    while a.bit_length()>=p.bit_length():
        a ^= p << (a.bit_length()-p.bit_length())
    return a


def xpower(e,p):
    result=1
    value=2
    while e:
        if e&1:
            result=remainder(reduce_mul(result,value),p)
        value=remainder(reduce_mul(value,value),p)
        e//=2
    return result


def reduce_mul(a,b):
    out=0
    for i in bits(b):
        out ^= a << i
    return out


def divides_grouped(exps, h, u):
    rows={}
    for e in exps:
        q,r=divmod(e,u)
        rows[r]=rows.get(r,0)^xpower(q,h)
    return not any(rows.values())


def tower_tests(rng):
    # Direct small base factors for S={3,5}; the lifting threshold is one for both.
    base={1:[3],3:[7],5:[31],15:[19,25]}
    checked=0
    for a in range(4):
        for b in range(4):
            N=3**a*5**b
            for _ in range(8):
                exps=rng.sample(range(N),min(N,rng.randrange(1,16)))
                projected=0
                for j,k in product(range(a+1),range(b+1)):
                    d=3**j*5**k
                    d0=gcd(d,15)
                    u=d//d0
                    for h in base[d0]:
                        if divides_grouped(exps,h,u):
                            projected+=u*(h.bit_length()-1)
                assert projected==gcdbin(sum(1<<e for e in exps),(1<<N)|1).bit_length()-1
                checked+=1
    return checked


def generator_tests(rng):
    cases=0
    for N in range(5,70,2):
        for _ in range(8):
            labels=[rng.randrange(1,N) for _ in range(4)]
            T=rng.randrange(1,N//2+1)
            def fits(u):
                return gcd(u,N)==1 and all(min((u*v)%N,(-u*v)%N)<=T for v in labels)
            v=labels[0]
            g=gcd(v,N)
            h=N//g
            candidates=set()
            for signed_multiple in range(1,T//g+1):
                for w in (signed_multiple,-signed_multiple):
                    base=(w*pow(v//g,-1,h))%h
                    candidates.update(base+h*j for j in range(g))
            assert len(candidates)<=2*T
            assert {u for u in candidates if fits(u)}=={u for u in range(N) if fits(u)}
            cases+=1
    return cases


if __name__=='__main__':
    print('Cayley and bipartite nullities, subcubic splits, compiled guard tests',graph_tests())
    print('prism trees, harmonic boundary words',prism_tests())
    print('grouped tower divisions against direct gcd',tower_tests(Random(21211)))
    print('unit generator filters',generator_tests(Random(26111)))
