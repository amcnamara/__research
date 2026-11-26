"""Finite checks for the planar exact-one lift of graphical correlations."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random


def hexagons(vertices, edges):
    clauses, groups = [], {}
    for e, (i, j) in enumerate(edges):
        l, r, z, q = range(vertices+4*e, vertices+4*e+4)
        clauses.extend([(i,l,z), (j,r,z), (l,r,q)])
        groups[(i,j)] = (l,r,z,q)
    return clauses, groups


def recognize(clauses):
    neighbors = defaultdict(set)
    weights = Counter()
    stars = Counter()
    for clause in clauses:
        stars.update(clause)
        for a,b in combinations(clause,2):
            neighbors[a].add(b)
            neighbors[b].add(a)
            weights[tuple(sorted((a,b)))] += 1
    recovered, all_private = {}, set()
    regenerated = []
    for q in [v for v in neighbors if len(neighbors[v]) == 2]:
        l,r = sorted(neighbors[q])
        only = neighbors[l] & neighbors[r] - {q}
        assert len(only) == 1
        z = next(iter(only))
        v, = neighbors[l] - {q,r,z}
        w, = neighbors[r] - {q,l,z}
        assert v != w and not ({q,l,r,z} & all_private)
        all_private.update((q,l,r,z))
        recovered[tuple(sorted((v,w)))] = z
        regenerated.extend([(v,l,z), (w,r,z), (l,r,q)])
    restored_stars = Counter(v for c in regenerated for v in c)
    restored_edges = Counter(tuple(sorted(pair)) for c in regenerated for pair in combinations(c,2))
    assert restored_stars == stars and restored_edges == weights
    return recovered


def test_lift(vertices, edges):
    clauses, groups = hexagons(vertices, edges)
    recognized = recognize(clauses)
    assert recognized == {tuple(sorted(edge)): g[2] for edge,g in groups.items()}
    rng = Random(vertices)
    apex_cost = [rng.randrange(-4,5) for _ in range(vertices + 4*len(edges))]
    pair_cost = {tuple(sorted(pair)): rng.randrange(-4,5)
                 for clause in clauses for pair in combinations(clause,2)}
    deductions = 0
    for x in product((0,1), repeat=vertices):
        p = [1-b for b in x] + [0]*(4*len(edges))
        for (i,j), (l,r,z,q) in groups.items():
            zz = x[i]*x[j]
            p[l],p[r],p[z],p[q] = x[i]-zz,x[j]-zz,zz,1-x[i]-x[j]+2*zz
        assert all(sum(p[v] for v in c)==1 for c in clauses)
        assert all(1-p[i] == b for i,b in enumerate(x))
        assert all(p[g[2]] == x[i]*x[j] for (i,j),g in groups.items())
        for c in clauses:
            cut = sum(1-p[v] for v in c) + sum(p[a]^p[b] for a,b in combinations(c,2))
            assert cut == 4
        direct = sum(w*(1-b) for w,b in zip(apex_cost,p))
        direct += sum(w*(p[a]^p[b]) for (a,b),w in pair_cost.items())
        linear = [-w for w in apex_cost]
        const = sum(apex_cost)
        for (a,b),w in pair_cost.items():
            linear[a] += w
            linear[b] += w
        h = [-linear[i] for i in range(vertices)]
        const += sum(linear[:vertices])
        interactions = {}
        for (i,j),(l,r,z,q) in groups.items():
            const += linear[q]
            h[i] += linear[l]-linear[q]
            h[j] += linear[r]-linear[q]
            interactions[(i,j)] = -linear[l]-linear[r]+linear[z]+2*linear[q]
        assert direct == const + sum(h[i]*b for i,b in enumerate(x)) + sum(
            w*x[i]*x[j] for (i,j),w in interactions.items())
        assert 2*direct == 2*const + sum(2*h[i]*b for i,b in enumerate(x)) + sum(
            w*(x[i]+x[j]-(x[i]^x[j])) for (i,j),w in interactions.items())
        deductions += 1
    return deductions


def local_tests():
    for a,b in product((0,1),repeat=2):
        valid = [bits for bits in product((0,1),repeat=4)
                 if 1-a+bits[0]+bits[2]==1 and 1-b+bits[1]+bits[2]==1
                 and bits[0]+bits[1]+bits[3]==1]
        assert valid == [(a-a*b,b-a*b,a*b,1-a-b+2*a*b)]
    # Published verifier in Moore--Robson Figure 16.
    for a,b,c in product((0,1),repeat=3):
        choices = []
        for d,e,f,g,h in product((0,1),repeat=5):
            clauses = [(a,d,e),(b,e,g),(c,g,h),(d,e,f),(f,g,h),(d,f,h)]
            if all(sum(t)==1 for t in clauses):
                choices.append((d,e,f,g,h))
        assert len(choices) == (2 if a==b==c==0 else int(a==b==c==1))
    paths = 0
    for t in (3,6,9):
        for bits in product((0,1),repeat=t):
            if sum(bits)%3:
                continue
            state = list(bits)
            for phase in range(t):
                for i in range(phase%2,t-1,2):
                    if state[i] > state[i+1]:
                        state[i],state[i+1] = state[i+1],state[i]
            assert all(state[i] == state[i+1] == state[i+2] for i in range(0,t,3))
            paths += 1
    return paths


def secondary_tests():
    rng = Random(234)
    cases = 0
    for n in range(3,8):
        triples = list(combinations(range(n),3))
        for _ in range(16):
            source = [t for t in triples if rng.randrange(3)==0]
            demand = Counter(v for clause in source for v in clause)
            K = max(demand.values(), default=0)+1
            H = set(pair for clause in source for pair in combinations(clause,2))
            for x in product((0,1),repeat=n):
                J = len(source)-sum(d*x[v] for v,d in demand.items())+K*sum(x[i]*x[j] for i,j in H)
                assert J>=0
                assert (J == 0) == all(sum(x[v] for v in clause)==1 for clause in source)
                cases += 1
    return cases


if __name__ == '__main__':
    print('sorted residue-zero face-port words', local_tests())
    count = 0
    for n in range(3,8):
        count += test_lift(n, [(i,(i+1)%n) for i in range(n)])
    for w,h in ((2,3),(3,3)):
        edges = [(a*w+x, a*w+x+1) for a in range(h) for x in range(w-1)]
        edges += [(a*w+x, (a+1)*w+x) for a in range(h-1) for x in range(w)]
        count += test_lift(w*h,edges)
    print('full lifts, recognized interactions and objective pullbacks', count)
    print('secondary nonnegative readouts', secondary_tests())
