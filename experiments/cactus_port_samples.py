"""Representative spin samples and exact messages on trees of cycles, with exhaustive checks."""

from random import Random
from functools import lru_cache

from bridge_port_summaries import instance, subwords
from quadratic_pair_dichotomy import bits, image, parity, rank
from saturated_port_cuts import affine_fiber, legal


@lru_cache(None)
def modulus(degree):
    def divides(poly, trial):
        while poly.bit_length() >= trial.bit_length():
            poly ^= trial << (poly.bit_length()-trial.bit_length())
        return poly == 0

    for poly in range((1 << degree) + 1, 2 << degree, 2):
        if all(not divides(poly,d) for j in range(1,degree//2+1)
               for d in range((1 << j)+1,2 << j,2)):
            return poly
    raise ValueError('irreducible binary polynomial absent')


def multiply(a, b, degree):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        if a >> degree:
            a ^= modulus(degree)
        b >>= 1
    return out


def sample_columns(d, degree, point):
    # Low coordinate of a*b^j on each basis vector of multiplier a.
    columns = [0]*degree
    power = 1
    for j in range(d):
        for h in range(degree):
            columns[h] |= (multiply(power,1 << h,degree) & 1) << j
        power = multiply(power,point,degree)
    return columns


def sampled_representative(d, forms, source):
    target = sum(parity(f & source) << i for i,f in enumerate(forms))
    independent = rank(forms)
    degree = max(1,((d-1)*((1 << independent)-1)).bit_length())
    for point in range(1 << degree):
        columns = sample_columns(d,degree,point)
        evaluation = [sum(parity(w & f) << i for i,f in enumerate(forms)) for w in columns]
        fiber = affine_fiber(evaluation,target)
        if fiber is not None:
            answer = image(columns,fiber[0])
            assert all(not parity((source^answer) & f) for f in forms)
            return answer, point
    raise AssertionError('codimension hitting bound failed')


def spin_domain(group, tests):
    coordinates = [1 << j for j in bits(group)]
    d = len(coordinates)
    degree = max(1,((d-1)*((1 << min(d,tests))-1)).bit_length())
    if d <= 2*degree:
        return list(subwords(group))
    local = set()
    for point in range(1 << degree):
        columns = sample_columns(d,degree,point)
        local.update(image(columns,a) for a in range(1 << degree))
    return [image(coordinates,x) for x in local]


def merge(a, b):
    return {x^y: v|w for x,v in a.items() for y,w in b.items()}


def solve(rows, groups, labels, pieces):
    """Each piece lists its vertices in cyclic order, or is a single bridge."""
    incidence = [[] for _ in groups]
    for j,p in enumerate(pieces):
        for i in p:
            incidence[i].append(j)
    k = rank(labels)
    domains = [spin_domain(g, 3*k+2) for g in groups]
    field = {x:image(rows,x) for domain in domains for x in domain}
    edge = lambda x,y: parity(x & field[y])

    def vertex(i, previous):
        tables = {x:{image(labels,x):x} for x in domains[i]}
        for p in incidence[i]:
            if p == previous:
                continue
            incoming = piece(p,i)
            tables = {x:merge(tables[x],incoming[x]) for x in domains[i]}
        return tables

    def piece(p, root):
        sites = pieces[p]
        start = sites.index(root)
        tail = sites[start+1:] + sites[:start]
        child = [vertex(i,p) for i in tail]
        answer = {}
        for parent in domains[root]:
            record = {}
            for scalar in range(1 if len(sites)==2 else 2):
                layer = {parent:{0:0}}
                for i, choices in zip(tail,child):
                    new = {}
                    for x in domains[i]:
                        previous = {d:w for u,table in layer.items() if edge(u,x)==scalar
                                    for d,w in table.items()}
                        if previous:
                            new[x] = merge(previous,choices[x])
                    layer = new
                for x,table in layer.items():
                    if len(sites)==2 or edge(x,parent)==scalar:
                        record.update(table)
            answer[parent] = record
        return answer

    return {d:w for table in vertex(0,None).values() for d,w in table.items()}


def main():
    rng = Random(2179402)
    exact = positive = sample_checks = max_point = 0
    for pieces in ([[0,1]], [[0,1,2,3,4]], [[0,1,2],[0,3,4]],
                   [[0,1,2,3],[2,4],[4,5,6]], [[0,1],[0,2],[0,3],[0,4]]):
        size = 1+max(max(p) for p in pieces)
        edges = sorted({tuple(sorted(e)) for p in pieces for e in zip(p,p[1:]+p[:1])})
        for _ in range(11):
            dim = [rng.choice([1,1,2]) for _ in range(size)]
            rows,groups,_ = instance(dim,edges,rng)
            k = rng.randint(1,5)
            labels = [rng.randrange(1 << k) for _ in rows]
            computed = solve(rows,groups,labels,pieces)
            direct = {image(labels,x) for x in range(1 << len(rows)) if legal(rows,groups,x)}
            assert set(computed) == direct
            for d,w in computed.items():
                assert image(labels,w)==d and legal(rows,groups,w)
            exact += 1 << k
            positive += len(computed)
    for d in (12,24,39,55):
        for _ in range(20):
            forms = [rng.getrandbits(d) for _ in range(rng.randint(1,5))]
            # Force at least one zero of the evaluation polynomials.
            forms = [x & ~1 for x in forms]
            source = rng.getrandbits(d)
            _, point = sampled_representative(d, forms, source)
            max_point = max(max_point,point)
            sample_checks += 1
    print(exact,'cactus target decisions,',positive,'returned witnesses;',
          sample_checks,'affine fibers through 55-dimensional spins, latest field point', max_point)


if __name__ == '__main__':
    main()
