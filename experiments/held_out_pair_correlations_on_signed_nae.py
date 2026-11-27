"""Exact prefix partition ratios, pair observables, and distances."""

from collections import deque
from fractions import Fraction
from itertools import combinations, product
from math import log
from random import Random


def control(n, triples, a):
    words = tuple(product((-1,1),repeat=n))
    weights = [Fraction(1)] * len(words)
    pairs = tuple(combinations(range(3), 2))
    total_failure = total_pair = 0
    graph = [set() for _ in range(n)]
    min_cycle = None
    loss = [0] * len(words)
    for sites, signs in triples:
        z = sum(weights)
        f = pair = 0
        for index,word in enumerate(words):
            literals = [s*word[i] for s,i in zip(signs,sites)]
            fail = int(len(set(literals)) == 1)
            f += weights[index]*fail
            pair += weights[index]*sum(literals[i]*literals[j] for i,j in pairs)
            loss[index] += fail
        f, pair = f/z, pair/(3*z)
        assert pair == (4*f-1)/3
        total_failure += f
        total_pair += pair
        weights = [a**v for v in loss]
        assert sum(weights)/z == 1-(1-a)*f
        for i,j in combinations(sites,2):
            distance = {i:0}
            queue = deque([i])
            while queue:
                v = queue.popleft()
                for w in graph[v] - distance.keys():
                    distance[w] = distance[v]+1
                    queue.append(w)
            if j in distance:
                candidate = 2*(distance[j]+1)
                min_cycle = candidate if min_cycle is None else min(candidate,min_cycle)
        for i,j in combinations(sites,2):
            graph[i].add(j)
            graph[j].add(i)
    drop = n*log(2)-log(sum(weights))
    assert (1-a)*total_failure <= drop+1e-10
    assert drop <= log(1/a)*total_failure+1e-10
    assert total_failure >= min(loss) and total_pair == (4*total_failure-len(triples))/3
    return min_cycle, total_failure


def main():
    rng = Random(297)
    scopes = list(combinations(range(6),3))
    checks = 0
    for a in (Fraction(1,2), Fraction(1,7), Fraction(6,7)):
        for planted in (False,True):
            for _ in range(8):
                triples = []
                for sites in rng.sample(scopes, 11):
                    signs = rng.choice(list(product((-1,1),repeat=3)))
                    if planted and len(set(signs))==1:
                        signs = (-signs[0],*signs[1:])
                    triples.append((sites,signs))
                control(6,triples,a)
                checks += 11
    chain = [((i,(i+1)%5,5+i),(1,-1,1)) for i in range(5)]
    length, _ = control(10,chain,Fraction(1,2))
    assert length==10
    print(f"{checks} exact prefix ratios and signed pair means; "
          "a five-triangle cycle closed at pair distance four.")


if __name__ == '__main__':
    main()
