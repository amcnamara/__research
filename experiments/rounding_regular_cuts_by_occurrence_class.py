"""Exact controls for optimizing and rounding occurrence-class cut laws."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random


def histogram(edges, labels):
    counts = Counter(tuple(sorted((labels[a], labels[b]))) for a,b in edges)
    return {key:F(value, len(edges)) for key,value in counts.items()}


def prediction(hist, z):
    return sum(w*(1-z[a]*z[b])/2 for (a,b),w in hist.items())


def chain_opt(hist, n, grid):
    table = {x:hist.get((0,0),0)*(1-x*x)/2 for x in grid}
    for i in range(1,n):
        table = {y:hist.get((i,i),0)*(1-y*y)/2 + max(
            score + hist.get((i-1,i),0)*(1-x*y)/2 for x,score in table.items())
                 for y in grid}
    return max(table.values())


def run():
    random = Random(2800)
    grid = [F(i,2) for i in range(-2,3)]
    n = 4
    labels = [i for i in range(n) for _ in range(2)]
    all_edges = [(a,b) for a in range(len(labels)) for b in range(a)
                 if abs(labels[a]-labels[b])<=1]
    rounded = comparisons = 0
    for _ in range(12):
        edges = random.sample(all_edges, random.randrange(5, len(all_edges)+1))
        hist = histogram(edges,labels)
        perturbed = histogram(random.sample(all_edges, len(edges)),labels)
        tv = sum(abs(hist.get(k,0)-perturbed.get(k,0)) for k in hist.keys()|perturbed.keys())/2
        optimum = max(prediction(hist,z) for z in product(grid,repeat=n))
        assert chain_opt(hist,n,grid) == optimum
        for z in product(grid,repeat=n):
            expected = prediction(hist,z)
            assert abs(expected-prediction(perturbed,z)) <= tv
            comparisons += 1
            if random.randrange(17):
                continue
            vertex = [z[i] for i in labels]
            def value():
                return sum((1-vertex[a]*vertex[b])/2 for a,b in edges)/len(edges)
            assert value() == expected
            for i in range(len(vertex)):
                vertex[i] = F(-1)
                left = value()
                vertex[i] = F(1)
                if value() < left:
                    vertex[i] = F(-1)
            assert value() >= expected
            rounded += 1
    assert max(prediction({(0,0):F(1)},[z]) for z in grid) == F(1,2)
    return comparisons, rounded


if __name__ == '__main__':
    print('Histogram variation bounds and deterministic cut roundings:', *run())
