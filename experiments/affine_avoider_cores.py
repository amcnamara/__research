"""Advice-free certificates for bounded-degree maps and fixed-rank affine avoidance."""

from itertools import combinations, product
from random import Random
from bounded_degree_restrictions import evaluate
from singer_sat_interfaces import linear


def local_options(anf, indices, domains, target):
    lifted = [1 << j for j in indices]
    values = [evaluate(anf, linear(lifted,x)) ^ target for x in range(1 << len(indices))]
    return [a for a in product(*(domains[j] for j in indices))
            if all(linear(a,x) != f for x,f in enumerate(values))]


def verify(anf, cols, target, degree, h):
    return all(linear(cols,x) != evaluate(anf,x)^target
               for weight in range(min(len(cols),max(1,degree)*h)+1)
               for subset in combinations(range(len(cols)),weight)
               for x in [sum(1 << j for j in subset)])


def avoider(anf, domains, target, degree, h):
    n = len(domains)
    for width in range(n+1):
        tables = []
        for scope in combinations(range(n),width):
            options = local_options(anf,scope,domains,target)
            if not options:
                return None, width
            tables.append((scope,options))
        assignment=[]
        for j, domain in enumerate(domains):
            choice=None
            for y in domain:
                new=assignment+[y]
                if all(any(all(s>j or new[s]==v for s,v in zip(scope,row)) for row in opts)
                       for scope,opts in tables):
                    choice=y
                    break
            if choice is None:
                break
            assignment.append(choice)
        if len(assignment)==n and verify(anf,assignment,target,degree,h):
            return tuple(assignment),width
    raise AssertionError('full scope did not decide its own finite problem')


def main():
    rng=Random(602211)
    count=certificates=0
    largest=0
    fieldlines=[(0,), (0,1),(0,2),(0,3),(0,1,2,3)]
    for n in range(2,7):
        for _ in range(35):
            h=2
            d=rng.randint(1,3)
            anf={sum(1 << i for i in t):rng.randrange(4)
                 for j in range(min(n,d)+1) for t in combinations(range(n),j)}
            domains=[]
            for i in range(n):
                t=rng.randrange(4)
                domains.append(tuple(t^x for x in rng.choice(fieldlines)))
            target=rng.randrange(4)
            sol,width=avoider(anf,domains,target,d,h)
            brute=local_options(anf, list(range(n)),domains,target)
            assert (sol is None and not brute) or (sol is not None and sol in brute)
            count+=1
            certificates+=sol is None
            largest=max(largest,width)
    print(count,'partially constrained searches,',certificates,'finite robust cores, largest tested width',largest)


if __name__=='__main__':
    main()
