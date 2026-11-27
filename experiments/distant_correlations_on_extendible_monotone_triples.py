"""Exact path marginalization and a telescope with perturbed local interactions."""

from fractions import Fraction
from itertools import combinations, product
from math import exp, log
from random import Random


def path_checks():
    cases = 0
    for b in (Fraction(1,5), Fraction(1,2), Fraction(4,5)):
        c = (1+b)/2
        theta = (1-c)/(1+c)
        for length in range(1,8):
            weights = {}
            for first,last in product((-1,1),repeat=2):
                total = 0
                for middle in product((-1,1),repeat=length-1):
                    spins = (first,*middle,last)
                    local = [(1+b if u==v else 2) for u,v in zip(spins,spins[1:])]
                    weight = 1
                    for x in local:
                        weight *= x
                    total += weight
                    # A satisfying positive NAE extension for this entire data assignment.
                    assert all(len({u,v,-u})>1 for u,v in zip(spins,spins[1:]))
                weights[first,last] = total
            assert (weights[1,1]-weights[1,-1])/(weights[1,1]+weights[1,-1]) == (-theta)**length
            cases += 1
    return cases


def effective_triple(signs, a, b, lengths):
    theta = (1-b)/(3+b)
    target = log(a)/4
    terms = []
    for i,j in combinations(range(3),2):
        desired = target*signs[i]*signs[j]
        length = lengths[desired>0]
        r = (-theta)**length
        coupling = log((1+r)/(1-r))/2
        count = round(desired/coupling)
        assert count > 0
        terms.append((i,j,count*coupling))
    return {s:exp(target+sum(c*s[i]*s[j] for i,j,c in terms)) for s in product((-1,1),repeat=3)}


def perturbation_checks():
    rng = Random(123)
    a, b = .5, .3
    words = list(product((-1,1),repeat=6))
    scores = []
    for _ in range(24):
        exact = [1]*len(words)
        approximate = [1]*len(words)
        drop = err = failure_sum = 0
        for sites in rng.sample(list(combinations(range(6),3)),9):
            signs = tuple(rng.choice((-1,1)) for _ in sites)
            table = effective_triple(signs,a,b,(3,2))
            epsilon = max(abs(log(w/(a if len({x*z for x,z in zip(s,signs)})==1 else 1)))
                          for s,w in table.items())
            err += epsilon
            old_z = sum(approximate)
            local = [tuple(w[i] for i in sites) for w in words]
            bad = [len({x*z for x,z in zip(s,signs)})==1 for s in local]
            f = sum(w for w,fail in zip(approximate,bad) if fail)/old_z
            failure_sum += f
            ratio = 1-(1-a)*f
            drop -= log(ratio)
            exact = [w*(a if fail else 1) for w,fail in zip(exact,bad)]
            approximate = [w*table[s] for w,s in zip(approximate,local)]
            assert abs(log(sum(approximate)/old_z/ratio)) <= epsilon+1e-12
        assert abs(drop - log(len(words)/sum(exact))) <= 2*err+1e-12
        assert (1-a)*failure_sum <= drop+1e-12 <= log(1/a)*failure_sum+2e-12
        scores.append(drop)
    return len(scores)


if __name__ == '__main__':
    print(f"{path_checks()} exact positive NAE path kernels and {perturbation_checks()} "
          "perturbed nine-clause telescopes passed.")
