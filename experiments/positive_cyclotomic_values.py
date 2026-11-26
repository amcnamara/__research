"""Check the good-prime support, least residue norm and positive splitting contribution."""
from itertools import product
from math import prod, lcm


def prime(p):
    return p >= 2 and all(p % d for d in range(2, int(p**0.5)+1))


def multiplicative_order(p, d):
    if d == 1:
        return 1
    power = p % d
    f = 1
    while power != 1:
        power = power*p % d
        f += 1
    return f


def checks():
    local = norms = programs = 0
    for pairs in [((3,5),), ((3,5),(7,11)), ((3,5),(7,11),(13,17))]:
        n = len(pairs)
        M = prod(v for pair in pairs for v in pair)
        Q = max(pairs[-1])
        options = list(product(*pairs))
        bound = min(map(prod,options))
        D = lcm(*(v-1 for pair in pairs for v in pair))
        assert pow(2,D,M) == 1
        split = next(p for p in range(M+1,100*M+2,M) if prime(p))
        for opts in options:
            d = prod(opts)
            assert (split-1) % d == 0
            for p in range(2,52):
                if not prime(p):
                    continue
                survived = d//p if d % p == 0 else d
                norm = p**multiplicative_order(p,survived)
                assert Q*(norm-1) >= bound
                norms += 1
                if M % p == 0:
                    continue
                for f in (1,2,3,4):
                    enabled = all(pow(p,f,v) == 1 for v in opts)
                    assert enabled == (pow(p,f,d) == 1)
                    local += 1
        for mask in range(1 << (1 << n)):
            count = sum(prod(q-1 for q in opts) for z,opts in enumerate(options) if mask >> z & 1)
            assert bool(count) == bool(mask)
            programs += 1
    return norms, local, programs


if __name__ == '__main__':
    print('residue norms, local support tests, splitting-point counts', checks())
