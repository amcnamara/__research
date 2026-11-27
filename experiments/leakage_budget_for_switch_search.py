"""Check word-block compression and probability transfer during a physical pulse."""

from itertools import product
from math import cos, exp, pi, sin, sqrt
from random import Random


def multiply(a, b):
    return [[sum(x*y for x,y in zip(row,column)) for column in zip(*b)] for row in a]


def frame(n, t):
    words = [(1,) + rest for rest in product((1,-1), repeat=n-1)]
    size = len(words)
    characters = [[(-1)**((p & j).bit_count()) for j in range(size)] for p in range(size)]
    origin_row = [(sum(w)/n)**t for w in words]
    eig = [sum(x*y for x,y in zip(chi,origin_row)) for chi in characters]
    assert min(eig) > 0
    invroot = [[sum(characters[p][a^b]/sqrt(eig[p]) for p in range(size))/size
                for b in range(size)] for a in range(size)]
    return words, invroot


def compression_tests():
    rng = Random(144008)
    tested = 0
    for n,t in ((3,16),(4,30),(5,37)):
        words, invroot = frame(n,t)
        eta = (1+exp(-2*t/n))**n - 1
        for k in (1,2,3):
            support = list(product(range(n),repeat=k))
            vectors = [[prod_sign(w,entry)/n**(k/2) for entry in support] for w in words]
            xi = ((1+exp(-2*(t-k)/n))**n-1+eta)/(1-eta)
            for _ in range(4):
                # A symmetric signed permutation is a Hermitian norm-one local term.
                order = list(range(len(support)))
                rng.shuffle(order)
                perm = list(range(len(support)))
                sign = [1]*len(support)
                for a,b in zip(order[::2],order[1::2]):
                    perm[a],perm[b] = b,a
                    sign[a] = sign[b] = rng.choice((-1,1))
                raw = [[(sum(x*y for x,y in zip(z,w))/n)**(t-k)
                        *sum(vz[h]*sign[h]*vw[perm[h]] for h in range(len(support)))
                        for w,vw in zip(words,vectors)] for z,vz in zip(words,vectors)]
                compressed = multiply(multiply(invroot,raw),invroot)
                for _ in range(12):
                    v = [rng.choice((-1,1))/sqrt(len(words)) for w in words]
                    action = [sum(x*y for x,y in zip(row,v))-raw[i][i]*v[i]
                              for i,row in enumerate(compressed)]
                    assert sqrt(sum(x*x for x in action)) <= xi + 1e-12
                    tested += 1
    return tested


def prod_sign(word, indices):
    s = 1
    for i in indices:
        s *= word[i]
    return s


def pulse_tests():
    tested = 0
    for n,t in ((3,16),(4,30),(5,37)):
        words, invroot = frame(n,t)
        j = n-1
        desired = next(i for i,w in enumerate(words) if w[j] == -1 and sum(w) == n-2)
        def good_amplitude(angle):
            q = complex(cos(angle),sin(angle))
            inner = [((sum(w)+(q-1)*w[j])/n)**t for w in words]
            return abs(sum(a*b for a,b in zip(invroot[desired],inner)))
        initial = good_amplitude(0)
        eta = (1+exp(-2*t/n))**n - 1
        xi = ((1+exp(-2*(t-1)/n))**n-1+eta)/(1-eta)
        # The complete site walk has gap one, including its hold loops.
        delta = 1/(n*t*(t-1))
        for z in range(1,101):
            angle = z*pi/100
            excursion = t*sqrt(2*(1-1/n)/n**3/delta)*(1-cos(angle))
            assert good_amplitude(angle)-initial <= xi*t*angle + excursion + 1e-12
            tested += 1
        assert good_amplitude(pi)-initial > 0.99
        assert xi*t*pi < 0.2
    return tested


if __name__ == "__main__":
    print(f"{compression_tests()} signed local compression tests, "
          f"{pulse_tests()} probability-transfer bounds on complete site walks")
