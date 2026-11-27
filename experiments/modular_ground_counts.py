"""Exact local modular gadgets, graph-cut Gauss sums, and physical minimum multiplicities."""

from collections import Counter
from itertools import combinations, product
from math import isqrt, prod

from uniform_star_square_noise import Braid


def gauss_mod_five(edges, pins, n):
    free = [i for i in range(n) if i not in pins]
    fixed = sum(value << i for i, value in pins.items())

    def cut(word):
        return sum(((word >> u) ^ (word >> v)) & 1 for u, v in edges) % 4

    origin = cut(fixed)

    def q(a):
        return (cut(a ^ fixed) - origin) % 4

    return fourth_root_sum([1 << i for i in free], q, 5, 2, origin)


def fourth_root_sum(basis, q, modulus, unit, origin):
    def polar(a, b):
        return ((q(a ^ b) - q(a) - q(b)) % 4) // 2

    basis = list(basis)
    value = pow(unit, origin, modulus)
    while basis:
        v = next((v for v in basis if q(v) % 2), None)
        if v is not None:
            basis.remove(v)
            value *= 1 + pow(unit, q(v), modulus)
            basis = [w ^ (v if polar(v,w) else 0) for w in basis]
        else:
            v = basis.pop()
            w = next((a for a in basis if polar(a,v)), None)
            if w is None:
                value *= 1 + pow(unit, q(v), modulus)
            else:
                basis.remove(w)
                value *= sum(pow(unit, q(b), modulus) for b in [0,v,w,v^w])
                basis = [a ^ (v if polar(a,w) else 0) ^ (w if polar(a,v) else 0) for a in basis]
        value %= modulus
    return value


def easy_prime_checks():
    pairs = list(combinations(range(4), 2))
    cases = 0
    for mask in range(1 << len(pairs)):
        edges = [e for i,e in enumerate(pairs) if mask >> i & 1]
        for states in product((-1,0,1), repeat=4):
            pins = {i:x for i,x in enumerate(states) if x != -1}
            answers = [z for z in product(range(2), repeat=4) if all(z[i] == x for i,x in pins.items())]
            count = sum(2**sum(z[i]!=z[j] for i,j in edges) for z in answers)
            degrees = [sum(i in edge for edge in edges) for i in range(4)]
            sign = prod((-1)**(x*degrees[i]) for i,x in pins.items())
            mod_three = sign*prod(1+(-1)**degrees[i] for i in range(4) if i not in pins)
            assert count % 3 == mod_three % 3 and count % 5 == gauss_mod_five(edges,pins,4)
            assert count % 2 == sum(all(z[i] == z[j] for i,j in edges) for z in answers) % 2
            cases += 1
    return cases


def obtain_negative(p):
    ratios = {1,2}
    while p-1 not in ratios:
        new = {a*b % p for a in ratios for b in ratios}
        new.update((2+a)*pow(1+2*a,-1,p) % p for a in ratios if (1+2*a)%p and (2+a)%p)
        assert new - ratios
        ratios |= new
    return p-1


def clause(row, pair_unary, center_unary):
    def star(bits, weights):
        k = sum(bits)
        return weights[0]*2**k + weights[1]*2**(len(bits)-k)
    return star(row,center_unary)*prod(star(pair,pair_unary) for pair in combinations(row,2))


def prime_checks():
    checked = []
    for p in range(7, 200):
        if any(p%d==0 for d in range(2, isqrt(p)+1)):
            continue
        minus = obtain_negative(p)
        pair = (1,minus*4 % p)
        center = (1,minus*pow(8,-1,p)%p)
        signature = [clause([1]*k+[0]*(3-k),pair,center) % p for k in range(4)]
        assert signature[1] and signature[::2] == [0,0] and signature[3] == 0
        checked.append(p)
    # Each pair below is the actual integer unary count before reducing the full clause.
    for p, pair, center in [(7,(5,64),(5,16)),(11,(1,128),(1,4))]:
        rows = [clause([1]*k+[0]*(3-k),pair,center) for k in range(4)]
        assert min(rows)>0 and [k for k,r in enumerate(rows) if r % p] == [1]
        formula = [(0,1,2),(0,3,4),(1,3,5)]
        zsum, sat = 0, 0
        for z in product(range(2), repeat=6):
            occupancies = [sum(z[i] for i in row) for row in formula]
            zsum += prod(rows[k] for k in occupancies)
            sat += all(k==1 for k in occupancies)
        assert zsum % p == sat * pow(rows[1],len(formula),p) % p
    return checked


def physical_control():
    # A single routed cell on two data strands and its center, using one of them as reference.
    braid = Braid(6)
    for a,b,t in [(0,1,0),(1,2,0),(0,2,1)]:
        braid.interaction(a,b,t,3+a)
    local = {}
    for h,a,b in product(range(2), repeat=3):
        ports = [a,b,a^h,b^h]
        rim_weights = [sum(r) for r in product(range(2), repeat=4)
                       if sum(r)%2 == h and all(ports[j]^r[j]^r[j-1] for j in range(4))]
        local[h,a,b] = (a+b+min(rim_weights),rim_weights.count(min(rim_weights)))
    strata = Counter()
    minima = {}
    for word in product(range(2),repeat=6):
        phase = list(word)
        weight, count = 0, 1
        for a,b,h in braid.events:
            cost,choices = local[h,phase[a],phase[b]]
            weight += cost
            count *= choices
            phase[a] ^= h
            phase[b] ^= h
        assert phase == list(word)
        data = (word[0]^word[2],word[1]^word[2])
        strata[weight,data] += count
        minima[data] = min(weight,minima.get(data,weight))
    lowest = min(minima.values())
    # Endpoints (x,0) and center c have three zero-energy words (x,c) in relative coordinates.
    allowed = {(0,0),(1,0),(1,1)}
    assert {d for d,w in minima.items() if w==lowest} == allowed
    multiplicities = {strata[lowest,data] for data in allowed}
    assert len(multiplicities) == 1
    multiplier = min(multiplicities)
    assert multiplier & (multiplier-1) == 0
    assert sum(v for (w,_),v in strata.items() if w==lowest) == 3*multiplier
    return len(braid.events), lowest, multiplier


if __name__ == '__main__':
    print("easy-prime pinned graph controls",easy_prime_checks())
    primes = prime_checks()
    print("hard-prime signatures",len(primes),primes[0],primes[-1])
    print("physical squares, minimum weight, and gauge/rim multiplier",physical_control())
