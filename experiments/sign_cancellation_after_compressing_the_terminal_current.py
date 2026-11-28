"""Exact signed-triple partition and trial-state normalization checks."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random


def star(word, positions, coefficients):
    return 1 + sum(q*word[positions[a]]*word[positions[b]]
                   for q, (a,b) in zip(coefficients, combinations(range(3), 2)))


def check_partitions():
    rng = Random(2201)
    tests = 0
    for _ in range(20):
        stars = []
        for j in range(4):
            sites = rng.sample(range(5), 3)
            local = [(0, Q(1))]
            literals = [rng.choice((-1,1)) for i in sites]
            for a,b in combinations(range(3), 2):
                q = rng.choice([Q(3,29), Q(1,7), Q(5,27)])
                local.append(((1<<sites[a])^(1<<sites[b]), -q*literals[a]*literals[b]))
            stars.append(local)
        for k in range(5):
            grouped = {}
            unsigned = 0
            for choices in product(range(4), repeat=4):
                d, amplitude = 0, Q(1)
                for star, choice in zip(stars, choices):
                    bd, value = star[choice]
                    amplitude *= value
                    d ^= bd
                # All groups also sum over the choice of one signed connector.
                if d == (1<<0)^(1<<1):
                    amplitude *= Q(-1,3)
                elif d:
                    continue
                unsigned += abs(amplitude)
                key = choices[k:]
                grouped[key] = grouped.get(key, 0) + amplitude
            assert sum(map(abs,grouped.values())) >= Q(2,7)**k*unsigned/2
            tests += 1
    assert Q(176,203)**20*4*Q(7,2)<1
    return tests


def run():
    rng = Random(1128)
    table_count = comparisons = splits = 0
    for _ in range(64):
        n = rng.randrange(3, 7)
        clauses = []
        for k in range(rng.randrange(2, 7)):
            positions = rng.sample(range(n), 3)
            qs = [rng.choice([Q(3, 29), Q(1, 7), Q(5, 27)]) for i in positions]
            bits = [rng.choice([-1, 1]) for i in positions]
            signed = [-q*bits[a]*bits[b] for q,(a,b) in zip(qs, combinations(range(3), 2))]
            clauses.append((positions, qs, signed))
            for word in product((-1, 1), repeat=3):
                x = star(word, list(range(3)), signed)
                assert 0 < x <= Q(176,203)*(1+sum(qs))
                table_count += 1
        attachments = rng.choices(list(combinations(range(n), 2)), k=rng.randrange(4))
        signed0 = unsigned0 = signedD = unsignedD = 0
        for word in product((-1, 1), repeat=n):
            a = prod(star(word, sites, signed) for sites, qs, signed in clauses)
            b = prod(star(word, sites, qs) for sites, qs, signed in clauses)
            for i,j in attachments:
                a *= 1-Q(1,3)*word[i]*word[j]
                b *= 1+Q(1,3)*word[i]*word[j]
            signed0 += a
            unsigned0 += b
            signedD += a*word[0]*word[1]
            unsignedD += b*word[0]*word[1]
        assert abs(signedD) <= signed0
        assert 0 <= unsignedD <= unsigned0
        assert signed0/unsigned0 <= 2**(n+len(attachments))*Q(176,203)**len(clauses)
        comparisons += 1
        # Real trial amplitudes with a prescribed per-current product.
        cs = [rng.choice((-1,1))*Q(rng.randrange(1,8),rng.randrange(2,9)) for i in range(12)]
        weights = [Q(rng.randrange(1,8),rng.randrange(2,9)) for c in cs]
        total_abs = sum(map(abs,cs))
        assert sum(w*w for w in weights)*sum((c/w)**2 for c,w in zip(cs,weights)) >= total_abs**2
        probabilities = [w/sum(weights) for w in weights]
        assert sum(c*c/p for c,p in zip(cs, probabilities)) >= total_abs**2
        optimum = [abs(c)/total_abs for c in cs]
        assert sum(c*c/p for c,p in zip(cs,optimum)) == total_abs**2
        splits += 3
    # Two actual unperturbed NAE clause choices repeated on three common sites;
    # finite formula checks at growing density hit the exponential regime.
    for shifts in ((1,1,-1),(-1,1,1)):
        for t in (8,32,64,256):
            s = sum(star(w,(0,1,2),[Q(q,7) for q in shifts])**t for w in product((-1,1),repeat=3))
            u = sum(star(w,(0,1,2),[Q(1,7)]*3)**t for w in product((-1,1),repeat=3))
            assert s/u <= 8*Q(4,5)**t
            comparisons += 1
    print("Pointwise signed-star controls:", table_count)
    print("Signed and unsigned partition tests:", comparisons)
    print("Trial overlap and importance identities:", splits)
    print("Local packet variation bounds:", check_partitions())


if __name__ == "__main__":
    run()
