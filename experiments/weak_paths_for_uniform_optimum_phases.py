"""Exact weak-path, marked-leaf and sector-derivative checks on small signed sources."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product


def path_tables():
    checked = 0
    for length in range(2, 9):
        q = F(-1, 3)**length
        for left, right in product((-1, 1), repeat=2):
            counts = [0]*(length-1)
            total = 0
            for inside in product((-1, 1), repeat=length-1):
                data = (left, *inside, right)
                cuts = [a != b for a,b in zip(data, data[1:])]
                ways = 2**sum(cuts)
                total += ways
                for pos in range(length-1):
                    # Sum of the product of both private leaf signs over all allowed
                    # local extensions, retaining the independent unobserved leaves.
                    v = data[pos:pos+3]
                    leaves = [[z for z in (-1,1) if len({a,b,z})>1] for a,b in zip(v,v[1:])]
                    signed = sum(a*b for a,b in product(*leaves))
                    counts[pos] += ways*signed//(len(leaves[0])*len(leaves[1]))
            r = left*right
            assert total == 3**length*(1+q*r)/2
            for observed in counts:
                assert F(observed,total) == F(1,9)*(1+9*q*r)/(1+q*r)
                checked += 1
    return checked


def channels(source, copies):
    links = []
    for row in source:
        for first, second in combinations(row,2):
            i, j = abs(first)-1, abs(second)-1
            alpha = -1 if first*second>0 else F(1,3)
            multiplicity = 1 if alpha<0 else 3
            for a in range(copies):
                links.extend([(i,j,a,alpha)]*multiplicity)
    return links


def evaluate(poly,t):
    value = 0
    for c in reversed(poly):
        value = value*t+c
    return value


CATEGORIES = (-1, 1, F(-1,3), F(1,3))


@cache
def factor_poly(counts):
    poly = [F(1)]
    for x, many in zip(CATEGORIES,counts):
        for _ in range(many):
            poly = [a + x*b for a,b in zip(poly+[0], [0]+poly)]
    return poly


def compare_sectors(source,copies):
    n = max(abs(x) for row in source for x in row)
    links = channels(source,copies)
    phases = list(product((-1, 1), repeat=n))
    # A symmetric ferro triangle at odds 9 per equal pair. Positive-majority
    # probability table is shared by all fibers. One-site fibers are also tested.
    positive = [row for row in product((-1, 1), repeat=copies) if sum(row)>0]
    w = {row:9**sum(a==b for a,b in combinations(row,2)) for row in positive}
    z0 = sum(w.values())**n
    mu2 = sum(F(sum(w[row]*row[a] for row in positive),sum(w.values()))**2
              for a in range(copies))
    cases = 0
    scores = {}
    for s in phases:
        histogram = Counter()
        for rel in product(positive, repeat=n):
            data = [[s[i]*bit for bit in row] for i,row in enumerate(rel)]
            factors = Counter(alpha*data[i][a]*data[j][a] for i,j,a,alpha in links)
            key = tuple(factors[x] for x in CATEGORIES)
            weight = 1
            for row in rel:
                weight *= w[row]
            histogram[key] += weight
        polynomial = [F(0)]*(len(links)+1)
        for key,mass in histogram.items():
            for degree,c in enumerate(factor_poly(key)):
                polynomial[degree] += mass*c
        v = sum(len({s[abs(l)-1]*(1 if l>0 else -1) for l in row}) == 1 for row in source)
        assert polynomial[0] == z0
        assert polynomial[1]/z0 == -mu2*(4*v-len(source))
        for L in (3,5,7):
            t = F(1, 3**L)
            z = evaluate(polynomial, t)
            derivative = evaluate([i*c for i,c in enumerate(polynomial) if i], t)
            numerator = 0
            for counts,mass in histogram.items():
                raw_weight = mass
                record = F(0)
                for x,many in zip(CATEGORIES,counts):
                    raw_weight *= (1+t*x)**many
                    record += many*(1+9*t*x)/(1+t*x)
                numerator += raw_weight*record
            explicit = numerator/(9*z*len(links))
            assert explicit == F(1,9) + 8*t*derivative/(9*z*len(links))
            scores[s,L] = (v,z,explicit)
            cases += 1
    # Reversal is exact in all cases. At every tested strength, both the
    # sector mass and the marked wedge separate the optimum on these fixtures.
    best = min(a for a,_,_ in scores.values())
    for L in (3,5,7):
        assert all(scores[s,L] == scores[tuple(-v for v in s),L] for s in phases)
        good = [scores[s,L] for s in phases if scores[s,L][0] == best]
        bad = [scores[s,L] for s in phases if scores[s,L][0] != best]
        if bad:
            assert min(z for _,z,_ in good) > max(z for _,z,_ in bad)
            assert min(p for _,_,p in good) > max(p for _,_,p in bad)
    return cases, scores


def main():
    comparisons = 0
    for rows,copies in [([(1, 2, 3)],3), ([(1,2,-3),(-1,3,4)],3), ([(1,2,-3)],1)]:
        n, scores = compare_sectors(rows,copies)
        comparisons += n
    # Two passing words have unequal masses at nonzero t. Negative transmission
    # t and three positive transmissions t/3 agree in magnitude to first order.
    ratio = []
    for L in (3,5,7):
        t = F(1,3**L)
        zs = [z for (s,length),(v,z,p) in scores.items() if length == L and not v]
        ratio.append(max(zs)/min(zs))
        assert ratio[-1] == (1+t)/(1-t)*((1-t/3)/(1+t/3))**3
    assert ratio[0] > ratio[1] > ratio[2] > 1
    print('Conditional marked-leaf wedge positions:', path_tables())
    print('Exact sector polynomials at three strengths, including phase derivatives:', comparisons)
    print('Strict optimal-phase mass splits at finite coupling:', len(ratio))


if __name__ == '__main__':
    main()
