"""Check the open configurations, dependence coupling and signed Gram decoder on literal inputs."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, prod, sqrt
from random import Random

from finite_signed_triangle_rounding import ldlt_or_direction
from native_reprint_of_robust_matching_losses import excess, raw_parity_rows
from one_hidden_sign_class_on_simple_ternary_parities import (
    cubic_kernel, distinct_parity_sample, parity_clauses, score,
)
from recovering_noisy_parity_at_every_fixed_critical_density import (
    critical_recovery, feasible_pair_gram, open_patterns, pair_seed, recover_numbered, recovery_order,
    signed_pair_totals,
)
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift
from signed_population_classes_on_robust_row_inputs import loss


def dual_fixture(t, closed):
    if t == 2:
        links = [(0,1)]*3
    else:
        links = [(i,(i+1)%t) for i in range(t)]+[(i,i+t//2) for i in range(t//2)]
    names = [[] for _ in range(t)]
    for j,(a,b) in enumerate(links,1):
        names[a].append(j)
        names[b].append(j if j != 1 or closed else len(links)+1)
    return tuple(tuple(sorted(row)) for row in names)


def overlap_controls():
    cuts = signs = 0
    for t in (2,4,6,8,10):
        rows = dual_fixture(t,False)
        degree = Counter(v for row in rows for v in row)
        ends = sorted(v for v,d in degree.items() if d == 1)
        assert len(ends) == 2 and all(d in (1,2) for d in degree.values())
        for j in range(1,t):
            for sub in combinations(rows,j):
                assert 2*len(set().union(*map(set,sub))) >= 3*j+3
                cuts += 1
        if t >= 4:
            assert cubic_kernel(dual_fixture(t,True)) == ()
            assert list(cubic_kernel(rows,open_ends=True)) == ends
        for bits in product((-1,1), repeat=t):
            eq = dict(zip(rows,bits))
            weights, count = signed_pair_totals(eq,t)
            assert count == 1 and weights[tuple(ends)] == prod(bits)
            signs += 1
    return cuts, signs


def coupling_controls():
    # Independent primitive inclusion flags, dependent product-event indicators.
    tested = prefixes = noise_checks = 0
    fixtures = (
        ((0,1),(1,2),(3,4)),
        ((0,1,2),(0,3,4),(2,4,5),(1,3,6)),
        ((0,1,2,3),(1,2,4,5),(3,4,6,7),(0,5,6,7)),
    )
    for events in fixtures:
        n = max(max(x) for x in events)+1
        for p in (F(1,4),F(1,2),F(2,3)):
            prefix = Counter()
            for raw in product((0,1),repeat=n):
                prob = p**sum(raw)*(1-p)**(n-sum(raw))
                observed = tuple(prod(raw[v] for v in event) for event in events)
                for j in range(len(events)+1):
                    prefix[observed[:j]] += prob
            difference = F(0)
            union = F(0)
            for i,ei in enumerate(events):
                pi = p**len(ei)
                for earlier in product((0,1),repeat=i):
                    difference += abs(prefix[earlier+(1,)]-pi*prefix[earlier])
                    prefixes += 1
                for ej in events[:i]:
                    if set(ei)&set(ej):
                        union += 2*(p**len(set(ei)|set(ej))+pi*p**len(ej))
            assert difference <= union
            tested += 1
        rho = F(3,4)
        for ei,ej in combinations(events,2):
            exact = F(0)
            for raw in product((-1,1),repeat=n):
                w = prod((1+rho*x)/2 for x in raw)
                exact += w*prod(raw[v] for v in (*ei,*ej))
            assert exact == rho**len(set(ei)^set(ej))
            noise_checks += 1
    return tested, prefixes, noise_checks


def gram_controls():
    rng = Random(721)
    norms = real = 0
    for n in range(3,9):
        sites = list(range(n))
        for _ in range(8):
            coef = {(i,j):rng.randint(-5,5) for i,j in combinations(sites,2)}
            vectors = [[rng.randrange(-5,6) for _ in range(4)]+[1] for _ in sites]
            sizes = [sqrt(sum(x*x for x in row)) for row in vectors]
            value = sum(w*sum(a*b for a,b in zip(vectors[i],vectors[j]))/(sizes[i]*sizes[j])
                        for (i,j),w in coef.items())
            cut_norm = max(abs(sum(w*s[i]*s[j] for (i,j),w in coef.items()))
                           for s in product((-1,1),repeat=n))
            assert abs(value) <= 2.31*cut_norm+1e-12
            norms += 1
        hidden = [rng.choice((-1,1)) for _ in sites]
        pairs = {(i,j):hidden[i]*hidden[j] for i,j in combinations(sites,2)}
        K = len(pairs)
        matrix = [[F(0)]*n for _ in sites]
        for (i,j),label in pairs.items():
            matrix[i][j] = matrix[j][i] = F(label,K)
        for signal in (F(1,2),F(3,4)):
            gram = feasible_pair_gram(matrix,signal)
            assert ldlt_or_direction(gram)[0] is not None
            assert sum(matrix[i][j]*gram[i][j] for i,j in pairs) >= F(87,100)*signal
            seed = pair_seed(sites,pairs,K,signal)
            assert abs(sum(seed[v]*hidden[v] for v in sites)) == n
            real += 1
    return norms, real


def density_and_words():
    certified = 0
    for c in (F(1,8),F(1,2),F(1),F(2),F(1000),F(10**6)):
        t = recovery_order(c)
        if t > 2:
            assert (c*F(3,4)**2/3)**t*factorial(t//2)/(4*t) >= 10**9
        else:
            assert c*c*F(3,4)**4/4 >= 10**9
        certified += 1
    rng = Random(310)
    decoded = observed = 0
    for n in (20,26,32):
        truth = {v:rng.randrange(2) for v in range(1,n+1)}
        size = n*(n-1)*(n-2)//8
        eq = distinct_parity_sample(n,size,rng,truth)
        word = critical_recovery(eq,1000,rng,order=2)
        assert word == truth
        assert 32*loss(list(parity_clauses(eq)),word) < 3*4*size
        decoded += n
        observed += size
    for t in (2,4,6):
        rows = dual_fixture(t,False)
        eq = {row:rng.choice((-1,1)) for row in rows}
        assert len(list(open_patterns(eq,t))) == 1
    eq = {e:1 for e in combinations(range(1,5),3)}
    source = tuple(parity_clauses(eq))
    lift = RobustMatchingLift(source,13)
    for seed in range(32):
        word, parsed = recover_numbered(raw_parity_rows(lift), 1000, Random(seed), order=2)
        if word is not None:
            rebuilt = RobustMatchingLift(parsed,13)
            assert excess(lift,rebuilt.encode(word)) == 2*loss(parsed,word) == 0
            break
    else:
        raise AssertionError("no miniature split yielded a complete word")
    return certified, decoded, observed, 4*len(lift.base)


if __name__ == "__main__":
    print("Proper overlap cuts and literal open-check products",overlap_controls())
    print("Dependent families, conditional prefixes and signed noise correlations",coupling_controls())
    print("Cut-to-Gram controls and exact rational feasibility targets",gram_controls())
    print("Certified critical orders, recovered signs, observed triples and physical rows",density_and_words())
