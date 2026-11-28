"""Exact small calibrations of positive Gaussian wedge scores and private phase readout."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from maximum_fair_gaussian_cut import matching, particle_hole, quadratic_mean, slater


def positive_wick_controls():
    count = 0
    rng = Random(2701)
    initial = slater()
    for flips, kept in [((), (0, 1, 2, 3, 4, 5)), ((0, 4), (0, 1, 2, 3, 4, 5)),
                        ((1, 2), (0, 1, 3, 4, 5)), ((0, 1, 2), (0, 1, 2, 3, 4, 5))]:
        state = particle_hole(initial, flips)
        law = {x: a*a+b*b for x,(a,b) in state.items()}
        norm = sum(law.values())
        n = len(kept)
        pairing, correlations = {}, {}
        for i,j in combinations(range(n), 2):
            u,v = kept[i], kept[j]
            pairing[i,j] = 4*sum(z*z for z in quadratic_mean(state, norm, u, v, False))
            normal = 4*sum(z*z for z in quadratic_mean(state, norm, u, v, True))
            correlations[i,j] = F(sum((-1)**(((x>>u)^(x>>v))&1)*w for x,w in law.items()), norm)
            assert correlations[i,j] == pairing[i,j]-normal
        for size in range(1, n+1, 2):
            for odd in combinations(range(n), size):
                assert sum(pairing[e] for e in combinations(odd, 2)) <= size//2
        for i in range(n):
            assert sum(w for e,w in pairing.items() if i in e) <= 1
        for _ in range(35):
            weights = {e:rng.randrange(8) for e in pairing}
            opt, edges = matching(n, weights)
            assert sum(weights[e]*correlations[e] for e in weights) <= opt
            assert sum(weights[e]*pairing[e] for e in weights) <= opt
            bell = [x for x in range(1<<n) if all(((x>>i)^(x>>j)) & 1 == 0 for i,j in edges)]
            actual = F(sum(w*(-1)**(((x>>i)^(x>>j))&1) for x in bell
                           for (i,j),w in weights.items()), len(bell))
            assert actual == opt
            count += 1
    return count


def edge_components(edges):
    rest = set(range(len(edges)))
    counts = []
    while rest:
        component = {rest.pop()}
        while True:
            sites = {u for i in component for u in edges[i]}
            extra = {i for i in rest if sites.intersection(edges[i])}
            if not extra:
                break
            component.update(extra)
            rest.difference_update(extra)
        counts.append(len(component))
    return counts


def line_graph_controls():
    candidates = list(combinations(range(5), 2))
    for mask in range(1<<len(candidates)):
        edges = [e for i,e in enumerate(candidates) if mask>>i & 1]
        weights = {(i,j):1 for i,j in combinations(range(len(edges)), 2)
                   if set(edges[i]) & set(edges[j])}
        assert matching(len(edges), weights)[0] == sum(k//2 for k in edge_components(edges))
    return 1<<len(candidates)


def triangle_readouts():
    comparisons = stops = 0
    pairs = [(0,1), (0,2), (1,2)]
    for signs in product((-1,1), repeat=3):
        for rounds in (1, 2, 4, 6):
            rows = []
            for i,j in pairs:
                if signs[i] == signs[j]:
                    rows.append([(-rounds*signs[i], 1)])
                else:
                    rows.append([(2*k-rounds, comb(rounds,k)) for k in range(rounds+1)])
            mean = [F() for _ in signs]
            mass = cmp_stopped = 0
            for (a,ca),(b,cb),(c,cc) in product(*rows):
                w = ca*cb*cc
                mass += w
                estimates = [-a-b+c, -a-c+b, -b-c+a]
                for i,e in enumerate(estimates):
                    mean[i] += F(e*w, rounds)
                fired = [k for k,v in enumerate((a,b,c)) if abs(v)<rounds]
                if len(fired) == 2:
                    equal = next(k for k in range(3) if k not in fired)
                    i,j = pairs[equal]
                    value = -((a,b,c)[equal]//rounds)
                    assert signs[i] == signs[j] == value
                    assert signs[3-i-j] == -value
                    cmp_stopped += w
                    stops += 1
                comparisons += 1
            assert [v/mass for v in mean] == list(signs)
            if len(set(signs)) == 2:
                assert F(cmp_stopped,mass) == (1-F(2, 2**rounds))**2
            else:
                assert cmp_stopped == 0
    return comparisons, stops



def marked_leaf_readouts():
    rho = F(-1, 3)
    count = 0
    largest_error = F(0)
    for length in range(5, 11):
        for left, right in product((-1, 1), repeat=2):
            mass = 0
            numerator = 0
            for interior in product((-1, 1), repeat=length - 1):
                spins = (left,) + interior + (right,)
                cuts = sum(a != b for a, b in zip(spins, spins[1:]))
                weight = 2**cuts
                mass += weight
                numerator -= weight * (spins[1] + spins[2])
            predicted = -((rho + rho**2) * left + (rho**(length - 1) + rho**(length - 2)) * right)
            predicted /= 2 * (1 + rho**length * left * right)
            assert F(numerator, 2 * mass) == predicted
            error = abs(predicted - F(left, 9))
            bound = (1 + rho) * abs(rho)**(length - 2) * (1 - rho**3) / (2 * (1 - abs(rho)**length))
            assert error <= bound < F(1, 72)
            largest_error = max(largest_error, error)
            count += 1
    assert largest_error == F(14, 1089)
    return count, str(largest_error)


if __name__ == '__main__':
    print('Weighted fair positive-product optimizations:', positive_wick_controls())
    print('Line-graph matchings on every five-vertex scaffold:', line_graph_controls())
    print('Private leaf tables, unambiguous adaptive stops:', *triangle_readouts())
    print('Fixed-degree marked-leaf endpoint tests, maximum bias error:', *marked_leaf_readouts())
