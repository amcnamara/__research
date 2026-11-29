"""Finite controls for a cold scan coupled at an observed selector configuration."""

from itertools import product
from math import log
from random import Random

from cold_native_port_histories import PrintedCycle
from interior_selector_marginal import private
from transposing_a_strict_selector_majority import selector_word


def refreshed(graph, site, word, mark):
    weights = graph.weights(site, word)
    cumulative = 0
    for value, weight in enumerate(weights):
        cumulative += weight
        if mark * sum(weights) < 2**32 * cumulative:
            return value
    raise AssertionError("mark outside the discrete uniform interval")


def chronological_coupling():
    rng = Random(513943)
    sides = (12, 24)
    steps = differences = spontaneous = 0
    for side in sides:
        n = side**2 // 2
        graph = PrintedCycle(n, 1, 1, 2)
        selector_sites = range(2*n, 4*n)
        ports = graph.port_neighbors
        for transposed in (False, True):
            template = selector_word(side, transposed)
            frozen = [rng.randrange(2 if v < graph.boolean_count else 3)
                      for v in range(graph.site_count)]
            frozen[2*n:4*n] = template
            actual = frozen.copy()
            marked = set(rng.sample(list(selector_sites), 3))
            for v in marked:
                actual[v] ^= 1
            for _ in range(2*graph.site_count):
                site = rng.randrange(graph.site_count)
                mark = rng.getrandbits(32)
                if rng.randrange(4) == 0:
                    mark = 2**31 + rng.randrange(-8192, 8193)
                actual[site] = refreshed(graph, site, actual, mark)
                if site not in selector_sites:
                    frozen[site] = refreshed(graph, site, frozen, mark)
                if site in ports:
                    adjacent = bool(ports[site] & marked)
                    if site not in marked and not adjacent and actual[site] != frozen[site]:
                        assert site in selector_sites
                        assert all(actual[j] == template[j-2*n] for j in ports[site]
                                   if j in selector_sites)
                        spontaneous += 1
                        marked.add(site)
                    if adjacent:
                        marked.add(site)
                    assert actual[site] == frozen[site] or site in marked
                    differences += actual[site] != frozen[site]
                steps += 1
            assert all(actual[j] == frozen[j] or j in marked for j in range(n))
    assert differences and spontaneous
    return steps, differences, spontaneous


def conditional_color_entropy():
    states = list(product(range(2), range(2), *([range(3)]*4)))
    trials = atoms = 0
    # Both Boolean controls, four named colors, two interacting spacers and the true fields.
    for label, shift in product(range(2), range(3)):
        weights = []
        for x, y, u, v, w, z in states:
            left = private(label or not x)[u][v]
            right = private(not y or x)[w][z]
            weights.append(left*right*(341+(v == w))*(341+(z == (u+shift)%3)))
        pi = [m/sum(weights) for m in weights]
        for exponent in (0, 1, 2, 5):
            density = [(1+(i*(i+5)+3) % 43)**exponent for i in range(len(states))]
            normalizer = sum(x*p for x, p in zip(density, pi))
            density = [x/normalizer for x in density]
            mu = [x*p for x, p in zip(density, pi)]
            group_functions = [lambda word: word[:2]]
            group_functions.extend((lambda word, site=i: word[:site]+word[site+1:])
                                   for i in range(2, 6))
            entropies = []
            for key in group_functions:
                masses = {}
                for word, m, p in zip(states, mu, pi):
                    acc = masses.setdefault(key(word), [0, 0])
                    acc[0] += m
                    acc[1] += p
                entropies.append(sum(m*log(r*masses[key(w)][1]/masses[key(w)][0])
                                     for w, m, r in zip(states, mu, density)))
            assert entropies[0] <= 2*sum(entropies[1:]) + 1e-10
            atoms += len(states)
            trials += 1
    return trials, atoms


def rate_separation():
    # Take arbitrarily large fixed time contributions before choosing J.
    from fractions import Fraction as Q

    budget = 0
    for constant in (1, 128, 2**100, 2**800):
        coupling = 2**16*constant
        # Log of 1+(a+1)(1+J)^2, bounded using the bit length and log(2)<1.
        a = 591500001
        burn = 2*(1+(a+1)*(coupling+1)**2).bit_length()
        total = burn+constant
        # (B+2) p_J exp(19B) < gamma/10^5.  log(d)>1/342.
        assert 20*total+32 < Q(13*a*coupling, 100*342)
        budget += 1
    return budget


if __name__ == "__main__":
    print("Honest/clamped site updates, differing ports and spontaneous seeds",
          chronological_coupling(), flush=True)
    print("Conditional color entropy comparisons and physical atoms",
          conditional_color_entropy(), flush=True)
    print("Fixed-strength separation budgets", rate_separation(), flush=True)
