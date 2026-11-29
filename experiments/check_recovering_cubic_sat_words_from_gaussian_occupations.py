"""Wick determinants against literal Fock amplitudes and native SAT recovery from one-site data."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_four_terminals_for_pinned_plane_matchings import CUBIC_NO, prism_source
from check_recovering_cubic_sat_words_from_independent_clause_tables import joined_prisms, solution_words
from four_terminals_for_pinned_plane_matchings import CubicOccurrenceCompletion
from occupation_biases_of_gaussian_nae_words import (
    covariance_matrix, dense_gates, gaussian_state, majorana, occupations, phase,
)
from packed_words_on_fixed_half_clique_permissions import packed_native_word
from recovering_cubic_sat_words_from_gaussian_occupations import GaussianOccupationSearch, squared_product_moment
from regular_completions_on_half_clique_permissions import half_set_from_color


def dense_fock_tests():
    rng = Random(303391)
    counts = Counter()
    for n in range(2,8):
        state = gaussian_state(n,dense_gates(n))
        for odd in (False,True):
            if odd:
                transformed = [(0,0)]*len(state)
                for x,amp in enumerate(state):
                    y,power = majorana(x,2*n-1)
                    transformed[y] = phase(amp,power)
                state = transformed
            covariance = covariance_matrix(state,n)
            for k in range(1,n+1):
                sites = rng.sample(range(n),k)
                indices = [2*i+b for i in sites for b in range(2)]
                gamma = [[-covariance[i][j] for j in indices] for i in indices]
                weights = occupations(state,sites)
                total = sum(weights.values())
                marginal = [F(sum(c for x,c in weights.items() if x>>i & 1),total) for i in range(k)]
                assert all(1-2*p == gamma[2*i][2*i+1] for i,p in enumerate(marginal))
                for trial in range(14):
                    factors = [(rng.randint(0,4),rng.randint(0,4)) for _ in sites]
                    if trial < 4:
                        factors = [rng.choice(((0,1),(1,0),(1,1))) for _ in sites]
                    exact = F(sum(c*prod(f[x>>i & 1] for i,f in enumerate(factors))
                                  for x,c in weights.items()),total)
                    upper = prod((1-p)*a*a+p*b*b for p,(a,b) in zip(marginal,factors))
                    assert exact**2 == squared_product_moment(gamma,factors) <= upper
                    counts["dense exact product moments"] += 1
                    counts["marginalized product moments"] += k < n
    # Every equal pair is a real BCS state, including the fair case forcing exponent two.
    for c,s in product((1,2,3),repeat=2):
        state = gaussian_state(2,[(0,2,c,s)])
        assert set(occupations(state,(0,1))) == {0,3}
        p = F(s*s,c*c+s*s)
        gamma = [[-x for x in row] for row in covariance_matrix(state,2)]
        for a,b in product(range(4),repeat=2):
            common = (1-p)*a*a+p*b*b
            assert squared_product_moment(gamma,[(a,b)]*2) == common**2
            counts["saturated paired inequalities"] += 1
    # Four-bit even cat has the same one-site marginals as two independent fair pairs.
    assert F(1,2)**2 > F(1,2)**4
    return counts


def paired_distribution(n,center,groups):
    """Independent BCS pairs in an arbitrary fermionic mode order, with local particle-hole flips.

    A singleton is one half of a BCS pair whose other mode has been traced out.
    The signs from permuting modes and from particle-hole maps disappear from occupation weights.
    """
    assert sorted(i for group,p in groups for i in group) == list(range(n))
    law = {center:F(1)}
    for group,p in groups:
        toggle = sum(1<<i for i in group)
        updated = {}
        for x,w in law.items():
            if p < 1:
                updated[x] = w*(1-p)
            if p > 0:
                updated[x^toggle] = w*p
        law = updated
    return law


def paired_sources():
    rng = Random(303392)
    counts = Counter()
    for rows in ([(0,1,2)]*3,prism_source(4),prism_source(6)):
        m = len(rows)
        solutions = solution_words(rows)
        valid = {x:sum(s<<(3*j) for j,s in enumerate(y)) for x,y in solutions.items()}
        for trial in range(12):
            order = rng.sample(range(3*m),3*m)
            center = rng.choice(tuple(valid.values())) if valid and trial%2 == 0 else rng.getrandbits(3*m)
            groups = []
            while order:
                group = (order.pop(),)
                if order and (len(order)>3 or trial%3):
                    group += (order.pop(),)
                groups.append((group,rng.choice((F(0),F(1,10),F(1,3),F(1,2),F(4,5)))))
            law = paired_distribution(3*m,center,groups)
            assert sum(law.values()) == 1
            p = [sum(w for x,w in law.items() if x>>i & 1) for i in range(3*m)]
            engine = GaussianOccupationSearch(rows,p)
            mode = sum(s<<(3*j) for j,s in enumerate(engine.baseline))
            distances = Counter()
            tilted = laplace = F()
            for x,w in law.items():
                flaws = sum(x&star not in (0,star) for star in engine.local.source.stars)
                laplace += w/F(2)**flaws
                tilted += w*2**((x^mode).bit_count())
                if valid:
                    d = min(sum(bool(((x^y)>>(3*j))&7) for j in range(m)) for y in valid.values())
                    distances[d] += w
                assert w*w <= prod(a if x>>i & 1 else 1-a for i,a in enumerate(p))
                counts["correlated occupation atoms"] += 1
            assert tilted**2 <= prod(1+3*min(a,1-a) for a in p)
            exact_mass = distances[0]
            if exact_mass:
                atom = max(law.get(y,0) for y in valid.values())
                assert atom >= exact_mass**3
                out,_,leaves = engine.heavy(exact_mass)
                assert out in valid and leaves*exact_mass**2 <= 1
                counts["exact source lists"] += 1
            # Perturb some marginals through a tie and charge the actual summed error.
            estimates = [min(1,max(0,a+F(rng.choice((-1,1)),10))) for a in p]
            perturbed = GaussianOccupationSearch(rows,estimates)
            error = sum(abs(a-b) for a,b in zip(p,estimates))
            for h in range(m+1):
                rho = sum(w for d,w in distances.items() if d <= h)
                for algorithm,delta in ((engine,0),(perturbed,error)):
                    out,_,radius = algorithm.near(h,rho or 1,delta)
                    if rho:
                        assert rho/F(2)**(3*h) <= laplace and out in valid
                        assert min(sum(a != b for a,b in zip(algorithm.baseline,y))
                                   for y in solutions.values()) <= radius
                    else:
                        assert out is None or out in valid
                    counts["edit and precision budgets"] += 1
    negative = GaussianOccupationSearch(CUBIC_NO,[F(1,2)]*(3*len(CUBIC_NO)))
    assert negative.near(0,1) == (None,1,0) and negative.heavy(1)[0] is None
    return counts


def native_words():
    rng = Random(303393)
    counts = Counter()
    base = [w for w in solution_words(prism_source(6)) if not w & 1]
    for cells in (1,2,7,24):
        rows = joined_prisms(cells)
        m = len(rows)
        target = sum(rng.choice(base)<<(6*j) for j in range(cells))
        raw = sum(((target>>v)&1)<<(3*j+i) for j,row in enumerate(rows) for i,v in enumerate(row))
        errors = F(1,100*m)
        # Across distant mode pairs a single Bogoliubov rotation flips both bits with this rate.
        # A final unmatched mode, if needed, can use an exterior partner. Here 3m is even.
        assert 3*m%2 == 0 and (1-errors)**(3*m//2) >= F(9,10)
        for edits in (0,1):
            center = raw
            if edits:
                j = rng.randrange(m)
                center ^= center & (7<<(3*j))
            p = [1-errors if center>>i & 1 else errors for i in range(3*m)]
            engine = GaussianOccupationSearch(rows,p)
            out,_,radius = engine.near(edits,F(9,10))
            assert radius == edits and out is not None
            if edits == 0:
                assert engine.heavy(F(9,10))[0] == out
            assert all(sum((out>>v)&1 for v in row)==1 for row in rows)
            counts["joined correlated repairs"] += 1
            if cells == 1 or (cells == 2 and edits == 1):
                source = CubicOccurrenceCompletion(rows)
                chosen = {v for v in range(m) if out>>v & 1}
                colors = source.lift(chosen,rng)
                assert source.decode(colors) == chosen
                factor,half = half_set_from_color(source.graph,colors)
                native,nrows,loss = packed_native_word(len(source.graph),half,factor)
                assert source.pins <= factor and native.sites > 0 and loss == 0
                counts["complete native words"] += 1
                counts["perfect numbered rows"] += nrows
    return counts


if __name__ == "__main__":
    for test in (dense_fock_tests,paired_sources,native_words):
        print(test.__name__,dict(test()),flush=True)
