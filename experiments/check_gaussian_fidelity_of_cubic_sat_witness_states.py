"""Exact entropy, Gaussian overlap and heralded-law controls on the original occurrence code."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from sympy import integer_nthroot

from check_four_terminals_for_pinned_plane_matchings import prism_source
from check_recovering_cubic_sat_words_from_independent_clause_tables import joined_prisms, solution_words
from four_terminals_for_pinned_plane_matchings import CubicOccurrenceCompletion
from occupation_biases_of_gaussian_nae_words import dense_gates, gaussian_state, majorana, pair_action, phase
from packed_words_on_fixed_half_clique_permissions import packed_native_word
from recovering_cubic_sat_words_from_gaussian_occupations import GaussianOccupationSearch
from regular_completions_on_half_clique_permissions import half_set_from_color


def upper_root(value,k):
    """Upward-rounded rational kth root with absolute error at most 2^(-80)."""
    value = F(value)
    numerator = value.numerator << (80*k)
    root,_ = integer_nthroot(numerator//value.denominator,k)
    if root**k*value.denominator < numerator:
        root += 1
    return F(root,1<<80)


def entropy_controls():
    rng = Random(303394)
    counts = Counter()
    for n in range(1,51):
        for a in range(n+1):
            for b in range(n-a+1):
                # Integer form of 15 sum h(q_i) >= 26 H(q), including degenerate distributions.
                sides = (a,b,n-a-b)
                assert n**(19*n)*prod(x**(11*x) for x in sides) >= prod((n-x)**(15*(n-x)) for x in sides)
                counts["integer one-hot entropy tests"] += 1
    assert 2**30 < 3**19
    uniform_w = F(1,3)**3 * F(2,3)**6
    assert 3**26 * uniform_w**5 < 1 < 3**21 * uniform_w**4
    for rows in ([(0,1,2)]*3,joined_prisms(1),joined_prisms(2)):
        solutions = solution_words(rows)
        m = len(rows)
        for i in range(36):
            weight = {x:rng.randint(0,6) for x in solutions}
            if sum(weight.values()) == 0:
                weight[next(iter(weight))] = 1
            n = sum(weight.values())
            success = [sum(c for x,c in weight.items() if x>>v & 1) for row in rows for v in row]
            lhs = n**((15*m-26)*n) * prod(c**(26*c) for c in weight.values())
            rhs = prod((b**b*(n-b)**(n-b))**5 for b in success)
            assert lhs >= rhs
            counts["global entropy comparisons"] += 1
            if i%3:
                p = [F(rng.randrange(14),13) for _ in range(3*m)]
            else:
                p = [F(b,n) for b in success]
            terms = [prod(p[3*j+k] if s>>k & 1 else 1-p[3*j+k]
                          for j,s in enumerate(letters) for k in range(3)) for letters in solutions.values()]
            assert sum(upper_root(w**5,26) for w in terms) <= 1
            counts["rational marginal power sums"] += 1
    return counts


def shift_fock(state,mask):
    for i in range(mask.bit_length()):
        if mask>>i & 1:
            shifted = [(0,0)]*len(state)
            for x,amp in enumerate(state):
                y,power = majorana(x,2*i)
                shifted[y] = phase(amp,power)
            state = shifted
    return state


def inner_sq(coefficients,amps):
    # Unnormalized magnitude squared, with exact Gaussian-integer coefficients and Fock amplitudes.
    re = sum(a*c+b*d for (a,b),(c,d) in zip(coefficients,amps))
    im = sum(a*d-b*c for (a,b),(c,d) in zip(coefficients,amps))
    return re*re+im*im


def fock_fidelity():
    rng = Random(303395)
    rows = [(0,1,2)]*3
    solutions = solution_words(rows)
    raw = [sum(s<<(3*j) for j,s in enumerate(letters)) for letters in solutions.values()]
    counts = Counter()
    for extra in (0,1,2):
        n = 9+extra
        for setup in range(5):
            if setup == 0:
                gates = []
            elif setup == 1:
                gates = [(0,4,4,1),(6,12,3,1)]
            else:
                gates = dense_gates(n)[setup-2::3]
            state = shift_fock(gaussian_state(n,gates),raw[setup%3])
            norm = sum(a*a+b*b for a,b in state)
            columns = [[state[x|(anc<<9)] for x in raw] for anc in range(1<<extra)]
            for postselect in (False,True):
                retained = columns
                denom = norm
                if postselect:
                    # Project auxiliaries onto a coherent Fourier character, retaining its actual probability.
                    signs = [(-1)**((i & (setup+1)).bit_count()) for i in range(1<<extra)]
                    retained = [[tuple(sum(s*amp[j] for s,amp in zip(signs,col)) for j in range(2))
                                 for col in zip(*columns)]]
                    denom *= 1<<extra
                masses = [F(sum(a*a+b*b for a,b in col),denom) for col in zip(*retained)]
                total = sum(masses)
                assert sum(upper_root(p**5,13) for p in masses) <= 1
                unnormalized_affinity = sum(upper_root(p,2) for p in masses)
                assert unnormalized_affinity**16 <= total**3
                counts["heralded power and affinity bounds"] += 1
                for i in range(20):
                    coeffs = [phase((rng.randint(1,5),0),rng.randrange(4)) for _ in raw]
                    if i < 4:
                        coeffs = [phase((1,0),i*j) for j in range(len(raw))]
                    overlap = F(sum(inner_sq(coeffs,amps) for amps in retained),denom)
                    largest = max(a*a+b*b for a,b in coeffs)
                    assert overlap <= largest
                    if i < 4:
                        assert overlap**8 <= total**3
                        assert overlap**13 <= max(masses)**3
                    if setup == 0 and not postselect:
                        assert overlap == sum(k*k for k in coeffs[0])
                    counts["coherent complex fidelity tests"] += 1
            if not extra:
                p = [F(sum(a*a+b*b for x,(a,b) in enumerate(state) if x>>i & 1),norm)
                     for i in range(9)]
                rho = F(sum(sum(k*k for k in state[x]) for x in raw),norm)
                if rho:
                    out,_,leaves = GaussianOccupationSearch(rows,p).heavy(rho)
                    assert out in solutions and leaves**12 * rho**13 <= 1
                    counts["strengthened literal listings"] += 1
    return counts


def fair_pair_circuit(raw0,masks):
    """Keep the signed Fock expansion of six disjoint fair Majorana rotations per changed cell."""
    state = {raw0:1}
    for mask in masks:
        sites = [i for i in range(mask.bit_length()) if mask>>i & 1]
        pairs = list(zip(sites[::2],sites[1::2]))
        word = raw0
        total_phase = 0
        for i,j in pairs:
            word,power = pair_action(word,2*i,2*j)
            total_phase += power
        assert word == raw0^mask and total_phase%2 == 0
        for k,(i,j) in enumerate(pairs):
            rotation = -1 if k == len(pairs)-1 and total_phase%4 == 2 else 1
            toggled = {}
            for x,amp in state.items():
                y,power = pair_action(x,2*i,2*j)
                assert y not in state and power%2 == 0
                toggled[y] = amp*rotation*(1 if power%4 == 0 else -1)
            state.update(toggled)
    return state


def connected_fidelity_and_native():
    rng = Random(303396)
    base = [w for w in solution_words(prism_source(6)) if not w&1]
    counts = Counter()
    for cells in (1,2,3,12,50):
        rows = joined_prisms(cells)
        # Interface-zero words allow one independent coherent Hadamard bit per cell.
        first = sum(base[0]<<(6*j) for j in range(cells))
        engine = GaussianOccupationSearch(rows,[0]*(3*len(rows)))
        compiled = engine.local.source
        raw0 = compiled.repeated(first)
        masks = [compiled.repeated((base[1]^base[0])<<(6*j)) for j in range(cells)]
        assert all(s.bit_count()==12 for s in masks)
        assert sum(masks).bit_count() == 12*cells
        inputs = range(1<<cells) if cells <= 3 else (rng.getrandbits(cells) for _ in range(32))
        one = None
        for control in inputs:
            y = raw0
            for i,mask in enumerate(masks):
                if control>>i & 1:
                    y ^= mask
            one = compiled.unrepeat(y)
            assert one is not None and compiled.singleton(y)
            counts["connected Clifford output words"] += 1
        size = 1<<cells
        for active in range(min(cells,2)+1):
            # Include nonadjacent active cells, with their actual raw site indices.
            selected = rng.sample(masks,active)
            amplitudes = fair_pair_circuit(raw0,selected)
            kept = {y:a for y,a in amplitudes.items()
                    if compiled.singleton(y) and compiled.unrepeat(y) is not None}
            assert len(amplitudes) == 1<<(6*active) and len(kept) == 1<<active
            assert set(kept.values()) == {1}
            acceptance = F(len(kept),sum(a*a for a in amplitudes.values()))
            fidelity = F(sum(kept.values())**2,size*len(kept))
            assert acceptance == F(1,2**(5*active))
            assert acceptance*(size*fidelity)**5 == 1
            counts["signed paired Fock outputs"] += len(amplitudes)
            counts["exact heralded endpoints"] += 1
        if cells <= 3:
            assert len(solution_words(rows)) == size+1
            counts["independent connected source assignments"] += 1<<len(rows)
        if cells <= 2:
            source = CubicOccurrenceCompletion(rows)
            chosen = {i for i in range(len(rows)) if one>>i & 1}
            colors = source.lift(chosen,rng)
            assert source.decode(colors) == chosen
            factor,half = half_set_from_color(source.graph,colors)
            native,clauses,loss = packed_native_word(len(source.graph),half,factor)
            assert source.pins <= factor and native.sites > 0 and loss == 0
            counts["complete native words"] += 1
            counts["perfect numbered rows"] += clauses
    return counts


if __name__ == "__main__":
    for test in (entropy_controls,fock_fidelity,connected_fidelity_and_native):
        print(test.__name__,dict(test()),flush=True)
