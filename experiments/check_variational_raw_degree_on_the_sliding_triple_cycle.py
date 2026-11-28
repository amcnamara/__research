"""Rational ground certificates, open seams and full cyclic projected-Markov words."""

from fractions import Fraction as F
from itertools import product
from math import lcm, prod
from random import Random

import numpy as np

from check_parity_scores_at_five_row_junctions import realize_source_word
from projected_markov_words_on_the_sliding_cycle import ProjectedMarkovCycle
from raw_bit_degree_for_independent_or_clauses import walsh_transform
from source_ground_certificates import is_psd
from variational_raw_degree_on_the_sliding_triple_cycle import (
    GAMMA, OpenHamiltonian, block_rates, markov_amplitudes, markov_expectations,
    sample_block_cycle, tapered_block, thermodynamic_interval,
)


def integer_ground_candidate(model, normalization):
    """Propose a positive vector numerically. The integer ratio check certifies the result."""
    ids = np.arange(len(model.diagonal))
    neighbors = [ids ^ (1 << j) for j in range(model.width)]
    scale = model.scale*normalization
    diagonal = np.array(model.diagonal,dtype=float)/scale
    flips = np.array(model.flips,dtype=float)/scale
    vector = np.ones(len(ids))/np.sqrt(len(ids))
    previous = np.zeros(len(ids))
    basis,diag,off = [],[],[]
    beta = 0
    for _ in range(80):
        residual = diagonal*vector-beta*previous
        for flip,idx in zip(flips,neighbors):
            residual -= flip*vector[idx]
        alpha = float(vector @ residual)
        residual -= alpha*vector
        for old in basis:
            residual -= (old @ residual)*old
        basis.append(vector)
        diag.append(alpha)
        beta = np.linalg.norm(residual)
        if beta < 1e-13:
            break
        off.append(beta)
        previous,vector = vector,residual/beta
    tri = np.diag(diag)+np.diag(off[:len(diag)-1],1)+np.diag(off[:len(diag)-1],-1)
    _,vectors = np.linalg.eigh(tri)
    trial = np.stack(basis).T @ vectors[:,0]
    trial /= trial.max() if trial[0] > 0 else trial.min()
    return [round(float(v)*10**11) for v in trial]


def lower_certificates():
    # The two consecutive local K+uF inequalities share their two middle bits.
    u = F(1,4)
    local = OpenHamiltonian([1,2,2,1],[1,1],u)
    threshold = 2*u*GAMMA+6*F(67,50000)
    dense = [[F(local.diagonal[x],local.scale)-threshold if x == y
              else -F(local.flips[(x ^ y).bit_length()-1],local.scale)
              if (x ^ y).bit_count() == 1 else 0 for x in range(16)] for y in range(16)]
    assert is_psd(dense)
    coupling = F(21,200)
    model,total = tapered_block(16,coupling)
    vector = integer_ground_candidate(model,total)
    lo,hi = model.enclose(vector)
    lower = lo/total-coupling*GAMMA
    assert lower > F(152043,100000000) and hi-lo < F(total,10000000)
    return len(vector),float(lower),float((hi-lo)/total)


def markov_rates():
    amplitudes = markov_amplitudes()
    q,cost,pairs = markov_expectations(amplitudes)
    assert sum(pairs) == 1 and q < GAMMA
    for b,c in product(range(2),repeat=2):
        assert pairs[2*b+c] == sum(pairs[2*a+b]*amplitudes[2*a+b][c]**2 for a in range(2))
    assert F(15253,10**7) < cost < F(152536,10**8)
    return float(q),float(cost)


def cycle_scopes(n):
    return [tuple(1+(i+j)%n for j in range(3)) for i in range(n)]


def cycle_loss(word,n):
    return sum(all(not ((word >> ((i+j)%n)) & 1) for j in range(3)) for i in range(n))


def projected_markov():
    transition = markov_amplitudes()
    scale = lcm(*(a.denominator for row in transition for a in row))
    transition = [[int(a*scale) for a in row] for row in transition]
    rng = Random(19461)
    atoms = prefixes = rows = 0
    report = []
    for n,d in ((4,0),(5,1),(6,2),(7,7),(11,2)):
        raw = []
        for word in range(1 << n):
            bits = [(word >> i) & 1 for i in range(n)]
            raw.append(prod(transition[2*bits[i-2]+bits[i-1]][bits[i]] for i in range(n)))
        spectrum = walsh_transform(raw)
        truncated = [a if s.bit_count() <= d else 0 for s,a in enumerate(spectrum)]
        scores = walsh_transform(truncated)
        weights = [a*a for a in scores]
        model = ProjectedMarkovCycle(n,d,transition)
        assert model.norm == sum(weights)
        choices = range(1 << n) if n <= 7 else rng.sample(range(1 << n),32)
        for x in choices:
            assert model.amplitude(x) == scores[x]
            atoms += 1
        for l in sorted(set([1,n//2,n])):
            x = rng.randrange(1 << l)
            direct = sum(weights[x::1 << l])
            assert model.prefix_mass(x,l) == direct
            prefixes += 1
        good = sum(w for x,w in enumerate(weights) if 32*cycle_loss(x,n) < 3*n)
        report.append((n,d,float(F(good,sum(weights)))))
        if n <= 6:
            for decorated in (False,True):
                word = model.draw(rng)
                assert model.atom(word) == F(weights[word],sum(weights)) > 0
                rows += realize_source_word(cycle_scopes(n),word,decorated)
    return atoms,prefixes,rows,report


def blocks_and_seams():
    checked = 0
    for n,width in ((6,3),(8,3),(10,4),(13,4),(15,5)):
        count,remaining = divmod(n,width)
        for word in range(1 << n):
            internal = sum(not word & (7 << (j*width+i))
                           for j in range(count) for i in range(width-2))
            assert 0 <= cycle_loss(word,n)-internal <= 2*count+remaining
            checked += 1
    rng = Random(1172)
    for n in (6,7,8,11):
        v = [rng.randrange(1,8) for _ in range(8)]
        k,bound = block_rates(v)
        assert 0 <= k <= 1 and bound >= F(2,3)
        word,p = sample_block_cycle(n,2,v,rng)
        blocks,tail = divmod(n,3)
        amplitudes = [prod(v[(x >> (3*j)) & 7] for j in range(blocks)) for x in range(1 << n)]
        coeffs = walsh_transform(amplitudes)
        table = walsh_transform([a if s.bit_count() <= 2 else 0 for s,a in enumerate(coeffs)])
        assert p == F(table[word]**2,sum(y*y for y in table))
    for width,u in ((3,F(1,5)),(4,F(1,2)),(5,F(1,10))):
        h = OpenHamiltonian([1]*width,[1]*(width-2),u)
        lo,hi = h.ground_interval(F(1,500))
        assert hi-lo <= F(1,500) and 0 <= lo <= hi
    lo,hi = thermodynamic_interval(4,4,F(1,100))
    assert lo <= F(152536,10**8) and hi >= F(152,100000)
    return checked


if __name__ == "__main__":
    print("Tapered block coordinates, certified degree lower and ground bracket width", lower_certificates())
    print("Exact order-two loss and degree rates", markov_rates())
    print("Projected atoms, prefix sums, printed rows and exact finite pass controls", projected_markov())
    print("Literal cyclic words and seam bounds", blocks_and_seams())
