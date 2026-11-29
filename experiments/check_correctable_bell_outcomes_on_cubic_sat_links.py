"""Compare complete Bell circuits, switched witnesses, independent trits, and actual native lifts."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from random import Random

import numpy as np

from check_four_terminals_for_pinned_plane_matchings import CUBIC_NO, exact_solutions, prism_source
from correctable_bell_outcomes_on_cubic_sat_links import (
    CubicBellLinks, diagonal_prism_success, fair_edit_count, optimal_prism_repair, parity)
from four_terminals_for_pinned_plane_matchings import CubicOccurrenceCompletion
from packed_words_on_fixed_half_clique_permissions import packed_native_word
from regular_completions_on_half_clique_permissions import half_set_from_color


def clause_word(labels):
    return sum(1<<(3*j+k) for j,k in enumerate(labels))


def literal_bell_cube():
    source = CubicBellLinks([(0,1,2)]*3)
    width = 9
    words = list(range(8))
    ys = [clause_word(t) for t in product(range(3),repeat=3)]
    circuit = np.zeros(4**width,dtype=np.int64)
    insert = lambda a,b:sum(((2*((a>>j)&1)+((b>>j)&1))<<(2*j)) for j in range(width))
    for x,y in product(words,ys):
        circuit[insert(source.repeated(x),y)] = 1
    bell = np.array([[int((x^y) == s)*(-1)**(z*x) for x,y in product(range(2),repeat=2)]
                     for s,z in product(range(2),repeat=2)])
    circuit = circuit.reshape((4,)*width)
    for axis in range(width):
        circuit = np.moveaxis(np.tensordot(bell,circuit,axes=(1,axis)),0,axis)
    circuit = circuit.ravel()
    spreading = [insert(0,j) for j in range(1<<width)]
    phases = [source.source_phase(z) for z in range(1<<width)]
    counts = Counter()
    phase_mass = aligned = 0
    for s in range(1<<width):
        accepted = [x for x in words if s ^ source.repeated(x) in ys]
        expected = [sum((-1)**parity(t & x) for x in accepted) for t in words]
        histogram = Counter(phases)
        assert set(histogram.values()) == {64}
        total = sum(a*a for a in expected)
        assert total == 8*len(accepted)
        for z,t in enumerate(phases):
            assert circuit[2*spreading[s]+spreading[z]] == expected[t]
        counts["complete Bell amplitudes"] += len(phases)
        if source.unrepeat(s) is not None:
            assert len(accepted) == 3
            phase_mass += total
            aligned += sum(a*a for a in expected if abs(a) == 3)
            for x in accepted:
                assert source.decode(s,x).bit_count() == 1
                counts["verified tagged pairs"] += 1
        for x in accepted:
            relative = source.phase_spectrum(s,x)
            for t,a in enumerate(expected):
                coord = sum(parity(t & b)<<i for i,b in enumerate(source.basis))
                assert relative[coord]*(-1)**parity(x & t) == a
                counts["signed reduced transforms"] += 1
    assert Fraction(aligned,phase_mass) == Fraction(3,4)
    assert Fraction(counts["verified tagged pairs"],8*27) == Fraction(1,9)
    assert source.singleton(137) and source.decode(137,0) is None
    assert np.dot(circuit,circuit) == (1<<width)*8*27
    return dict(counts)


def phase_sampling():
    result = Counter()
    rng = Random(333844)
    for rows in (prism_source(4),prism_source(6),CUBIC_NO,prism_source(12),prism_source(60),prism_source(600)):
        source = CubicBellLinks(rows)
        if len(rows)%6 == 0 and rows != CUBIC_NO:
            assert len(source.basis) == 2
        for b in source.basis:
            assert all(sum((b>>v)&1 for v in row)%2 == 0 for row in rows)
        for _ in range(40):
            s,z,x = source.uniform_sample(rng)
            t = source.source_phase(z)
            label = sum(parity(t & b)<<i for i,b in enumerate(source.basis))
            co = source.phase_spectrum(s,x)
            expected = sum((-1)**parity(t & d) for d in source.differences()
                           if source.singleton(source.repeated(x^d) ^ s))
            assert co[label] == expected and expected
            if len(rows) <= 12:
                slow = sum((-1)**parity(t & u) for u in range(1<<len(rows))
                           if source.singleton(source.repeated(u) ^ s))
                assert slow == expected*(-1)**parity(t & x)
                result["independent variable assignments"] += 1<<len(rows)
            if rows == CUBIC_NO:
                assert source.decode(s,x) is None
            result["complete coherent samples"] += 1
    return dict(result)


def diagonal_trials():
    source = CubicBellLinks([(0,1,2)]*3)
    rng = Random(3517)
    result = Counter()
    for alpha in (1,3,256):
        for run in range(5):
            scale = [[Fraction(rng.randrange(1,7),rng.randrange(1,7)) for _ in row] for row in source.rows]
            odds = [alpha**2*prod(scale[j][v]**2 for j in range(3)) for v in range(3)]
            trits = [[(1/r**2)/sum(1/x**2 for x in rs) for r in rs] for rs in scale]
            expected = sum(prod(q[i] for q in trits) for i in range(3))
            seen = Fraction()
            for x,labels in product(range(8),product(range(3),repeat=3)):
                y = clause_word(labels)
                s = source.repeated(x)^y
                p = prod((o if x>>v & 1 else 1)/(1+o) for v,o in enumerate(odds))
                q = prod(trits[j][i] for j,i in enumerate(labels))
                selected = source.decode(s,x)
                if selected is not None:
                    assert selected == 1<<labels[0]
                    seen += p*q
                result["weighted occurrence draws"] += 1
            assert seen == expected
    # All independent polygon vertices, grouped only by the number of times each vertex appeared.
    patterns = [u for size in (1,2) for u in combinations(range(3),size)]
    for m,k in product((6,12),(Fraction(1),Fraction(3,2),Fraction(2))):
        U,V = (k**4).as_integer_ratio()
        best = diagonal_prism_success(m,k)
        attained = False
        for cuts in combinations(range(m+5),5):
            bounds = (-1,*cuts,m+5)
            counts = [b-a-1 for a,b in zip(bounds,bounds[1:])]
            active = [sum(c for pat,c in zip(patterns,counts) if i in pat) for i in range(3)]
            num = sum(U**n * V**(m-n) for n in active)
            den = prod((len(pat)*U+(3-len(pat))*V)**c for pat,c in zip(patterns,counts))
            assert num*best.denominator <= den*best.numerator
            attained |= num*best.denominator == den*best.numerator
            result["independent gauge occupancy vectors"] += 1
        assert attained
    return dict(result)


def prism_edits():
    result = Counter()
    rng = Random(784)
    rows = prism_source(6)
    b = CubicBellLinks(rows)
    sols = [sum(1<<v for v in s) for s in exact_solutions(rows,3)]
    phases = [[next(i for i,v in enumerate(row) if w>>v & 1) for w in sols] for row in rows]
    hist = Counter()
    for labels in product(range(3),repeat=6):
        y = clause_word(phases[j][a] for j,a in enumerate(labels))
        x = rng.getrandbits(6)
        syndrome = b.repeated(x)^y
        word,edits,diff = optimal_prism_repair(b,sols,syndrome,x)
        assert len(edits) == 6-max(labels.count(a) for a in range(3)) and diff.bit_count() == 2*len(edits)
        assert b.decode(syndrome^diff,x) == word
        hist[len(edits)] += 1
        result["repaired clause strings"] += 1
    for h in range(7):
        assert fair_edit_count(6,h) == sum(n for k,n in hist.items() if k <= h)
    for m in (6,12,24,48,96):
        for h in range(m+1):
            accepted = fair_edit_count(m,h)
            if 2*h < m:
                assert accepted == 3*sum(comb(m,j)*2**j for j in range(h+1))
            assert (accepted == 3**m) == (h >= 2*m//3)
            per_class = sum(comb(m,j)*2**j for j in range(h+1))
            assert per_class <= accepted <= 3*per_class
            result["exact edit budgets"] += 1
    return dict(result)


def native_witnesses():
    rng = Random(117)
    rows = prism_source(6)
    b = CubicBellLinks(rows)
    g = CubicOccurrenceCompletion(rows)
    solutions = [sum(1<<v for v in s) for s in exact_solutions(rows,3)]
    result = Counter()
    for k in (1,6):
        target = solutions[-1]
        for attempt in range(10000):
            if k == 1:
                s,z,tag = b.uniform_sample(rng)
            else:
                # Equal diagonal ratios on marked incidences attain the maximal clause concentration.
                tag = 0
                for v in range(6):
                    den = 1+k**6
                    if rng.randrange(den) < (1 if target>>v & 1 else k**6):
                        tag |= 1<<v
                choices = []
                for row in rows:
                    preferred = next(i for i,v in enumerate(row) if target>>v & 1)
                    weights = [k**4 if i==preferred else 1 for i in range(3)]
                    draw = rng.randrange(sum(weights))
                    choices.append(next(i for i in range(3) if draw < sum(weights[:i+1])))
                s = b.repeated(tag)^clause_word(choices)
            word = b.decode(s,tag)
            if word is not None:
                break
        else:
            raise AssertionError("fixture exhausted its deterministic sampling budget")
        assert word in solutions
        chosen = {v for v in range(6) if word>>v & 1}
        coloring = g.lift(chosen,rng)
        assert g.decode(coloring) == chosen
        factor,half = half_set_from_color(g.graph,coloring)
        assert g.pins <= factor
        native,nrows,loss = packed_native_word(len(g.graph),half,factor)
        assert native.sites > 0 and loss == 0
        result["complete native words"] += 1
        result["perfect numbered rows"] += nrows
        result["attempts including successes"] += attempt+1
    return dict(result)


if __name__ == "__main__":
    for test in (literal_bell_cube,phase_sampling,diagonal_trials,prism_edits,native_witnesses):
        print(test.__name__,test(),flush=True)
