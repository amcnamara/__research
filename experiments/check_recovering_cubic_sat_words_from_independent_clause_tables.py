"""Exact neighborhood masses, read-three exponential moments, deterministic searches and native words."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

import networkx as nx

from check_four_terminals_for_pinned_plane_matchings import CUBIC_NO, prism_source
from four_terminals_for_pinned_plane_matchings import CubicOccurrenceCompletion
from packed_words_on_fixed_half_clique_permissions import packed_native_word
from recovering_cubic_sat_words_from_independent_clause_tables import ClauseProductSearch, floor_log2
from regular_completions_on_half_clique_permissions import half_set_from_color


def normalize(weights):
    return tuple(tuple(Fraction(x,sum(q)) for x in q) for q in weights)


def solution_words(rows):
    scopes = [sum(1<<v for v in row) for row in rows]
    return {w:tuple(sum(((w>>v)&1)<<i for i,v in enumerate(row)) for row in rows)
            for w in range(1<<len(rows)) if all((w & scope).bit_count() == 1 for scope in scopes)}


def local_moments():
    rng = Random(341)
    result = Counter()
    for rows in ([(0,1,2)]*3,prism_source(4),prism_source(6)):
        solutions = solution_words(rows)
        m = len(rows)
        for trial in range(20):
            weights = []
            for j in range(m):
                support = rng.sample(range(8),2+trial%3)
                if trial%4 == 0:
                    support = [1,2,4]
                q = [0]*8
                for symbol in support:
                    q[symbol] = rng.randint(1,5)
                weights.append(q)
            tables = normalize(weights)
            engine = ClauseProductSearch(rows,tables)
            mode = engine.baseline
            supports = [[s for s,n in enumerate(q) if n] for q in weights]
            denominator = prod(map(sum,weights))
            nearest = Counter()
            laplace = Fraction()
            tilt = 0
            for y in product(*supports):
                weight = prod(q[s] for q,s in zip(weights,y,strict=True))
                raw = sum(s<<(3*j) for j,s in enumerate(y))
                defects = sum(raw & star not in (0,star) for star in engine.source.stars)
                diff = sum(a != b for a,b in zip(y,mode))
                laplace += Fraction(weight,1<<defects)
                tilt += weight*(1<<diff)
                if solutions:
                    nearest[min(sum(a != b for a,b in zip(y,w)) for w in solutions.values())] += weight
                result["complete raw product outcomes"] += 1
            laplace /= denominator
            probabilities = [[sum(q[s] for s in range(8) if s>>i&1) for i in range(3)] for q in tables]
            agree = []
            for group in engine.occurrences:
                p = [probabilities[j][i] for j,i in group]
                a = prod(p)+prod(1-x for x in p)
                assert all(a <= max(x,1-x) for x in p)
                agree.append(a)
            assert laplace**3 <= prod((1+7*a)/8 for a in agree)
            assert Fraction(tilt,denominator) == prod(2-q[s] for q,s in zip(tables,mode))
            assert sum(1-q[s] for q,s in zip(tables,mode)) <= 3*sum(1-a for a in agree)
            result["exact read-three moments"] += 1
            for h in range(m+1):
                rho = Fraction(sum(w for d,w in nearest.items() if d <= h),denominator)
                if rho:
                    out,nodes,bound = engine.near(h,rho)
                    assert out in solutions
                    assert min(sum(a != b for a,b in zip(mode,s)) for s in solutions.values()) <= bound
                    assert rho/2**(3*h) <= laplace
                    if h == 0:
                        heavy = max(prod(q[t] for q,t in zip(tables,s)) for s in solutions.values())
                        assert rho**3 <= heavy**2
                        out,nodes,leaves = engine.heavy(rho)
                        assert out in solutions and leaves**2*rho**3 <= 1
                else:
                    out,_,_ = engine.near(h,Fraction(1,2))
                    assert out is None or out in solutions
                result["hard edit budget searches"] += 1
    return dict(result)


def holder_and_guards():
    rng = Random(303377)
    result = Counter()
    for rows in ([(0,1,2)]*3,prism_source(6),prism_source(12),CUBIC_NO):
        solutions = solution_words(rows)
        for _ in range(100):
            roots = [[rng.randint(0,5) for _ in range(8)] for j in rows]
            numerator = sum(prod(row[s] for row,s in zip(roots,y)) for y in solutions.values())
            denominator = prod(sum(a**3 for a in row) for row in roots)
            assert numerator**3 <= denominator
            result["exact cube-root inequalities"] += 1
    fair = [[0,1,1,0,1,0,0,0]]*3
    engine = ClauseProductSearch([(0,1,2)]*3,normalize(fair))
    assert engine.heavy(Fraction(1,9))[0] is not None
    assert engine.heavy(Fraction(1,8))[0] is None
    for j in range(1,48):
        for offset in (-1,0,1):
            x = Fraction((1<<j)+offset,1<<21)
            k = floor_log2(x)
            assert Fraction(2)**k <= x < Fraction(2)**(k+1)
            result["rational log endpoints"] += 1
    # An arbitrary NO table still receives the promised running-time cap.
    none = ClauseProductSearch(CUBIC_NO,normalize([[1]*8 for _ in CUBIC_NO]))
    out,nodes,bound = none.near(0,1)
    assert out is None and nodes == 1 and bound == 0
    return dict(result)


def joined_prisms(count):
    base = prism_source(6)
    left,right,_ = [j for j,row in enumerate(base) if 0 in row]
    rows = [[6*i+v for v in row] for i in range(count) for row in base]
    for i in range(count-1):
        a,b = rows[6*i+right],rows[6*(i+1)+left]
        x,y = a.index(6*i),b.index(6*(i+1))
        a[x],b[y] = b[y],a[x]
    return tuple(map(tuple,rows))


def coherent_menus():
    rng = Random(225)
    rows = [(0,1,2)]*3
    solutions = solution_words(rows)
    points = list(product(range(8),repeat=3))
    distances = [min(sum(a != b for a,b in zip(y,w)) for w in solutions.values()) for y in points]
    result = Counter()
    for _ in range(36):
        terms = []
        for component in range(3):
            tables = []
            for j in range(3):
                weights = [0]*8
                for i in rng.sample(range(8),4):
                    weights[i] = rng.choice((-1,1))
                tables.append(weights)
            terms.append(tables)
        amplitudes = [[prod(row[s] for row,s in zip(tables,y)) for y in points] for tables in terms]
        signs = (1,-1,2)
        coherent = [sum(sign*a for sign,a in zip(signs,entries))**2 for entries in zip(*amplitudes)]
        Z = sum(coherent)
        assert Z
        coeff_norm_sq = Fraction(sum(map(abs,signs))**2*4**3,Z)
        for c,tables in enumerate(terms):
            assert sum(abs(prod(q[s] for q,s in zip(tables,y))) for y in solutions.values()) <= 2**3
            assert sum(a*a for a in amplitudes[c]) == 4**3
        for h in range(4):
            rho = Fraction(sum(n for n,d in zip(coherent,distances) if d<=h),Z)
            p = [Fraction(sum(a*a for a,d in zip(trial,distances) if d<=h),4**3) for trial in amplitudes]
            assert rho <= coeff_norm_sq*max(p)
            if rho:
                best = terms[p.index(max(p))]
                engine = ClauseProductSearch(rows,normalize([[a*a for a in q] for q in best]))
                witness,_,_ = engine.near(h,rho/coeff_norm_sq)
                assert witness in solutions
            result["coherent event and extraction bounds"] += 1
        result["signed product amplitudes"] += 3*len(points)
    return dict(result)


def connected_and_native():
    rng = Random(10092)
    base = solution_words(prism_source(6))
    two = [x for x in base if not x&1]
    single, = [x for x in base if x&1]
    assert len(two) == 2
    result = Counter()
    for count in (1,2,3,8,32):
        rows = joined_prisms(count)
        m = len(rows)
        graph = nx.Graph((v,m+j) for j,row in enumerate(rows) for v in row)
        assert nx.is_connected(graph) and nx.check_planarity(graph)[0]
        assert set(dict(graph.degree).values()) == {3}
        if count <= 3:
            direct = solution_words(rows)
            expected = {sum(w<<(6*i) for i,w in enumerate(keys)) for keys in product(two,repeat=count)}
            expected.add(sum(single<<(6*i) for i in range(count)))
            assert set(direct) == expected and len(direct) == 2**count+1
            result["independent source words checked"] += 1<<m
        hidden = sum(rng.choice(two)<<(6*i) for i in range(count))
        letters = [sum(((hidden>>v)&1)<<i for i,v in enumerate(row)) for row in rows]
        assert all(s in (1,2,4) for s in letters)
        source_bits = ClauseProductSearch(rows,normalize([[1]*8 for _ in rows])).source
        base_word = sum(two[0]<<(6*i) for i in range(count))
        changes = [source_bits.repeated((two[0]^two[1])<<(6*i)) for i in range(count)]
        assert sum(d.bit_count() for d in changes) == (sum(changes)).bit_count() == 12*count
        raw = source_bits.repeated(base_word)
        for i,difference in enumerate(changes):
            if (hidden>>(6*i)) & 63 == two[1]:
                raw ^= difference
        assert raw == source_bits.repeated(hidden)
        result["disjoint coherent output sites"] += sum(d.bit_count() for d in changes)
        h = min(3,count)
        bad = set(rng.sample(range(m),h))
        point = [[int(s == (0 if j in bad else w)) for s in range(8)] for j,w in enumerate(letters)]
        engine = ClauseProductSearch(rows,point)
        assert engine.heavy(Fraction(1,10))[0] is None
        recovered,nodes,bound = engine.near(h,1)
        assert recovered is not None and bound == h
        assert all(sum((recovered>>v)&1 for v in row) == 1 for row in rows)
        result["zero exact mass and certain repaired starts"] += 1
        # High but finite independent noise on every clause gives an explicit heavy verified atom.
        weights = [[m*16 if s == w else 1 for s in range(8)] for w in letters]
        out,_,_ = ClauseProductSearch(rows,normalize(weights)).heavy(Fraction(1,2))
        assert out is not None and all(sum((out>>v)&1 for v in row) == 1 for row in rows)
        result["dense-table extractions"] += 1
        if count <= 2:
            source = CubicOccurrenceCompletion(rows)
            for final in ((out,recovered) if count == 1 else (recovered,)):
                chosen = {v for v in range(m) if final>>v & 1}
                colors = source.lift(chosen,rng)
                assert source.decode(colors) == chosen
                factor,half = half_set_from_color(source.graph,colors)
                native,nrows,loss = packed_native_word(len(source.graph),half,factor)
                assert source.pins <= factor and native.sites > 0 and loss == 0
                result["complete original words"] += 1
                result["perfect native rows"] += nrows
    return dict(result)


if __name__ == "__main__":
    for test in (local_moments,holder_and_guards,coherent_menus,connected_and_native):
        print(test.__name__,test(),flush=True)
