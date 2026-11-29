"""Compare projected weighted matching graphs, affine spaces and the original signed SAT words."""

from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations, product
from operator import xor
from random import Random

import networkx as nx
import z3

from binary_matching_signatures_of_cubic_sat_witnesses import (
    MatchingChart, affine_pair_generated, first_mismatch, four_extensions, pfaffian, signed_two_word_prism,
)
from check_matched_ring_probes_for_planar_sat_witnesses import native_words
from check_parsimonious_tubes_for_planar_cubic_sat import assertions, graph_of, sources
from parsimonious_tubes_for_planar_cubic_sat import ClauseTubes, force_zero_fixture, loss
from witness_probe_isolation import BinaryField


def matrix_for_matching(rng,field,n):
    matrix = [[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        matrix[i][j] = matrix[j][i] = rng.randrange(field.size)
    return matrix


def matching_sum(field,matrix):
    @lru_cache(None)
    def visit(mask):
        if not mask:
            return 1
        first = mask & -mask
        i = first.bit_length()-1
        other = mask ^ first
        return reduce(xor,(field.multiply(matrix[i][j],visit(other ^ (1 << j)))
                           for j in range(i+1,len(matrix)) if other & (1 << j)),0)
    return visit


def change_port(field,table,site,op):
    bit = 1 << site
    result = [0]*len(table)
    for a in range(len(table)):
        b = (a >> site) & 1
        result[a] = field.multiply(op[b][0],table[a & ~bit]) ^ field.multiply(op[b][1],table[a | bit])
    return result


def check_graphs():
    cnt = Counter()
    rng = Random(2654)
    for bits in (1,2,3):
        f = BinaryField(bits)
        for m,k,g in product(range(3,7),range(1,4),range(4)):
            size = m+k+g
            graph = matrix_for_matching(rng,f,size)
            direct = matching_sum(f,graph)
            hidden = ((1 << g)-1) << (m+k)
            proj = tuple((rng.randrange(f.size),rng.randrange(f.size)) for _ in range(k))
            weights = []
            for b in range(1 << k):
                val = 1
                for i,pair in enumerate(proj):
                    val = f.multiply(val,pair[(b >> i) & 1])
                weights.append(val)
            table = []
            for w in range(1 << m):
                result = 0
                for b,coeff in enumerate(weights):
                    mask = hidden | (b << m) | w
                    sites = [i for i in range(size) if (mask >> i) & 1]
                    value = direct(mask)
                    assert value == pfaffian(f,graph,sites)
                    result ^= f.multiply(coeff,value)
                    cnt["independent matching minors"] += 1
                table.append(result)
            for i in range(m):
                op = tuple((rng.randrange(f.size),rng.randrange(f.size)) for _ in range(2))
                table = change_port(f,table,i,op)
            assert first_mismatch(f,table) is None
            for w,value in enumerate(table):
                if value:
                    chart = MatchingChart(f,m,w,table.__getitem__)
                    assert all(chart.amplitude(x) == s for x,s in enumerate(table))
                    cnt["all-anchor reconstructed entries"] += len(table)
            cnt["globally projected matching graphs"] += 1
    return cnt


def span(basis):
    subspace = {0}
    for v in basis:
        subspace.update(x ^ v for x in tuple(subspace))
    return frozenset(subspace)


def subspaces(n):
    # Extend the previous coordinate hyperplane and retain one representative per coset.
    spaces = {frozenset([0])}
    for i in range(n):
        lifted = set(spaces)
        for space in spaces:
            remaining = set(range(1 << i))
            while remaining:
                x = min(remaining)
                coset = {v ^ x for v in space}
                remaining.difference_update(coset)
                lifted.add(space | frozenset(y | (1 << i) for y in coset))
        spaces = lifted
    return spaces


def affine_controls():
    cnt = Counter()
    f = BinaryField(2)
    rng = Random(117)
    for m in range(1,6):
        for space in subspaces(m):
            generated = affine_pair_generated(m,space)
            minimal = [w for w in space if w and not any(v not in (0,w) and v & w == v for v in space)]
            assert generated == all(v.bit_count() <= 2 for v in minimal)
            for shift in {0,rng.randrange(1 << m)}:
                weights = [(rng.randrange(1,4),rng.randrange(1,4)) for _ in range(m)]
                table = []
                for w in range(1 << m):
                    value = int(w ^ shift in space)
                    for i,pair in enumerate(weights):
                        value = f.multiply(value,pair[(w >> i) & 1])
                    table.append(value)
                assert (first_mismatch(f,table) is None) == generated
                cnt["affine weighted coset entries"] += len(table)
            cnt["complete affine direction spaces"] += 1
    for m in range(3,9):
        support = (1 << m)-1
        table = [int(x in (0,support)) for x in range(1 << m)]
        for _ in range(25):
            change = table
            for v in range(m):
                while True:
                    op = tuple((rng.randrange(4),rng.randrange(4)) for _ in range(2))
                    if f.multiply(op[0][0],op[1][1]) ^ f.multiply(op[1][0],op[0][1]):
                        break
                change = change_port(f,change,v,op)
            assert first_mismatch(f,change) is not None
            cnt["invertible transformed GHZ entries"] += len(table)
    return cnt


def binary_catalogue():
    f = BinaryField(1)
    cnt = Counter()
    m = 4
    charts = {0}
    neighbors = [w for w in range(1,1 << m) if w.bit_count() <= 2]
    for values in range(1 << len(neighbors)):
        local = {w:(values >> i) & 1 for i,w in enumerate(neighbors)}
        local[0] = 1
        chart = MatchingChart(f,m,0,local.__getitem__)
        elements = [x for x in range(1 << m) if chart.amplitude(x)]
        for anchor in range(1 << m):
            charts.add(sum(1 << (x ^ anchor) for x in elements))
    for bits in range(1 << (1 << m)):
        table = tuple((bits >> j) & 1 for j in range(1 << m))
        # Compare with every complementary-pair quadratic on every face of size >= 3.
        faces = []
        for mask in range(1 << m):
            if mask.bit_count() < 3:
                continue
            for outside in range(1 << m):
                if outside & mask:
                    continue
                q = reduce(xor,(table[x]*table[x ^ mask] for x in range(1 << m)
                                if x & ~mask == outside and x < (x ^ mask)),0)
                faces.append(q)
        assert (not any(faces)) == (bits in charts) == (first_mismatch(f,table) is None)
        cnt["all four-terminal Boolean arrays"] += 1
    cnt["representable arrays including zero"] = len(charts)
    assert len(charts) == 2296
    return cnt


def source_controls():
    cnt = Counter()
    f = BinaryField(1)
    rng = Random(7359)
    unique,_ = force_zero_fixture()
    for rows in (*sources()[:3],unique,signed_two_word_prism()):
        m = len(rows)
        graph = graph_of(rows)
        assert nx.is_connected(graph) and nx.check_planarity(graph)[0]
        assert len({frozenset(graph[v]) for v in range(1,m+1)}) == m
        for trial in range(16 if m <= 6 else 2):
            signed = rows if not trial else tuple(tuple(v*rng.choice((-1,1)) for v in row) for row in rows)
            words = [tuple((w >> i) & 1 for i in range(m)) for w in range(1 << m)]
            table = [int(not loss(signed,w)) for w in words]
            support = [w for w,v in enumerate(table) if v]
            assert all((a ^ b).bit_count() >= 4 for a,b in combinations(support,2))
            assert (first_mismatch(f,table) is None) == (len(support) <= 1)
            cnt["signed original truth assignments"] += len(words)
        if all(v > 0 for row in rows for v in row):
            expected = {i:4 for i,bits in enumerate(words) if not loss(rows,bits)}
            amplified = four_extensions(rows)
            fine_graph = graph_of(amplified)
            assert nx.is_connected(fine_graph) and nx.check_planarity(fine_graph)[0]
            assert all(deg == 3 for _,deg in fine_graph.degree())
            xs = [z3.Bool(f'x{i}') for i in range(len(amplified))]
            solver = z3.Solver()
            solver.add(*assertions(amplified,xs))
            found = Counter()
            while solver.check() == z3.sat:
                model = solver.model()
                assignment = tuple(int(z3.is_true(model.eval(x,model_completion=True))) for x in xs)
                assert not loss(amplified,assignment)
                found[sum(v << j for j,v in enumerate(assignment[:m]))] += 1
                solver.add(z3.Or(*(x != bool(b) for x,b in zip(xs,assignment))))
            assert dict(found) == expected
            cnt["fourfold complete SMT witnesses"] += sum(found.values())
    signed = signed_two_word_prism()
    for length in (0,3,4,11):
        padded = ClauseTubes(signed,length)
        assert nx.node_connectivity(graph_of(padded.rows)) == 3
        witnesses = [padded.extend(tuple((w >> i) & 1 for i in range(6))) for w in (17,34)]
        assert sum(i != j for i,j in zip(*witnesses)) == 4*(1+3*length)
        for w in witnesses:
            assert loss(padded.rows,w) == 0
            cnt["perfect numbered native rows"] += native_words(padded.rows,w)
            cnt["complete native words"] += 4
    return cnt


if __name__ == "__main__":
    for check in (check_graphs,affine_controls,binary_catalogue,source_controls):
        print(check.__name__,dict(check()),flush=True)
