"""Exact connected cumulants, a fourth-moment separation, and a high-degree gap certificate."""

from collections import Counter
from fractions import Fraction as F
from random import Random

import networkx as nx

from affine_residuals_at_five_row_junctions import AffineResidual
from parity_scores_at_five_row_junctions import SourcePackets
from three_loss_moments_on_affine_covers import lifted_rows, progression_scopes
from tilted_moments_on_affine_source_fibers import tilt_matrix, walsh_moments


def fourth(table):
    square = Counter()
    for x,a in table.items():
        for y,b in table.items():
            square[x^y] += a*b
    return sum(v*v for v in square.values())


def cumulants(table):
    _, a,b,c = walsh_moments(table)
    return a,b-a*a,c-3*a*b+2*a**3


def incidence(rows):
    g = nx.Graph()
    for j,row in enumerate(rows):
        g.add_edges_from((("clause",j),("site",abs(v))) for v in row)
    return g


def covers():
    counts = mismatches = first_fourth = 0
    for digits in (1,2):
        side, scopes = progression_scopes(digits)
        for seed in range(8):
            rng = Random(66+seed)
            corners = [rng.randrange(8) for _ in scopes]
            base = [tuple(-v if corner>>j&1 else v for j,v in enumerate(row)) for row,corner in zip(scopes,corners)]
            reference = cumulants(AffineResidual.from_source(SourcePackets.recognize(base)).table)
            for sheets in (2,4):
                tables = []
                for perfect in (False, True):
                    rows = lifted_rows(side,scopes,corners,sheets,perfect=perfect)
                    source = SourcePackets.recognize(rows)
                    model = AffineResidual.from_source(source)
                    assert nx.is_connected(incidence(rows)) and set(model.local_ranks)=={3}
                    assert cumulants(model.table)==tuple(sheets*x for x in reference)
                    if perfect:
                        # Sheet parity on the old names, zero on the first fresh bit and A on its mate.
                        bits = {v: ((v-1)%sheets)&1 for v in range(1,5*side*sheets+1)}
                        for v in range(3*side*sheets+1,4*side*sheets+1):
                            bits[v]=0
                        assert all(any(bits[abs(v)] ^ (v<0) for v in row) for row in rows)
                    tables.append(model.table)
                assert tilt_matrix(tables[0],len(rows))==tilt_matrix(tables[1],len(rows))
                diff = fourth(tables[0])-fourth(tables[1])
                if diff and not mismatches:
                    first_fourth=diff
                mismatches += bool(diff)
                counts += 1
    assert mismatches>0
    return counts,mismatches,first_fourth


def linear_scope_check():
    records = []
    for digits in (1,2,3):
        side, scopes = progression_scopes(digits)
        by_vertex = {}
        for i,scope in enumerate(scopes):
            for v in scope:
                by_vertex.setdefault(v,set()).add(i)
        for i,scope in enumerate(scopes):
            for j,v in enumerate(scope):
                for k in by_vertex[v]-{i}:
                    assert set(scope)&set(scopes[k])=={v}
                    # A third edge between two distinct intersection vertices would make a Berge triangle.
                    for other in scope[:j]+scope[j+1:]:
                        assert not any(by_vertex[other] & by_vertex[u] for u in scopes[k] if u!=v)
        records.append((side,len(scopes)))
    # With D=8192, the union Hoeffding bound is (8/e^4)^side < (1/2)^side.
    degree=2**13
    side=3**13
    ordinary=side*degree
    assert degree==4*2048 and 1+4+4**2//2+F(4**3,6)>16
    assert 7*ordinary//64-1 >= F(3*(ordinary+4*side),32)
    # q=5*side used source names; the common normalization cancels.
    assert 5*side+3*ordinary-F(189*(ordinary+4*side),8) < -18*(ordinary+4*side)
    return records,side,ordinary


def binomial_moments(rows, degree):
    """Directly sum simultaneous failure probabilities on all subsets through the given size."""
    names = sorted({abs(v) for row in rows for v in row})
    ids = {v: 1 << i for i,v in enumerate(names)}
    probes = [(sum(ids[abs(v)] for v in row), sum(ids[abs(v)] for v in row if v<0)) for row in rows]
    scale = 1 << len(names)
    totals = [0]*(degree+1)
    def visit(first, fixed, ones, size):
        totals[size] += scale >> fixed.bit_count()
        if size < degree:
            for i in range(first,len(probes)):
                scope, forbidden = probes[i]
                if not (fixed & scope & (ones ^ forbidden)):
                    visit(i+1, fixed|scope, ones|forbidden, size+1)
    visit(0,0,0,0)
    return tuple(F(v,scale) for v in totals)


def long_cycle_control():
    # Two six-edge bipartite cycles sharing one A vertex. Every B is private.
    side = 12
    scopes = []
    for loop, aa in enumerate(((0,1,2),(0,3,4))):
        for j in range(3):
            for a in (aa[j],aa[(j+1)%3]):
                scopes.append((1+a,1+side+len(scopes),1+2*side+3*loop+j))
    tables = []
    for twists in ((0,), (0,6)):
        rows = lifted_rows(side,scopes,[0]*len(scopes),2,perfect=False,twist_indices=twists)
        assert nx.is_connected(incidence(rows))
        source = SourcePackets.recognize(rows)
        tables.append(binomial_moments(source.ordinary,6))
    assert tables[0][:6]==tables[1][:6] and tables[0][6]!=tables[1][6]
    return tables[0][:6],tables[0][6]-tables[1][6]


if __name__ == "__main__":
    print("Equal three-moment cover pairs, differing fourth moments and first signed difference", covers())
    print("Linear triangle-free finite scopes, certified base side and ordinary clauses", linear_scope_check())
    print("Connected lifts with five matching binomial moments and their sixth difference", long_cycle_control())
