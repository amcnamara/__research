"""Independent cut, packing and connected-matroid tests on mixed incidence matrices."""

from fractions import Fraction
from itertools import combinations
from random import Random

from binary_column_base_packing import LinearBasis, maximum_packing, set_bits
from graphic_cut_certificates_for_physical_xor_evidence import (
    cocircuit_of_size_at_most_two, graphic_cut_certificate,
)
from layered_column_bases_on_the_physical_xor_path import LayeredBasisEnvelope


def source(n, pairs, rng):
    rank = n-1
    frame = [1 << i for i in range(rank)]
    if rank > 1:
        for _ in range(5*rank):
            i,j = rng.sample(range(rank),2)
            frame[i] ^= frame[j]
    frame.append(0)
    vertices = rng.sample(range(102,11*n+104),n)
    names = rng.sample(range(3,4*len(pairs)+7),len(pairs))
    columns,edges = {},{}
    for i in rng.sample(range(len(pairs)),len(pairs)):
        u,v = pairs[i]
        columns[names[i]] = frame[u] ^ frame[v]
        endpoints = vertices[u],vertices[v]
        edges[names[i]] = endpoints if rng.randrange(2) else endpoints[::-1]
    return columns,edges,vertices,names


def graph_connected(n,pairs):
    reached = {0}
    for _ in range(n):
        for u,v in pairs:
            if u in reached or v in reached:
                reached.update((u,v))
    return len(reached) == n


def partitions(n):
    """All unlabeled partitions of the numbered vertices, by first occurrence."""
    parts = [0]
    def visit():
        if len(parts) == n:
            yield parts[:]
            return
        for label in range(max(parts)+2):
            parts.append(label)
            yield from visit()
            parts.pop()
    yield from visit()


def small_matrix_cocircuits():
    """Control the matrix-only test, including simple nongraphic matroids."""
    rng = Random(6052981)
    cases = words = 0
    for rank in range(1,8):
        for _ in range(64):
            values = [1 << i for i in range(rank)]
            values.extend(rng.randrange(1,1 << rank) for _ in range(rng.randrange(12)))
            columns = dict(zip(rng.sample(range(200),len(values)),values))
            supports = {mask:frozenset(i for i,c in columns.items()
                                       if (mask & c).bit_count() % 2)
                        for mask in range(1,1 << rank)}
            minimum = min(map(len,supports.values()))
            found = cocircuit_of_size_at_most_two(columns,rank)
            if minimum <= 2:
                support,dual = found
                assert len(support) == minimum and supports[dual] == support
            else:
                assert found is None
            cases += 1
            words += len(supports)
    fano_columns = {i:i for i in range(1,8)}
    assert cocircuit_of_size_at_most_two(fano_columns,3) is None
    return cases+1,words+7


def assert_connected_matroid(columns):
    basis = LinearBasis()
    names = list(columns)
    tree = [j for j,i in enumerate(names) if basis.insert(columns[i],j)]
    neighbors = [set() for _ in names]
    for j,i in enumerate(names):
        if j not in tree:
            _, expression = basis.reduce(columns[i])
            for other in set_bits(expression):
                neighbors[j].add(other)
                neighbors[other].add(j)
    reached = {0}
    pending = [0]
    while pending:
        extra = neighbors[pending.pop()] - reached
        reached.update(extra)
        pending.extend(extra)
    assert len(reached) == len(names)


def all_small_graphs():
    rng = Random(77328)
    tested = duals = counts = 0
    for n in range(2,6):
        all_edges = list(combinations(range(n),2))
        parts = [p for p in partitions(n) if max(p)]
        for chosen in range(1 << len(all_edges)):
            pairs = [all_edges[i] for i in set_bits(chosen)]
            if not graph_connected(n,pairs):
                continue
            columns,edges,_,_ = source(n,pairs,rng)
            result = graphic_cut_certificate(columns,n-1,edges)
            literal = {u:frozenset(i for i,c in columns.items() if (u & c).bit_count() % 2)
                       for u in range(1,1 << (n-1))}
            for vertex,u in result.vertex_rows.items():
                assert literal[u] == {i for i,pair in edges.items() if vertex in pair}
            assert result.boundary == literal[result.dual]
            assert result.distance == min(map(len,literal.values()))
            assert result.internal == columns.keys()-result.boundary
            tiny = cocircuit_of_size_at_most_two(columns,n-1)
            if result.distance <= 2:
                support,dual = tiny
                assert literal[dual] == support and len(support) == result.distance
            else:
                assert tiny is None
            partition_bound = min(sum(p[u] != p[v] for u,v in pairs)//max(p) for p in parts)
            assert len(maximum_packing(columns,n-1).bases) == partition_bound
            duals += len(literal)
            counts += len(parts)
            tested += 1
    return tested,duals,counts


def two_cliques():
    rng = Random(21443)
    out = []
    for a,b in ((4,5),(6,8),(9,9),(12,13)):
        pairs = [*combinations(range(a),2),*combinations(range(a,a+b),2),(0,a),(1,a+1)]
        columns,edges,vs,names = source(a+b,pairs,rng)
        rank = a+b-1
        cert = graphic_cut_certificate(columns,rank,edges)
        assert {cert.shore,cert.other_shore} == {frozenset(vs[:a]),frozenset(vs[a:])}
        assert cert.distance == 2 and cert.boundary == set(names[-2:])
        assert cocircuit_of_size_at_most_two(columns,rank) == (cert.boundary,cert.dual)
        blocks,inner = cert.blocks_at_connectivity(3)
        assert set(blocks) == {cert.shore,cert.other_shore} and inner == cert.internal
        packed = maximum_packing(columns,rank)
        env = LayeredBasisEnvelope(columns,rank,inner,Fraction(1,2))
        assert len(packed.bases) == 2 and env.ranks == (rank-1,1)
        assert [len(p.bases) for p in env.packings] == [min(a//2,b//2),2]
        assert len(set(columns.values())) == len(columns)
        assert_connected_matroid(columns)
        if min(a,b) >= 6:
            assert env.normalizer/env.lower < Fraction(5,3)**rank
        out.append((a,b,rank,len(columns),len(env.packings[0].bases)))
    return out


def satellite_cliques():
    rng = Random(352091)
    out = []
    for n,q,d in ((9,3,2),(16,4,3),(25,5,3),(36,6,4)):
        pairs = list(combinations(range(n),2))
        core_length = len(pairs)
        for j in range(q):
            pairs.extend((v,n+j) for v in rng.sample(range(n),d))
        rank = n+q-1
        columns,edges,vs,names = source(n+q,pairs,rng)
        cert = graphic_cut_certificate(columns,rank,edges)
        assert cert.distance == d
        assert any(len(s) == 1 and s <= set(vs[n:]) for s in (cert.shore,cert.other_shore))
        blocks,inner = cert.blocks_at_connectivity(d+1)
        assert set(blocks) == {frozenset(vs[:n]),*(frozenset((v,)) for v in vs[n:])}
        assert inner == set(names[:core_length]) and len(cert.internal) > len(inner)
        global_packing = len(maximum_packing(columns,rank).bases)
        assert global_packing == d and len(set(columns.values())) == len(columns)
        assert_connected_matroid(columns)
        env = LayeredBasisEnvelope(columns,rank,inner,Fraction(1,2))
        assert env.ranks == (n-1,q) and [len(p.bases) for p in env.packings] == [n//2,d]
        rate = Fraction(1,2)**d
        whole = ((1+rate)/(1-rate))**rank
        assert (2**rank-1)*rate > 1 and env.normalizer/env.lower < whole
        out.append((n,q,d,len(columns),global_packing,n//2))
    # n=2^(4h), q=sqrt(n), d=3h. The whole-packing exponent exceeds
    # 2^h; the two separate exponents are at most 2^(-h) each.
    for h in range(1,65):
        n,q,d = 1 << (4*h),1 << (2*h),3*h
        assert (n+q-1) >= 1 << (d+h)
        assert q == 1 << (d-h) and (n-1).bit_length()+h <= n//2
    return out


def exceptional_controls():
    rng = Random(373)
    pairs = [(0,1),(0,1),(0,2),(1,2)]
    columns,edges,_,_ = source(3,pairs,rng)
    cert = graphic_cut_certificate(columns,2,edges)
    assert cert.distance == 2 and len(set(columns.values())) < len(columns)
    assert cert.blocks_at_connectivity(1)[1] == set(edges)
    assert cert.blocks_at_connectivity(4)[1] == set()
    assert cocircuit_of_size_at_most_two({},0) is None
    c,e,v,ids = source(4,list(combinations(range(4),2)),rng)
    bad = [({**c,ids[0]:c[ids[1]]},3,e),
           (c,3,{**e,ids[0]:(v[0],v[0])}),
           ({k:x for k,x in c.items() if k != ids[0]},3,e),
           ({k:1 for k in c},3,e),
           ({0:1,1:2,2:4},3,{0:(0,1),1:(0,1),2:(2,3)})]
    for args in bad:
        try:
            graphic_cut_certificate(*args)
        except ValueError:
            continue
        raise AssertionError("accepted an invalid named graphic representation")
    return len(bad)


if __name__ == "__main__":
    print("connected mixed graphs, nonzero duals, partition bounds", all_small_graphs(), flush=True)
    print("general mixed matrices and nonzero duals", small_matrix_cocircuits(), flush=True)
    print("two-clique cuts and internal basis packings", two_cliques(), flush=True)
    print("satellite mincuts and packed clique restrictions", satellite_cliques(), flush=True)
    print("rejected invalid graphic frames", exceptional_controls())
