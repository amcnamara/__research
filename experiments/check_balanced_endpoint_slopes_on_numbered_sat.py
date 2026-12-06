"""Check recovered balanced-square slopes, genuine fork incumbents, and both numbered outputs."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

import networkx as nx

from binary_fork_projection_on_numbered_sat import fork_formula
from binary_low_services_on_numbered_sat import BinaryLowSource
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_signed_cocircuit_extensions_on_numbered_sat import audit_native_file, edge_blocks, signed_program
from check_signed_fork_cycles_on_numbered_sat import comparison_frames
from choosing_pivot_polarities_before_exterior_pairs import _pivots_sharing_two_sites
from endpoint_slopes_from_balanced_numbered_sat_planes import (
    slope_fork_word, slope_functionals, slope_numbered_file, slope_solution, square_presentation,
)
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from identical_fork_requests_in_signed_sat_scopes import distinct_or_safe_word
from minimum_normal_coordinates_on_signed_fork_rings import priced_fork_word, read_domains
from signed_cocircuits_on_numbered_sat_fork_planes import cocircuit_fork_word, extension_support
from signed_parity_rings_with_ternary_fork_requests import guarded_request_rings, ordered_ring_ports
from variable_rings_with_only_binary_low_scopes import binary_ring_reprint


RAW_FILES = {
    "balanced-slopes-bare.rows": (18784920,"48f01f6c87b2a9668b50ba491ce3766363e3a473bc4926993525c55888ad8e8f"),
    "balanced-slopes-decorated.rows": (24717000,"45a83b2d1dff03d4a5f0f4d6a940b1e8dd76ca19f135df5aa07c8162ec9e4fed"),
}

WORD_HASHES = {
    "balanced-slopes-bare.rows": ("69b4c8ebfda66baa14708abe10a67247d1dae4e5611ee739650b82bc2bcf94dd",
                                 "fd14f4bb29d9706cf49db4b6a9b0e297b428d605da4b4f3f155a5edb2b26882c"),
    "balanced-slopes-decorated.rows": ("7469a12a062bed76f1c133a7012d1c5431ecc953d21889687c3f4deefd7bf02a",
                                      "eefbce8ac1aea3b3ab2bcb532169e566668b223fe05a9310c4eda5c68b4f15be"),
}


def compare(path, bank_only):
    report = audit_native_file(path,RAW_FILES,"slopes",{"slopes": slope_fork_word},bank_only)
    print("Final replay",report,flush=True)
    assert report["stars"] == 32956
    if bank_only:
        assert report["bank"] == (1,(2267,2267))
    else:
        expected = {"signed quadruples": 173758, "fixed": 104403, "minimum": 173758,
                    "common": 173758, "marked": 173758, "unmarked": 173758,
                    "request": 104587, "majority": 296, "slopes": 0}
        assert report["prices"] == {method: (loss,loss) for method,loss in expected.items()}
        assert report["digests"] == WORD_HASHES[path.name]


def marks_from_slopes(n, rows):
    edges = [(u,v) for u,v,_,_ in rows]
    groups = edge_blocks(n,edges)
    marks = {}
    for group,(_,_,p,q) in zip(groups,rows,strict=True):
        marks.update(zip(group,(0,p,q,p^q),strict=True))
    return edges,marks


def finite_rows():
    return [(0,1,0,0),(1,2,0,0),(0,2,0,0),(0,1,1,2),(0,2,1,3)]


def bank_candidates():
    rng = Random(1783)
    count = 0
    for n in range(2,19):
        for _ in range(16):
            sides = {(p,b): set(rng.sample(range(19),rng.randrange(9))) for p,b in product(range(n),(0,1))}
            unions = [sides[p,0] | sides[p,1] for p in range(n)]
            full = [(p,q) for p,q in combinations(range(n),2) if len(unions[p] & unions[q]) >= 2]
            assert list(_pivots_sharing_two_sites(sides)) == full
            count += n*(n-1)//2
    print("Indexed bank pairs checked against the Cartesian scan",count,flush=True)


def emitter(folder,seed,repeats):
    edges,marks = marks_from_slopes(3,finite_rows())
    program = signed_program(3,edges,marks,992)
    enc = guarded_request_rings(program.n,program.body)
    def fits(counts):
        return {"fixed": priced_fork_word(counts,1,fixed_basis=True), "slopes": slope_fork_word(counts)}
    frames,measures = comparison_frames(enc,fits,"slopes",seed,repeats,"fixed")
    raw = ordinary_rows(tuple(enumerate(frames)))
    for decorated in (False,True):
        name = "balanced-slopes-"+("decorated" if decorated else "bare")+".rows"
        print("Emitted",name,len(enc.rows),len(frames),measures,len(raw)*(25 if decorated else 19),
              write_native(folder/name,raw,decorated),flush=True)


def evaluate(x,rows):
    return all(not (a:=x[u]^p) or not (b:=x[v]^q) or a == b for u,v,p,q in rows)


def fork_controls(n,rows):
    edges,marks = marks_from_slopes(n,rows)
    assert extension_support(sorted(marks),marks) is None
    program = signed_program(n,edges,marks,992)
    enc = guarded_request_rings(program.n,program.body)
    counts,_,_,_ = ordered_ring_ports(enc)
    old = BinaryLowSource(counts)
    report = {}
    word = slope_fork_word(counts,report)
    try:
        cocircuit_fork_word(counts)
    except ValueError as exc:
        assert "no signed extension support" in str(exc)
    else:
        raise AssertionError("the earlier signed-block path accepted all balanced cocircuits")
    assert report["endpoints"] == n and report["squares"] == report["balanced"] == len(edges)
    prices = old.cost(word),old.cost(priced_fork_word(counts,1,fixed_basis=True)),old.cost(distinct_or_safe_word(counts))
    assert prices[0] == 0 and prices[1] >= sum(bool(p and q) for _,_,p,q in rows)
    print("Measured endpoint recovery",n,len(edges),len(enc.rows),report,prices,flush=True)


def boundary():
    rows = [(0,1,0,3),(0,1,2,0),(0,1,0,0),(2,0,0,2),(2,1,1,3),(2,0,0,2)]
    edges,marks = marks_from_slopes(3,rows)
    assert not any(evaluate(x,rows) for x in product((0,2),(0,3),(0,1)))
    assert sum(evaluate(x,rows) for x in product(range(4),repeat=3)) == 3
    try:
        slope_functionals(marks)
    except ValueError as exc:
        assert "no compatible selection" in str(exc)
    else:
        raise AssertionError("the observed labels should have no feasible section")
    program = signed_program(3,edges,marks,19)
    encoding = guarded_request_rings(program.n,program.body)
    counts,_,_,_ = ordered_ring_ports(encoding)
    try:
        slope_fork_word(counts)
    except ValueError as exc:
        assert "no compatible selection" in str(exc)
    else:
        raise AssertionError("the proper occurrence word lost the observed-list obstruction")
    word,cost = coherent_word(encoding,program,3,edges,marks,(0,0,2))
    assert cost == 0 and len(word) == len({abs(v) for row in encoding.rows for v in row})
    print("Omitted-label control",len(edges),"groups, 0/8 and 3/64, verified proper rows",len(encoding.rows),flush=True)


def coherent_word(encoding,program,n,edges,marks,values):
    roots = {}
    for i,value in enumerate(values):
        roots[2*i+1],roots[2*i+2] = value & 1,value >> 1
    for i,((u,v),group) in enumerate(zip(edges,edge_blocks(n,edges),strict=True)):
        shifted = [marks[h]^b for h,b in zip(group,(0,values[u],values[v],values[u]^values[v]),strict=True)]
        color = min(range(4),key=shifted.count)
        roots[2*(n+i)+1],roots[2*(n+i)+2] = color & 1,color >> 1
    base = program.assignment(roots)
    word = encoding.extend({**dict.fromkeys(range(1,program.n+1),1),
                            **{program.n+i: b for i,b in base.items()}})
    return word,sum(not any(word[abs(v)] == (v>0) for v in row) for row in encoding.rows)


def expander_program(graph):
    shore = nx.bipartite.color(graph)
    left = {v for v in graph if shore[v] == 1}
    pairs = nx.bipartite.maximum_matching(graph, top_nodes=left)
    match = sorted((v,pairs[v]) for v in left)
    pure = [(u,v) for u in sorted(left) for v in sorted(graph[u]) if v != pairs[u]]
    free = set(graph)
    separate = []
    for u,v in match:
        if u in free and v in free:
            separate.append((u,v))
            free.difference_update((u,v,*graph[u],*graph[v]))
    directions = {v: 1 if v in left else 2 for v in graph}
    # Retain one matched edge of the original color type in this finite comparison.
    for j,(u,v) in enumerate(separate[:len(match)-1]):
        directions[u if j%2==0 else v] = 3
    assert all(directions[u] != directions[v] for u,v in graph.edges)
    rows = [(u,v,0,0) for u,v in pure]+[(u,v,directions[u],directions[v]) for u,v in match]
    planted = [directions[v] if v in left else 0 for v in range(len(graph))]
    return rows,match,planted


def graph_controls():
    # Exact incidence graph of the seven nonzero points and seven lines of the Fano plane.
    graph = nx.Graph()
    graph.add_edges_from((i-1,6+j) for i,j in product(range(1,8),repeat=2) if (i&j).bit_count()%2==0)
    assert all(len(graph[v]) == 3 for v in graph)
    assert all(len(graph[u].keys() & graph[v].keys()) == 1 for u in range(7) for v in range(u))
    rows,match,planted = expander_program(graph)
    assert evaluate(planted,rows)
    uniform = [sum(not evaluate([c]*len(graph),[row]) for row in rows) for c in range(4)]
    assert min(uniform) > 0
    fork_controls(len(graph),rows)
    print("Four constant endpoint colors, blocked groups",uniform,flush=True)
    eps = Fraction(1,2**40)
    mu,penalty = (Fraction(num,2**57) for num in (405989817103029675,672210690907149225))
    target = (mu-Fraction(15,2**26)-915*(3*eps+5*eps/(1-eps))-Fraction(45,16)/(1-eps))/penalty
    def strict(u):
        return target.denominator * 17249**u < target.numerator * 17250**u
    assert not strict(119320) and strict(119321)
    print("First certified full threshold",119321,flush=True)


def signed_profiles():
    graph = nx.complete_bipartite_graph(3,3)
    n = len(graph)
    rows,match,planted = expander_program(graph)
    extras = [r for r in rows if r[2]]
    pos = rows + [r for r in extras for _ in range(16)]
    neg = rows + [(u,v,p,q) for u,v in match for p,q in product(range(4),repeat=2)]
    reference = None
    first_scopes = None
    for is_bad,terms in enumerate((pos,neg)):
        edges,marks = marks_from_slopes(n,terms)
        program = signed_program(n,edges,marks,14)
        enc = guarded_request_rings(program.n,program.body)
        if reference is None:
            reference = enc.rings
            a,b = slope_functionals(marks)
            assert all((c ^ ((a&h).bit_count()%2) ^ (2*((b&h).bit_count()%2))) != 0 for h,c in marks.items())
        else:
            enc = binary_ring_reprint(enc.original,allow_repeated_sites=True,ring_orders=reference)
        _,loss = coherent_word(enc,program,n,edges,marks,planted)
        scopes = Counter(tuple(sorted(map(abs,row))) for row in enc.rows)
        if first_scopes is None:
            first_scopes = scopes
        assert scopes == first_scopes and len(enc.rows) == 21210*n and loss == 3*n*is_bad
    print("Same signed-program scopes, proper rows, universal NO lower and scored YES/NO:",
          len(enc.rows),n//2,0,3*n,flush=True)


def gauge_controls():
    edges,marks = marks_from_slopes(3,finite_rows())
    w = 3+len(edges)
    rng = Random(7931)
    for _ in range(32):
        operations = [rng.sample(range(2*w),2) for _ in range(6*w)]
        shift = rng.getrandbits(2*w)
        def mix(x):
            for a,b in operations:
                x ^= ((x>>a)&1)<<b
            return x
        holes = []
        for h,b in marks.items():
            a,c = mix(h),mix(h<<w)
            rays = [a,c,a^c]
            values = dict(zip(rays,(b&1,b>>1,(b&1)^(b>>1)),strict=True))
            rng.shuffle(rays)
            holes.append({v: values[v]^((v&shift).bit_count()%2) for v in rays})
        rng.shuffle(holes)
        record = {}
        solution = slope_solution((),holes,record)
        assert record["endpoints"] == 3 and record["binary_clauses"] == 5
        assert all(any(((v&solution).bit_count()%2) != b for v,b in h.items()) for h in holes)
    for marks,reason in (({8+i:0 for i in range(8)},"overlap"),
                         (marks_from_slopes(2,[(0,1,0,0)]*3)[1],"two identifiable")):
        try:
            square_presentation(marks)
        except ValueError as exc:
            assert reason in str(exc)
        else:
            raise AssertionError("a hostile square presentation passed recognition")
    print("32 independent signed gauges, ambiguous cube and repeated single difference plane.",flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 5 and sys.argv[1] == "--emit":
        emitter(Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
    elif len(sys.argv) == 3 and sys.argv[1] == "--receive":
        path = Path(sys.argv[2])
        pair = slope_numbered_file(path,4)
        assert pair.costs == (0,0)
        for word,expected in zip(pair.words,WORD_HASHES[path.name],strict=True):
            digest = sha256(word.source_bits)
            digest.update(bytes(1))
            digest.update(word.private_bits.ravel())
            assert digest.hexdigest() == expected
        print("Received",pair.method,pair.block_length,pair.costs,flush=True)
    elif len(sys.argv) == 3 and sys.argv[1] in ("--compare","--bank"):
        compare(Path(sys.argv[2]),sys.argv[1] == "--bank")
    else:
        bank_candidates()
        fork_controls(3,finite_rows())
        boundary()
        gauge_controls()
        graph_controls()
        signed_profiles()
