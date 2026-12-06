"""Check hidden circuit/cocircuit supports, signed conditional extensions and the old SAT scores."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import partial
from itertools import product
from pathlib import Path
from random import Random
import sys

import networkx as nx

from binary_column_base_packing import LinearBasis
from binary_fork_projection_on_numbered_sat import fork_formula
from binary_low_services_on_numbered_sat import BinaryLowSource
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_signed_fork_cycles_on_numbered_sat import comparison_frames
from css_regular_recognition import linear_solve
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import literal_row
from identical_fork_requests_in_signed_sat_scopes import distinct_or_safe_word
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from minimum_normal_coordinates_on_signed_fork_rings import priced_fork_word, read_domains
from reading_cubic_flows_without_marked_vertex_planes import unmarked_flow_solution
from signed_cocircuits_on_numbered_sat_fork_planes import (
    cocircuit_fork_word, cocircuit_solution,
    cocircuit_numbered_file, dependency_columns, extension_support, packed_calibrated_words,
    signed_color_functionals,
)
from signed_parity_rings_with_ternary_fork_requests import guarded_request_rings, ordered_ring_ports
from variable_rings_with_only_binary_low_scopes import binary_ring_reprint


def edge_blocks(n, edges):
    return [tuple((1 << (n+i)) ^ d for d in (0, 1 << u, 1 << v, (1 << u) ^ (1 << v)))
            for i,(u,v) in enumerate(edges)]


def adverse_marks(groups):
    """Choose signed constraints only on columns outside the original partial reader's basis."""
    columns = sorted(h for group in groups for h in group)
    span = LinearBasis()
    basis = {h for i,h in enumerate(columns) if span.insert(h, i)}
    axis_word = linear_solve((h, 1) for h in basis)
    marks = dict.fromkeys(columns, 0)
    for group in groups:
        outside = [h for h in group if h not in basis]
        one = next((h for h in outside if (axis_word & h).bit_count() % 2), None)
        if one is None:
            assert len(outside) >= 2
            marks[outside[0]] = 1
        else:
            marks[one] = 3
    return marks


@dataclass
class Source:
    n: int
    input_count: int
    body: tuple
    additions: list

    def assignment(self, roots):
        zero = {j: roots.get(j, 0) for j in range(1, self.n+1)}
        for a,b,new in self.additions:
            zero[new] = zero[a] ^ zero[b]
        return {j: bit ^ 1 for j,bit in zero.items()}


def signed_program(n, edges, marks, seed):
    """Encode true differences by ternary parities and independently reframe every displayed color."""
    groups = edge_blocks(n, edges)
    input_count = 2*(n+len(edges))
    cursor = input_count
    body, additions = [], []
    rng = Random(seed)
    def fresh():
        nonlocal cursor
        cursor += 1
        return cursor
    def add(a,b):
        z = fresh()
        body.extend(literal_row((a,b,z), h) for h in (1,2,4,7))
        additions.append((a,b,z))
        return z
    for i, ((u,v), group) in enumerate(zip(edges,groups,strict=True)):
        pairs = [(2*(n+i)+1, 2*(n+i)+2)]
        first = tuple(add(a, 2*u+j+1) for j,a in enumerate(pairs[0]))
        second = tuple(add(a, 2*v+j+1) for j,a in enumerate(pairs[0]))
        both = tuple(add(a, 2*v+j+1) for j,a in enumerate(first))
        pairs.extend((first,second,both))
        pad = fresh()
        for h,(a,b) in zip(group,pairs,strict=True):
            rays = (a,b,add(a,b))
            x, y = rng.sample(range(3), 2)
            low, high = marks[h] & 1, marks[h] >> 1
            bits = (low, high, low ^ high)
            corner = bits[x] | (bits[y] << 1)
            body.extend(literal_row((rays[x],rays[y],pad), corner | (p << 2)) for p in (0,1))
    # The complementing negative guard in the designated old port order reads the homogeneous bits.
    return Source(cursor, input_count, tuple(tuple(-v for v in row) for row in body), additions)


def control_local():
    for marks in product(range(4),repeat=4):
        blocked = 0
        for x,y in product(range(4),repeat=2):
            offsets = {a ^ b for a,b in zip(marks,(0,x,y,x^y),strict=True)}
            blocked += len(offsets) == 4
        total = marks[0] ^ marks[1] ^ marks[2] ^ marks[3]
        assert blocked == (0 if total else 6)
    rng = Random(864)
    for n in range(2,8):
        for _ in range(40):
            cols = rng.sample(range(1,1 << n), rng.randrange(1, min(14, 1 << n)))
            marks = {h: rng.randrange(4) for h in cols}
            checks = dependency_columns(cols)
            actual = set()
            for mask in range(1 << n):
                support = tuple(i for i,h in enumerate(cols) if (mask & h).bit_count() % 2)
                if len(support) <= 3 and support:
                    actual.add(support)
                elif len(support) == 4:
                    a,b,c,d = (cols[i] for i in support)
                    if a^b^c^d == 0 and marks[a]^marks[b]^marks[c]^marks[d]:
                        actual.add(support)
            chosen = extension_support(cols, marks)
            assert (chosen is None) == (not actual)
            if chosen is not None:
                assert tuple(sorted(chosen)) in actual
            for i in range(len(cols)):
                assert bool(checks[i]) == ((i,) not in actual)
    print("Checked 4096 signed boundaries and all short row-space supports on 240 binary inputs.",flush=True)


def source_controls():
    cases = [(2, [(0,1)]*3), (4, sorted(nx.complete_graph(4).edges())),
             (6, sorted(nx.complete_bipartite_graph(3,3).edges()))]
    for n, edges in cases:
        groups = edge_blocks(n,edges)
        marks = adverse_marks(groups)
        prog = signed_program(n, edges, marks, 992)
        proper = guarded_request_rings(prog.n, prog.body)
        counts, _, _, _ = ordered_ring_ports(proper)
        old = BinaryLowSource(counts)
        report = {}
        fresh = cocircuit_fork_word(counts, report)
        prices = (old.cost(fresh), old.cost(priced_fork_word(counts,1,fixed_basis=True)),
                  old.cost(distinct_or_safe_word(counts)))
        assert prices[0] == 0 and prices[1] >= len(edges) and prices[2] >= prog.n
        assert len(proper.rows) == 30*(4*n+74*len(edges))
        assert report["supports"][0] == 4
        assert report["classes"] == 4*len(edges) and report["rank"] == n+len(edges)
        _,_,eq,holes = read_domains(fork_formula(old))
        try:
            unmarked_flow_solution(eq,holes)
        except ValueError as exc:
            assert "no common signed origin" in str(exc)
        else:
            raise AssertionError("all damaged quadrilaterals shared an origin")
        print("Base sites, edges, proper rows, two-coordinate rank, extension widths, old scores:",
              n,len(edges),len(proper.rows),2*report["rank"],report["supports"],prices,flush=True)


def matrix_controls():
    from forest_phase_characters import basis
    # A connected cubic control with a nontrivial edge boundary at every balanced cut.
    graph = nx.random_regular_graph(3, 16, seed=394)
    n = len(graph)
    edges = sorted(tuple(sorted(e)) for e in graph.edges)
    assert not list(nx.bridges(graph))
    cuts = [sum(((w >> i) ^ (w >> j)) & 1 for i,j in edges) for w in range(1 << n) if w.bit_count() == n//2]
    assert min(cuts) >= 4
    groups = edge_blocks(n,edges)
    marks = adverse_marks(groups)
    first,second = signed_color_functionals(marks)
    assert all(((h & first).bit_count() % 2) + 2*((h & second).bit_count() % 2) != b for h,b in marks.items())
    a,b = edges[0]
    graph.remove_edge(a,b)
    path = nx.shortest_path(graph,a,b)
    kill = LinearBasis()
    for i in range(1,len(edges)):
        kill.insert(1 << (n+i), i)
    for i,j in zip(path[:-2],path[1:-1],strict=True):
        kill.insert((1 << i) ^ (1 << j), len(edges)+i)
    def quotient(h):
        for j in sorted(kill.pivots,reverse=True):
            if (h >> j) & 1:
                h ^= kill.pivots[j][0]
        return h
    images = {quotient(h) for h in marks}
    u,v = (quotient(1 << s) for s in (a,b))
    fano = {u,v,u^v,*(quotient(h) for h in groups[0])}
    assert len(fano) == 7 and len(basis(fano)) == 3 and 0 not in fano and fano <= images
    small = [h for g in edge_blocks(2,[(0,1)]*3) for h in g]
    deficit = max(i.bit_count() - 2*len(basis(h for j,h in enumerate(small) if i >> j & 1))
                  for i in range(1 << len(small)))
    assert deficit == 2
    rng = Random(7074)
    for _ in range(32):
        w = max(small).bit_length()
        changes = tuple(rng.sample(range(2*w),2) for _ in range(8*w))
        affine = rng.getrandbits(2*w)
        def scramble(x):
            for i,j in changes:
                x ^= ((x >> i) & 1) << j
            return x
        marks = adverse_marks(edge_blocks(2,[(0,1)]*3))
        holes = []
        for h,color in marks.items():
            first,second = scramble(h),scramble(h << w)
            rays = [first,second,first^second]
            vals = {r: bit ^ ((r & affine).bit_count() % 2)
                    for r,bit in zip(rays,(color&1,color>>1,(color&1)^(color>>1)),strict=True)}
            rng.shuffle(rays)
            holes.append({r: vals[r] for r in rays})
        rng.shuffle(holes)
        solution = cocircuit_solution((),holes)
        assert all(any(((solution & r).bit_count() % 2) != b for r,b in hole.items()) for hole in holes)
    eps = Fraction(1,2**40)
    mu,penalty = (Fraction(num,2**57) for num in (405989817103029675,672210690907149225))
    target = (mu-Fraction(15,2**26)-915*(3*eps+5*eps/(1-eps))-Fraction(45,16)/(1-eps))/penalty
    def strict(u):
        return target.denominator * 5749**u < target.numerator * 5750**u
    assert not strict(39771) and strict(39772)
    print("Measured Fano restriction after contraction; cubic bisections", len(cuts), min(cuts),
          "all 4096 deficiencies, 32 scrambled full-sheet gauges, native threshold 39772.",flush=True)


def check_opposite_signs():
    cases = [(2,[(0,1)]*3,[(0,1)]), (4,sorted(nx.complete_graph(4).edges()),[(0,1),(2,3)])]
    for n,original,matching in cases:
        edges = list(original) + [e for e in matching for _ in range(16)]
        groups = edge_blocks(n, edges)
        positive = adverse_marks(groups)
        choices = tuple(product(range(4),repeat=2))
        assert all(sum(len({0,x^p,y^q,x^y^p^q}) == 4 for p,q in choices) == 6
                   for x,y in choices)
        negative = positive.copy()
        for i,group in enumerate(groups[len(original):]):
            p,q = choices[i % 16]
            negative.update(zip(group,(0,p,q,p^q),strict=True))
        old_rings = None
        profiles = []
        for bad,marks in enumerate((positive,negative)):
            source = signed_program(n,edges,marks,61)
            proper = guarded_request_rings(source.n,source.body)
            if old_rings is None:
                old_rings = proper.rings
            else:
                proper = binary_ring_reprint(proper.original,allow_repeated_sites=True,ring_orders=old_rings)
            profiles.append(Counter(tuple(sorted(map(abs,row))) for row in proper.rows))
            # All base values are zero. A least frequent private color attains each conditional minimum.
            roots = {}
            for i,group in enumerate(groups):
                color = min(range(4),key=lambda c: sum(marks[h] == c for h in group))
                roots[2*(n+i)+1],roots[2*(n+i)+2] = color & 1,color >> 1
            base = source.assignment(roots)
            word = proper.extend({**dict.fromkeys(range(1,source.n+1),1),
                                  **{source.n+i: b for i,b in base.items()}})
            actual = sum(not any(word[abs(v)] == (v > 0) for v in row) for row in proper.rows)
            assert actual == 3*n*bad and len(proper.rows) == 21210*n
        assert profiles[0] == profiles[1]
        print("Same unsigned proper scopes; arbitrary-word NO lower, coherent YES/NO upper:",
              n,21210*n,n//2,0,3*n,flush=True)


def emit_calibrated(folder, seed, repeats):
    edges = [(0,1)]*3
    marks = adverse_marks(edge_blocks(2, edges))
    prog = signed_program(2, edges, marks, 992)
    proper = guarded_request_rings(prog.n, prog.body)
    def centers(counts):
        return {"weighted basis": priced_fork_word(counts,1,fixed_basis=True),
                "signed quadruples": cocircuit_fork_word(counts)}
    frames, measures = comparison_frames(proper, centers, "signed quadruples", seed, repeats, "weighted basis")
    raw = ordinary_rows(tuple(enumerate(frames)))
    for decorated in (False,True):
        name = "signed-quads-" + ("decorated" if decorated else "bare") + ".rows"
        digest = write_native(folder / name, raw, decorated)
        print("Emitted", name, len(frames), measures, len(raw)*(25 if decorated else 19), digest, flush=True)


RAW_FILES = {
    "signed-quads-bare.rows": (10558680, "50dc5dff691bf41b0a3bd0422b6de59fab27ebe8aaaddae757e5171b2c87f804"),
    "signed-quads-decorated.rows": (13893000, "d0e689892b0dc992abe758ff5f8bb022afce3b6d86b191947c1785f2ad229fcc"),
}

RETURNED_BITS = {
    "signed-quads-bare.rows": (
        "5302e51f9bb1c28c43d1ccf3b0d549c7d1d5a65c00e64a59b3c19774c8e9ee91",
        "1bd7d15bf1d3d27ee15a8de69829e9da1de6ce06ccb2b6f61037ac9613030b67"),
    "signed-quads-decorated.rows": (
        "df949ab80f5e2d9cc9621358b9d5d871c3285c7981b5da15c6368614d2b10f28",
        "69926ea7a9e96caf1ee31e58cef2efe73a3b97b47a762faf690ba5ad18d522a3"),
}


def audit_native_file(path, files, selected, extra_fits, bank_only=False):
    """Replay the common calibrated, public-fork and bank candidates on a signed file."""
    from hashlib import sha256
    from bank_conflicts_on_received_numbered_sat_stars import fit_bank_conflicts, pooled_trials
    from charged_quartet_cuts_on_expanding_sat_sources import numbered_primary_exteriors
    from check_held_out_native_entry_of_the_two_plus_three_sat_service import file_digest
    from packed_numbered_words_on_physical_sat_conflicts import PackedNative
    from reading_binary_low_services_from_supported_triangles import triangle_service_layouts
    from reading_cubic_flows_without_marked_vertex_planes import unmarked_flow_word
    from reading_folded_sat_domains_after_support_erasing_trims import retained_primary_word
    from reading_forbidden_flats_between_signed_fork_cycles import flat_fork_word
    from reading_signed_sat_multiplicities_with_two_calibrated_banks import majority_word
    from reading_union_labels_on_punctured_folded_sat_scopes import punctured_domain_relations
    from recovering_cubic_flows_from_signed_fork_planes import flow_fork_word
    import numpy as np

    wire = PackedNative(path)
    assert (len(wire.rows), file_digest(path)) == files[path.name]
    stars = {s.pivot: wire.raw.rows[30*i:30*(i+1)] for i,s in enumerate(wire.raw.stars)}
    sites = {abs(v) for _,a,b in wire.raw.rows for v in (a,b)}
    def costs(bits):
        return tuple(wire.word(bits, j)[1] for j in (0,1))
    def key(cost):
        return max(cost), sum(cost)
    constant = costs(dict.fromkeys(sites, 0))
    print(path.name, "signed constant section", constant, flush=True)
    if bank_only:
        best = None
        for length,coords,factors in pooled_trials(wire.raw, stars):
            fit = fit_bank_conflicts(factors)
            if fit is not None:
                price = costs({v: fit.word[coords[v][0]] ^ coords[v][1] for v in sites})
                assert sum(price) <= fit.errors
                if best is None or key(price) < key(best[1]):
                    best = length, price
                if not max(price):
                    break
        if best is None or key(constant) < key(best[1]):
            best = None, constant
        print(path.name, "public bank", best, flush=True)
        return {"stars": len(stars), "bank": best}
    layout_count = sum(1 for _ in triangle_service_layouts(wire.raw, stars, None, BinaryLowSource))
    assert layout_count == 0, "this calibrated control acquired a separate signed-triangle fit"
    # A homogeneous left side can receive opposite signs. Any such pair is an odd-system refutation.
    rhs = {}
    for row in wire.raw.rows:
        support = tuple(sorted(map(abs,row)))
        sign = sum(v < 0 for v in row) % 2
        if rhs.setdefault(support, sign) != sign:
            break
    else:
        positions = {v: i for i,v in enumerate(sorted(stars.keys() | sites))}
        assert linear_solve((sum(1 << positions[v] for v in row), 1 ^ b) for row,b in rhs.items()) is None
    def no_primary(_):
        raise AssertionError("this finite packet reached a complete signed-domain callback")
    read = partial(retained_primary_word, read_relations=partial(punctured_domain_relations, repetitions=4),
                   anchor_size=5)
    assert not list(numbered_primary_exteriors(wire.raw, sites, no_primary, read))
    fits = {"signed quadruples": cocircuit_fork_word, "fixed": partial(priced_fork_word,limit=1,fixed_basis=True),
            "minimum": partial(priced_fork_word,limit=1), "common": flat_fork_word,
            "marked": flow_fork_word, "unmarked": unmarked_flow_word, "request": distinct_or_safe_word,
            "majority": lambda counts: majority_word(counts.elements())}
    fits.update(extra_fits)
    best = dict.fromkeys(fits, constant)
    digests = []
    for pair in packed_calibrated_words(wire, fits):
        label = pair.method
        best[label] = min((best[label], pair.costs), key=key)
        print(path.name, label, "calibrated length", pair.block_length, pair.costs, flush=True)
        if label == selected and pair.block_length is None:
            for w,cost in zip(pair.words,pair.costs,strict=True):
                bits = np.concatenate((w.source_bits, np.zeros(1, dtype=np.uint8), w.private_bits.ravel()))
                # Names may omit unused positive integers. Check totals on the actual sorted name list.
                total = 0
                for start in range(0, len(wire.rows), 65536):
                    rows = wire.rows[start:start+65536]
                    names = np.abs(rows)
                    index = np.where(names < w.anchor, np.searchsorted(w.source_names,names),
                                     names - w.anchor + len(w.source_names))
                    total += int(np.count_nonzero(~np.any(bits[index] ^ (rows < 0),axis=1)))
                assert total == cost
                digests.append(sha256(bits).hexdigest())
                print("All named bits", len(bits), digests[-1], flush=True)
    best["marked"] = min((best["minimum"],best["marked"]),key=key)
    best["unmarked"] = min((best["marked"],best["unmarked"]),key=key)
    best["signed quadruples"] = min((best["unmarked"],best["signed quadruples"]),key=key)
    best[selected] = min((best["signed quadruples"],best[selected]),key=key)
    print(path.name, "verified public and calibrated scores", best, flush=True)
    return {"stars": len(stars), "prices": best, "digests": tuple(digests)}


def compare_native(path, bank_only=False):
    report = audit_native_file(path, RAW_FILES, "signed quadruples", {}, bank_only)
    assert report["stars"] == 18524
    if bank_only:
        assert report["bank"] == (1,(1357,1357))
        return
    expected = {"signed quadruples": 0, "fixed": 55682, "minimum": 95256, "common": 95256,
                "marked": 95256, "unmarked": 95256, "request": 113, "majority": 184}
    assert report["prices"] == {label: (cost,cost) for label,cost in expected.items()}
    assert report["digests"] == RETURNED_BITS[path.name]
    assert 16*1357 < 45*report["stars"] < 16*55682


if __name__ == "__main__":
    if len(sys.argv) == 5 and sys.argv[1] == "--emit":
        emit_calibrated(Path(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    elif len(sys.argv) == 3 and sys.argv[1] in ("--compare","--bank"):
        compare_native(Path(sys.argv[2]), sys.argv[1] == "--bank")
    elif len(sys.argv) == 3 and sys.argv[1] == "--receive":
        pair = cocircuit_numbered_file(Path(sys.argv[2]), 4)
        assert pair.costs == (0,0)
        print("Packed public signed-cocircuit reader", pair.method, pair.block_length, pair.costs, flush=True)
    else:
        control_local()
        source_controls()
        matrix_controls()
        check_opposite_signs()
