"""Check hidden circuit/cocircuit supports, signed conditional extensions and the old SAT scores."""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product
from random import Random
import sys

import networkx as nx

from binary_column_base_packing import LinearBasis
from binary_fork_projection_on_numbered_sat import ForkFormula, fork_formula
from binary_low_services_on_numbered_sat import BinaryLowSource
from css_regular_recognition import linear_solve
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import literal_row
from identical_fork_requests_in_signed_sat_scopes import distinct_or_safe_word
from minimum_normal_coordinates_on_signed_fork_rings import priced_fork_word, read_domains
from reading_cubic_flows_without_marked_vertex_planes import unmarked_flow_solution
from signed_cocircuits_on_numbered_sat_fork_planes import (
    cocircuit_fork_assignment, cocircuit_fork_word, cocircuit_solution,
    dependency_columns, extension_support, signed_color_functionals,
)
from signed_parity_rings_with_ternary_fork_requests import guarded_request_rings, ordered_ring_ports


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


if __name__ == "__main__":
    control_local()
    source_controls()
