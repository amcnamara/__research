"""Check recovered balanced-square slopes, genuine fork incumbents, and both numbered outputs."""

from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
import sys

import networkx as nx

from binary_fork_projection_on_numbered_sat import fork_formula
from binary_low_services_on_numbered_sat import BinaryLowSource
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_signed_cocircuit_extensions_on_numbered_sat import audit_native_file, edge_blocks, signed_program
from check_signed_fork_cycles_on_numbered_sat import comparison_frames
from endpoint_slopes_from_balanced_numbered_sat_planes import (
    slope_fork_word, slope_functionals, slope_numbered_file, slope_solution, square_presentation,
)
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from identical_fork_requests_in_signed_sat_scopes import distinct_or_safe_word
from minimum_normal_coordinates_on_signed_fork_rings import priced_fork_word, read_domains
from signed_cocircuits_on_numbered_sat_fork_planes import cocircuit_fork_word, extension_support
from signed_parity_rings_with_ternary_fork_requests import guarded_request_rings, ordered_ring_ports


RAW_FILES = {
    "balanced-slopes-bare.rows": (18784920,"48f01f6c87b2a9668b50ba491ce3766363e3a473bc4926993525c55888ad8e8f"),
    "balanced-slopes-decorated.rows": (24717000,"45a83b2d1dff03d4a5f0f4d6a940b1e8dd76ca19f135df5aa07c8162ec9e4fed"),
}


def compare(path, bank_only):
    report = audit_native_file(path,RAW_FILES,"slopes",{"slopes": slope_fork_word},bank_only)
    print("Final replay",report,flush=True)
    assert report["stars"] == 32956
    if not bank_only:
        assert report["prices"]["slopes"] == (0,0) and len(report["digests"]) == 2


def marks_from_slopes(n, rows):
    edges = [(u,v) for u,v,_,_ in rows]
    groups = edge_blocks(n,edges)
    marks = {}
    for group,(_,_,p,q) in zip(groups,rows,strict=True):
        marks.update(zip(group,(0,p,q,p^q),strict=True))
    return edges,marks


def finite_rows():
    return [(0,1,0,0),(1,2,0,0),(0,2,0,0),(0,1,1,2),(0,2,1,3)]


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
    print("Omitted-label control",len(edges),"groups, 0/8 and 3/64.",flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 5 and sys.argv[1] == "--emit":
        emitter(Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
    elif len(sys.argv) == 3 and sys.argv[1] == "--receive":
        pair = slope_numbered_file(Path(sys.argv[2]),4)
        assert pair.costs == (0,0)
        print("Received",pair.method,pair.block_length,pair.costs,flush=True)
    elif len(sys.argv) == 3 and sys.argv[1] in ("--compare","--bank"):
        compare(Path(sys.argv[2]),sys.argv[1] == "--bank")
    else:
        fork_controls(3,finite_rows())
        boundary()
