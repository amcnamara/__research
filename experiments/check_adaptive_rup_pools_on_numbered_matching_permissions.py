"""Test adaptive clause pools, nonmonotone original AT checks and full four-site RUP proofs."""

import argparse
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
import os
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from bounded_resolution_on_partial_permission_inputs import propagate
from check_fixed_rup_on_original_numbered_half_clique_prints import (
    parse_dimacs, read_additions, replay, stock, verify_positive,
)
from check_matching_duality_on_two_cliques_and_isolates import ZERO, ONE, clique_projection
from fixed_rup_proofs_on_numbered_triangle_free_residuals import make_fixed_rup, write_dimacs
from monotone_circuits_for_adaptive_rup_clause_pools import RupPool
from monotone_predicates_in_two_use_signed_horn_regions import FALSE, TRUE
from width_three_consequences_of_numbered_clique_panels import public_host


def value(logic, root, word):
    bits = {FALSE: False, TRUE: True}
    bits.update((j+1, bool(word >> j & 1)) for j in range(logic.inputs))
    for wire, (op, a, b) in logic.gates.items():
        assert op in ("and", "or") and a < wire and b < wire
        bits[wire] = bits[a] and bits[b] if op == "and" else bits[a] or bits[b]
    return bits[root]


def any_order(rows, offered):
    """Independent search over every remaining next candidate, with failed ones available for retry."""
    def possible(extra, clause):
        return propagate([*rows,*extra], [-v for v in clause])[0] is None

    @lru_cache(None)
    def visit(indices):
        extra = [offered[i] for i in indices]
        if possible(extra, ()):
            return True
        return any(i not in indices and possible(extra, row) and visit(tuple(sorted((*indices,i))))
                   for i,row in enumerate(offered))
    return visit(())


def direct_stream(rows, stream):
    deck = list(rows)
    for row in stream:
        if propagate(deck, [-v for v in row])[0] is not None:
            return False
        deck.append(row)
    return stream[-1] == ()


def circuit_tests():
    rng = Random(975121)
    checks = 0
    for _ in range(80):
        def clause():
            scope = rng.sample(range(1,5),rng.randrange(1,4))
            return tuple(v if rng.getrandbits(1) else -v for v in scope)
        fixed = [clause() for _ in range(4)]
        optional = [(j,clause()) for j in range(1,4)]
        offered = [clause() for _ in range(4)]
        streams = [(*offered,()), (*reversed(offered),())]
        model = RupPool(3, fixed, optional)
        circuit = model.closure(offered)
        roots = [model.fixed_stream(s) for s in streams]
        for word in range(8):
            rows = [*fixed, *(c for j,c in optional if word >> (j-1) & 1)]
            assert value(model.logic,circuit,word) == any_order(rows,offered)
            for s,r in zip(streams,roots,strict=True):
                assert value(model.logic,r,word) == direct_stream(rows,s)
            checks += 3
    bogus = RupPool(0,[(1,)],[])
    assert not value(bogus.logic,bogus.fixed_stream([(-1,),()]),0)
    print("adaptive all-orders / fixed-stream input comparisons, spurious final conflict rejected",checks,flush=True)


def packet_audit(host):
    edges = len(host.permissions)
    indices = [3,4,5]
    enabled = list(host.printed_permissions([1]*edges))
    denied = list(host.printed_permissions([0]*edges))
    fixed, optional, pool = [], [], []
    for j,e in enumerate(indices,1):
        a = len(host.fields)+1+3*e
        z = host.permissions[e]
        fixed.extend([(z,), *enabled[8*e:8*e+8]])
        optional.append((j,denied[8*e+7]))
        pool.extend([(-a,),(-a-1,),(-a,-a-1),(-a,a+1),(a,-a-1)])
        for zp, av, bv, cv in product((0,1),repeat=4):
            vals = {z:zp, a:av, a+1:bv, a+2:cv}
            def holds(row):
                return any(vals[abs(x)] == (x>0) for x in row)
            pad = all(map(holds,enabled[8*e:8*e+7]))
            assert pad == (av == bv == cv == 0)
            for switch in (enabled[8*e+7],denied[8*e+7]):
                assert (pad and holds(switch)) == (pad and holds(switch) and holds(enabled[8*e+7]))
    model = RupPool(3,fixed,optional)
    root = model.closure(pool)
    # Every active pair conflict must be unlocked through the real zero pads.
    outcomes = []
    for word in range(8):
        rows = [*fixed, *(c for j,c in optional if word >> (j-1) & 1)]
        assert propagate(rows)[0] is not None
        actual = bool(word)
        assert value(model.logic, root, word) == actual
        if actual:
            e = indices[(word & -word).bit_length()-1]
            a = len(host.fields)+1+3*e
            witness = [(-a,-a-1),(-a,a+1),(-a,), (a,-a-1),(-a-1,),()]
            assert direct_stream(rows,witness)
        outcomes.append(actual)
    print("three real clamped zero pads, optional activations, AND/OR gates",outcomes,len(model.logic.gates),flush=True)


def co_graph(side, missing):
    n = 2*side+2
    actual, labels = clique_projection(n, n//2)
    assert actual == side
    return tuple(int(label == ONE or label != ZERO and not (missing >> label & 1)) for label in labels)


def calibrated_rectangles(side):
    vertices = range(2*side)
    rectangles = []
    for sites in combinations(vertices,side+1):
        rect = sum(1 << (i*side+j-side) for i in sites for j in sites if i < side <= j)
        rectangles.append((sites,rect))
    assert len(rectangles) == comb(2*side,side+1)
    masks = [sum(1 << (i*side+j) for i,j in enumerate(p)) for p in permutations(range(side))]
    for word in range(1 << (side*side)):
        assert all(rect & word for _,rect in rectangles) == any((w & word) == w for w in masks)
    full = (1 << (side*side))-1
    for sites, r in rectangles:
        assert [s for s,rect in rectangles if not (rect & (full ^ r))] == [sites]
    return rectangles


def normalized_cnf(original, result, host):
    """Append the same enabled row per edge on every input, retaining all original clauses."""
    extra = list(host.printed_permissions((1,)*len(host.permissions)))[7::8]
    with original.open() as source, result.open("w") as target:
        _, _, nv, nr = source.readline().split()
        target.write(f"p cnf {nv} {int(nr)+len(extra)}\n")
        target.writelines(source)
        target.writelines(f"{a} {b} {c} 0\n" for a,b,c in extra)


def full_tests(directory, checkers):
    n, side = 8, 3
    host = public_host(n)
    packet_audit(host)
    rectangle_sets = calibrated_rectangles(side)
    diagonal = sum(1 << (i*side+i) for i in range(side))
    base = co_graph(side,diagonal)
    repaired = co_graph(side, diagonal ^ 1)
    no_e = co_graph(side, diagonal | 1 << 1)
    no_f = co_graph(side, diagonal | 1 << 6)
    signed = {}
    for label,g in (("diagonal",base),("repair",repaired),("deny-e",no_e),("deny-f",no_f)):
        path = directory/f"{label}.cnf"
        write_dimacs(path,host,g)
        normalized = directory/f"{label}-norm.cnf"
        normalized_cnf(path,normalized,host)
        signed[label] = path,normalized

    for width in (3,4):
        obj = make_fixed_rup(n,forbidden_size=width)
        drat, lrat = directory/f"{width}.drat",directory/f"{width}.lrat"
        drat.write_bytes(obj.drat())
        lrat.write_bytes(obj.lrat())
        additions = read_additions(drat.read_bytes(),lrat.read_bytes(),obj.original_count,obj.variables,width)
        for label,expected in (("diagonal",width==4),("repair",False)):
            path,normalized = signed[label]
            _, raw = parse_dimacs(path)
            if label == "repair":
                pos = verify_positive(raw,host,repaired,n)
                _, both = parse_dimacs(normalized)
                assert verify_positive(both,host,repaired,n) == pos
            status, _, _ = replay(raw, additions, dict(obj.obstructions))
            assert status == expected
            if checkers:
                assert stock(checkers/"drat-trim",path,drat,("-f","-U","-I"))[0] == expected
                assert stock(checkers/"lrat-check",path,lrat)[0] == expected
        print("physical width, sites tested, proof clauses, hints",width,len(obj.obstructions),len(additions),
              sum(len(hints) for _,hints in additions),flush=True)

    # The two probes name only existing product/pad sites. The common binary helpers
    # are actual RUP consequences of the seven pad rows, regardless of the switch.
    positions = [list(combinations(range(n),2)).index(e) for e in ((0,4),(2,3))]
    probes,helpers = [],[]
    for e in positions:
        a, z = len(host.fields)+1+3*e, host.permissions[e]
        probes.append((-z,-a))
        helpers.append((-a,-a-1))
    suffix = (directory/"4.drat").read_bytes()
    streams = ((probes[0],), (probes[0],*helpers,probes[1]), (probes[1],*helpers,probes[0]),
               (*helpers,*probes))
    expected = {"diagonal":(1,1,1,1), "deny-e":(0,0,1,1), "deny-f":(1,1,0,1), "repair":(0,0,0,0)}
    for j, header in enumerate(streams):
        path = directory/f"prefix-{j}.drat"
        lines = "".join(" ".join(map(str,(*row,0)))+"\n" for row in header)
        path.write_bytes(lines.encode("ascii")+suffix)
        for label,(cnf,normalized) in signed.items():
            if checkers:
                result, log = stock(checkers/"drat-trim",cnf,path,("-f","-U","-I"))
                assert result == bool(expected[label][j]), (label,j,log[-12:])
                if label in ("deny-e","deny-f") and not result:
                    assert any("failed at proof line 1 " in line for line in log)
                if j == 0:
                    result,_ = stock(checkers/"drat-trim",normalized,path,("-f","-U","-I"))
                    assert result == (label != "repair")
    # Measure every private witness for each essential top-level rectangle.
    all_missing = (1 << (side*side))-1
    for sites,rect in rectangle_sets:
        graph = co_graph(side,all_missing ^ rect)
        word = host.lift({v+1 for v in sites})
        word.extend(bytes(3*len(graph)))
        for section in (host.clauses,host.printed_permissions(graph)):
            assert all(any(bool(word[abs(x)]) == (x>0) for x in row) for row in section)
    print("eligible top-level rectangles, complete positive literal evaluations",
          len(rectangle_sets),len(rectangle_sets)*obj.original_count,flush=True)
    print("same raw words of instructions; one probe, both orders, common helper-first order",expected,flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--checker-dir",type=Path,default=os.getenv("PNP_RUP_CHECKER"))
    args = parser.parse_args()
    circuit_tests()
    with TemporaryDirectory() as folder:
        full_tests(Path(folder),args.checker_dir)
    print("external checkers",args.checker_dir or "not requested")
