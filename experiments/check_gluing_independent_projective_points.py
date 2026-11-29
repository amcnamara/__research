"""Trace literal shared ports, exact partitions and complete microscopic draws after projective gluing."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_reprinting_ordinary_loss_at_binary_rank import profile
from check_sat_loss_at_five_row_junctions import print_native
from check_winding_at_signed_five_row_junctions import conditional_atom
from gluing_independent_points_of_projective_quartets import IndependentPointAssembly, print_named_blocks
from projective_line_native_profiles import ProjectiveLines
from winding_at_signed_five_row_junctions import COLD, thermal_table


def tetrahedron(points=(1,2,4)):
    g = ProjectiveLines(3)
    edges = list(combinations(range(4),2))
    local, signs = [], []
    for i in range(4):
        ports = [j+1 for j,e in enumerate(edges) if i in e]
        signing = g.syndrome(3*i) ^ (1 << i)
        local.append((dict(zip(points,ports)),signing))
        signs.append(signing)
    return print_named_blocks(3,local), signs


def checked_port_sums():
    rng = Random(128)
    (raw, charts), signs = tetrahedron()
    rows = [tuple(rng.sample(row,3)) for row in raw]
    rng.shuffle(rows)
    g = ProjectiveLines(3)
    counts = 0
    for dec in (False,True):
        for t in (Q(1,3),COLD):
            hs = thermal_table(dec,t)
            local_tables = []
            for signing in signs:
                table = [Q(0)]*8
                scope_rows = g.raw_rows(signing)
                for x in range(1<<7):
                    colors = profile(scope_rows,x)
                    port = (x & 3) | ((x >> 1) & 4)
                    table[port] += prod(h**e for h,e in zip(hs,colors))
                    counts += 1
                assert len(set(table)) == 1
                local_tables.append(table)
            model = IndependentPointAssembly(rows,dec,t)
            assert model.shared == set(range(1,7)) and len(model.models) == 4
            total = sum(prod(table[sum((q>>(charts[j][p]-1)&1) << i for i,p in enumerate((1,2,4)))]
                             for j,table in enumerate(local_tables)) for q in range(64))
            expected = (1 << (len(rows)+1))*total
            assert model.relative_partition(Q(1,100)) == expected
            fixed = IndependentPointAssembly(rows,dec,t,pins={1:1,3:0,6:1})
            assert fixed.relative_partition(Q(1,100)) == expected/8
            minimal = fixed.minimum_word()
            _,_,blocks = print_native(rows,dec)
            assert direct_loss(rows,minimal) == sum(direct_loss(b,minimal) for b in blocks) == 4
            for _ in range(2):
                full = fixed.sample_exact(rng)
                sources = {v:full[v] for law in fixed.models for v in law.names[1:]}
                assert all(full[a] == v for a,v in fixed.pins.items())
                if t == Q(1,3):
                    conditional_atom(rows,sources,full,dec,t)
                else:
                    assert sum(direct_loss(b,full) for b in blocks) >= direct_loss(rows,full)
    return counts,len(rows),8


def large_shared_rank():
    rng = Random(7791)
    s = 7
    g = ProjectiveLines(s)
    ports = {1 << i: i+1 for i in range(s)}
    first = g.syndrome(rng.getrandbits(g.points)) ^ ((1 << 31)-1)
    second = g.syndrome(rng.getrandbits(g.points)) ^ (1 << 16)
    rows,_ = print_named_blocks(s,((ports,first),(ports,second)))
    permuted = list(rows)
    rng.shuffle(permuted)
    model = IndependentPointAssembly(permuted,True,pins={1:0,3:1,6:0})
    assert model.shared == set(ports.values())
    full = model.sample_exact(rng)
    minimum = model.minimum_word()
    assert direct_loss(rows,minimum) == 32 and direct_loss(rows,full) >= 32
    assert all(full[i] == b for i,b in model.pins.items())
    assert set(full) == set(minimum) and len(full) == 2*g.points-7+1+13*len(rows)
    return len(rows),len(full),32


def negative_inputs():
    (rows,_),_ = tetrahedron((1,2,3))
    for modified in (rows, rows[:-1]):
        try:
            IndependentPointAssembly(modified)
        except ValueError:
            pass
        else:
            raise AssertionError("a dependent port line or incomplete print passed")
    return 2


if __name__ == "__main__":
    print("literal projected weights, connected rows, pinned complete draws",checked_port_sums(),flush=True)
    print("seven shared independent ports, complete microscopic sites, minimum",large_shared_rank(),flush=True)
    print("rejected dependent and damaged assemblies", negative_inputs(),flush=True)
