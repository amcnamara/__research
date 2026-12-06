"""Measure signed forbidden events before and after an actual compensated rotation."""

from itertools import product
from random import Random

import networkx as nx

from check_all_linear_actions_on_the_received_prism_planes import all_maps, ambient_coordinates, fixed_free
from check_unmarked_cubic_flows_on_numbered_sat import ForkFormula, read_domains, scrambled_edges
from local_linear_actions_on_binary_plane_configurations import fit, parity


def pullback(value, action):
    return parity(value & action[0]) | (parity(value & action[1]) << 1)


def characters(planes):
    coordinates, _ = ambient_coordinates(planes)
    return [tuple(parity(x & coordinates[a]) | (parity(x & coordinates[b]) << 1) for a,b,_ in planes)
            for x in range(len(coordinates))]


def flags(word, marks):
    return tuple(w == m for w, m in zip(word, marks, strict=True))


def check_debits(words, rotation, marks):
    target = tuple(m ^ pullback(m, t) for m, t in zip(marks, rotation, strict=True))
    compensators = set()
    least = len(marks)
    for w in words:
        delta = tuple(a ^ pullback(a,t) for a,t in zip(w,rotation,strict=True))
        compensators.add(delta)
        missed = tuple(a != b for a,b in zip(delta,target,strict=True))
        assert missed == tuple(a != b for a,b in zip(w,marks,strict=True))
        least = min(least, sum(missed))
    assert compensators == set(words)
    return least


def small_signed_control():
    planes = [(1,2,3), (4,8,12), (5,10,15)]
    words = characters(planes)
    maps, _ = all_maps(planes)
    rotations = [m for m in maps if fixed_free(m)]
    tested = 0
    for marks in product(range(4), repeat=3):
        for rotation in rotations:
            optimal = check_debits(words, rotation, marks)
            assert optimal == int(marks not in words)
            tested += len(words)
    hostile = (0,0,1)
    units = [m for m in maps if all(a and b and a != b for a,b in m)]
    fixed = [m for m in units if all(pullback(a,t) == a for a,t in zip(hostile,m,strict=True))]
    assert len(fixed) == 2 and not any(fixed_free(m) for m in fixed)
    return tested


def received_prism():
    n, rows, _, _, _ = scrambled_edges(nx.circular_ladder_graph(3), 7)
    names, fixed, equations, holes = read_domains(ForkFormula(tuple(range(1,n+1)),rows))
    planes = tuple(tuple(sorted(h)) for h in holes)
    marks = tuple(h[a] | (h[b] << 1) for (a,b,_),h in zip(planes,holes,strict=True))
    words = characters(planes)
    assert marks in words and len(words) == 256
    legal = set(w for w in words if not any(flags(w,marks)))
    assert len(legal) == 6
    for w in legal:
        measured = [(p[j], (v >> j)&1) for p,v in zip(planes,w,strict=True) for j in (0,1)]
        extended = fit([*equations,*measured])
        physical = {v: fixed.get(abs(i), (extended >> abs(i)) & 1) ^ (i < 0) for v,i in names.items()}
        assert len(physical) == n and all(any(physical[abs(lit)] == (lit > 0) for lit in row) for row in rows)

    maps, _ = all_maps(planes)
    units = [m for m in maps if all(a and b and a != b for a,b in m)]
    unshifted = []
    fixed = 0
    for m in units:
        permuted_marks = tuple(pullback(a,t) for a,t in zip(marks,m,strict=True))
        delta = tuple(a ^ b for a,b in zip(marks,permuted_marks,strict=True))
        fixed += int(permuted_marks == marks)
        failures = 0
        for w in words:
            transformed = tuple(pullback(a,t) for a,t in zip(w,m,strict=True))
            after = tuple(d ^ a for d,a in zip(delta,transformed,strict=True))
            assert flags(after,marks) == flags(w,marks)
            failures += int(w in legal and transformed not in legal)
        if fixed_free(m):
            unshifted.append(failures)
    rng = Random(360633)
    charges = []
    for j in range(24):
        random_marks = marks if j == 0 else tuple(rng.randrange(4) for _ in planes)
        for rotation in (m for m in units if fixed_free(m)):
            charges.append(check_debits(words, rotation, random_marks))
    print("raw marked stabilizer", fixed, "unshifted rotations lose", unshifted,
          "of six complete feasible characters; distances", sorted(set(charges)))
    assert fixed == 1 and unshifted == [6,6] and charges[:2] == [0,0]
    return len(words)*len(units), len(charges)*len(words), len(legal)*len(rows)


if __name__ == "__main__":
    print("three-plane signed marks and compensation checks", small_signed_control())
    print("prism whole marked event vectors, translation budgets and literal clauses", received_prism())
