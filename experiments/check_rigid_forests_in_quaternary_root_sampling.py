"""Check supported signed-permutation forests, degree-three root tests and literal inputs."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_return_support_on_two_quaternary_cycles import signed_connection_rows
from check_root_support_on_mixed_quaternary_additions import conserved_rows, permutation_matrix
from check_sampling_closed_quaternary_additions import cycle_matching
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from return_support_on_two_quaternary_cycles import crossed_weight
from rigid_forests_in_quaternary_root_sampling import RigidForest, RigidForestRootLaw
from root_support_on_mixed_quaternary_additions import DIGITS, point, quotient, suppress_regions


def finite():
    plus = permutation_matrix((0,1,2,3))
    minus = permutation_matrix((0,3,2,1))
    joint = tuple(tuple((3*a+b)/4 for a, b in zip(pa, pb)) for pa, pb in zip(plus, minus))
    frames = (plus, minus, joint, permutation_matrix((0,2,1,3)))
    checks = Counter()
    for a, b, shift in product(frames, frames, DIGITS):
        edges = {(0,1):a, (1,2):b, (0,2):plus}
        charges = {0:point(shift), 1:point(0), 2:point(0)}
        cert = RigidForest(charges, edges)
        weights = Counter({(shift,0,0): F(1)})
        for (u,v), matrix in edges.items():
            new = Counter()
            for z, w in weights.items():
                for i, j in product(DIGITS, repeat=2):
                    if not matrix[i][j]:
                        continue
                    y = list(z)
                    y[u], y[v] = (y[u]+i) % 4, (y[v]+j) % 4
                    new[tuple(y)] += w*matrix[i][j]/4
            weights = new
        probability = 16*weights[0,0,0]
        assert bool(probability) == cert.feasible()
        assert not probability or probability >= cert.lower
        checks["feasible" if probability else "infeasible"] += 1
    return dict(checks)


def polynomial():
    p = permutation_matrix((0,1,2,3))
    m = permutation_matrix((0,3,2,1))
    flip = permutation_matrix((1,2,3,0))
    frames = [tuple(tuple((x+y)/2 for x, y in zip(a,b)) for a,b in zip(p,s))
              for s in (m, flip)]
    edges = {(0,1):frames[0], (1,2):frames[1], (2,3):frames[0], (3,4):frames[1],
             (0,3):permutation_matrix((0,2,1,3)), (1,4):p}
    charges = {i:point(i%4) for i in range(5)}
    forest = RigidForest(charges, edges)
    assert len(forest.roots) == 1
    rng = Random(81821)
    active = [i for i, x in enumerate(forest.variables) if len(x) > 1]
    for _ in range(240):
        values = [rng.choice(xs) for xs in forest.variables]
        chosen = rng.sample(active, 4)
        other = [rng.choice([x for x in forest.variables[i] if x != values[i]]) for i in chosen]
        parity = 0
        for sel in range(16):
            candidate = values.copy()
            for j, i in enumerate(chosen):
                if sel >> j & 1:
                    candidate[i] = other[j]
            parity ^= forest.passes(candidate)
        assert not parity
    return 240*16


def torus(side, rng):
    base = [(i*side+j, ((i+di)%side)*side+(j+dj)%side)
            for i,j in product(range(side), repeat=2) for di,dj in ((1,0),(0,1))]
    swap = (0,2,1,3)
    back = tuple(swap[-x % 4] for x in DIGITS)
    negback = tuple(-y % 4 for y in back)
    edges, frames = [], []
    site = side**2
    for u, v in base:
        l, a, p, q, b, r = range(site, site+6)
        edges.extend(((u,l),(l,a),(a,p),(p,b),(a,q),(q,b),(b,r),(r,v)))
        frames.extend((swap,back,swap,back,swap,negback,swap,back))
        site += 6
    return signed_connection_rows(edges, frames, rng)


def literal():
    rng = Random(331004)
    rows = torus(3, rng)
    sampler = RigidForestRootLaw(rows)
    _, matrices = suppress_regions(*quotient(sampler.law))
    assert len(sampler.forest.roots) == 1 and len(matrices) == 18
    assert all(not crossed_weight(p) and sum(bool(x) for a in p for x in a) == 8
               for p in matrices.values())
    assert sampler.forest.feasible()
    assert not loss(literal_masks(rows), sampler.bounded_draw(8, rng))
    for shift in (0,1):
        c = RigidForestRootLaw(conserved_rows(cycle_matching(4),shift))
        assert c.forest.feasible() == (shift == 0)
        assert (c.bounded_draw(4, rng) is not None) == (shift == 0)
    return len(rows), len(sampler.forest.roots), sampler.lower


if __name__ == "__main__":
    print("support feasibility and original root lower bounds", finite(), flush=True)
    print("four-block differences of the one-root indicator", polynomial(), flush=True)
    print("literal torus clauses, rigid components and root lower bound", literal(), flush=True)
