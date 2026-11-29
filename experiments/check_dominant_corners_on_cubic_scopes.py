"""Direct source weights, cold conditional draws, and the extensive fixed-role torus."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_degree_matching_for_three_junction_paths import native_profile, packet, torus_scopes
from check_paired_winding_at_native_junctions import ratio_floor
from check_sat_loss_at_five_row_junctions import print_native
from paired_winding_at_native_junctions import as_index
from sampling_dominant_corners_on_cubic_scopes import DominantCornerGas
from winding_at_signed_five_row_junctions import BITS


def connected_parts(ports, remaining):
    remaining = set(remaining)
    while remaining:
        found = {remaining.pop()}
        fringe = found.copy()
        while fringe:
            neighbors = set().union(*(ports[v] for v in fringe))
            fringe = remaining & neighbors
            remaining.difference_update(fringe)
            found.update(fringe)
        yield frozenset(found)


def small_weights(rng):
    scopes = ((1,2,3),(3,4,5),(5,6,7))
    results = []
    for dec, far in product(BITS, repeat=2):
        rows = [r for s,j in zip(scopes,(-2,0,1)) for r in packet(s,j,far)]
        rows = [tuple(-v if abs(v) in (2,5) else v for v in r) for r in rows]
        law = DominantCornerGas(rows, dec, pins={2:1})
        expected = {v:int(v in (2,5)) for s in scopes for v in s}
        assert law.reference == expected
        base = prod(law.signatures[s][as_index(expected[v] for v in s)] for s in scopes)
        total = F(0)
        for mask in range(1 << len(law.sites)):
            defect = {i for i in range(len(law.sites)) if mask & (1 << i)}
            flipped = {law.sites[i] for i in defect}
            word = {v:x ^ (v in flipped) for v,x in expected.items()}
            true = prod(law.signatures[s][as_index(word[v] for v in s)] for s in scopes)
            parts = list(connected_parts(law.ports, defect))
            weight = prod((law.activity(c) for c in parts), start=F(1))
            assert weight == F(true,base)
            assert all(law.activity(c) <= F(1,1 << (150*len(c))) for c in parts)
            total += true
        if far and not dec:
            lower,upper = law.partition_interval(F(1, 1 << 95))
            absolute = total*law.full_scale()
            assert lower <= absolute <= upper <= lower*(1+F(1,1 << 95))
        draw = law.sample_exact(rng)
        assert draw[2] == 1 and (32*direct_loss(rows,draw) < 3*len(rows)) == (not far)
        results.append((dec,far,len(law.sites),len(draw)))
    bad = packet(scopes[0],1,True) + [tuple(-a if abs(a)==3 else a for a in r)
                                      for r in packet(scopes[1],0,True)]
    for data in (bad, [(1,2,3)]):
        try:
            DominantCornerGas(data)
        except ValueError:
            pass
        else:
            raise AssertionError("incompatible or nonunique preferred corners passed")
    return results


def extensive_torus(rng):
    side = 6
    scopes = torus_scopes(side)
    names = {v for s in scopes.values() for v in s}
    results = []
    for dec,far in ((0,False),(1,True)):
        rows = [r for (role,i,j),scope in scopes.items()
                for r in packet(scope, 0 if role == 'C' else 1 if role == 'S' and i%2==0 else -2, far)]
        switched = {v for v in names if rng.randrange(2)}
        signed = [tuple(-v if abs(v) in switched else v for v in rng.sample(r,3))
                  for r in rng.sample(rows,len(rows))]
        law = DominantCornerGas(signed, dec)
        assert len(law.sites) == 162 and max(map(len,law.ports)) == 4
        assert all(b == (v in switched) for v,b in law.reference.items())
        draw = law.sample_exact(rng)
        loss = direct_loss(signed,draw)
        assert (32*loss < 3*len(rows)) == (not far)
        assert len(draw) == len(names)+1+(10+3*dec)*len(rows)
        _, last, blocks = print_native(signed, dec)
        printed_loss = sum(direct_loss(block, draw) for block in blocks)
        assert last == len(draw) and printed_loss >= loss
        results.append((dec, far, len(rows), len(draw), loss, printed_loss))
    return results


if __name__ == '__main__':
    rng = Random(91911)
    floors = []
    for d,g,j in product(BITS,(1,9),(-2,-1,0,1)):
        table = native_profile(d,g,j)
        floors.append(ratio_floor(max(table[1:]),table[0]))
    assert max(floors) == -521
    print("sixteen nonpreferred corner log-ratio floors", floors, flush=True)
    print("fully scored at six free source bits on every printer/promise", small_weights(rng), flush=True)
    print("shuffled extensive-defect full draws", extensive_torus(rng), flush=True)
