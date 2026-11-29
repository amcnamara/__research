"""Rectangular balance, original chord seed counts and recovered named witnesses."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from random import Random

from check_root_support_on_mixed_quaternary_additions import permutation_matrix
from check_sampling_closed_quaternary_additions import cycle_matching, make_rows
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from root_support_on_mixed_quaternary_additions import DIGITS, point
from uniform_frontiers_for_quaternary_root_trials import BipolarRootLaw, ear_order, edge_step, root_on_order


def rectangular():
    permutations4 = tuple(permutation_matrix(p) for p in permutations(DIGITS))
    tested = 0
    for f,g in product(permutations4,repeat=2):
        matrix = tuple(tuple((a+3*b)/4 for a,b in zip(x,y)) for x,y in zip(f,g))
        for n, dest in ((1,None),(2,None),(2,1)):
            uniform = {x:F(1,4**n) for x in product(DIGITS,repeat=n)}
            for pivot in (False,True):
                output = edge_step(uniform,matrix,0,dest,pivot=pivot)
                count = 4**(n+(dest is None)-pivot)
                assert len(output)==count and set(output.values()) == {F(1,count)}
                tested += 1
    return tested


def direct(charges,edges,root):
    sites = tuple(charges)
    weights = {tuple(0 for _ in sites):F(1)}
    variables = [[((v,), (i,),p) for i,p in enumerate(charges[v]) if p] for v in sites]
    for (u,v),mat in edges.items():
        variables.append([((u,v),(a,b),mat[a][b]/4) for a,b in product(DIGITS,repeat=2) if mat[a][b]])
    for choices in variables:
        new = defaultdict(F)
        for z,mass in weights.items():
            for used,values,p in choices:
                y = list(z)
                for v,x in zip(used,values):
                    k = sites.index(v)
                    y[k] = (y[k]+x) % 4
                new[tuple(y)] += mass*p
        weights = new
    return tuple(4**(len(sites)-1)*weights.get(tuple(x if v==root else 0 for v in sites),0) for x in DIGITS)


def syndrome_controls():
    rng = Random(8124)
    frames = tuple(permutation_matrix(f) for f in permutations(DIGITS))
    checked = 0
    for shape in ([(0,1)],[(0,1),(0,2),(1,2)],cycle_matching(4)):
        for _ in range(10):
            charges = {v:point(rng.randrange(4)) for e in shape for v in e}
            edges = {}
            for u,v in shape:
                f,g=rng.choices(frames,k=2)
                edges[min(u,v),max(u,v)] = tuple(tuple((a+3*b)/4 for a,b in zip(x,y)) for x,y in zip(f,g))
            for order in (ear_order(charges,edges),tuple(reversed(ear_order(charges,edges)))):
                residual,width,minimum = root_on_order(charges,edges,order)
                assert residual == direct(charges,edges,order[-1])
                assert min(x for x in residual if x) >= minimum**(3*4**(width-1))
                checked += len(residual)
    return checked


def printed():
    rng = Random(616615)
    tested = []
    for n in (4,8,16):
        edges = cycle_matching(n)
        rows = make_rows(edges,set(range(len(edges))),rng,general=True)
        cert = BipolarRootLaw(rows)
        if n<=8:
            hits = sum(cert.law.tree_trial(d) is not None for d in product(DIGITS,repeat=len(cert.law.chords)))
            assert cert.residual[0] == F(hits,4**len(cert.law.chords))
        for _ in range(4):
            assert not loss(literal_masks(rows),cert.draw(rng))
        tested.append((n,len(rows),cert.width,cert.residual[0]))
    return tested


def long_strips():
    rng = Random(91273)
    frames = tuple(permutation_matrix(f) for f in permutations(DIGITS))
    tested = []
    for length in (8,32,128):
        charges = {v:point(rng.randrange(4)) for v in range(2*length)}
        edges = {(2*i,2*i+1):rng.choice(frames) for i in range(length)}
        for v in range(2*length-2):
            f,g = rng.choices(frames,k=2)
            edges[v,v+2] = tuple(tuple((a+b)/2 for a,b in zip(x,y)) for x,y in zip(f,g))
        roots,width,beta = root_on_order(charges,edges,range(2*length))
        assert width==2 and min(x for x in roots if x) >= beta**12
        tested.append((length,width,beta,max(x.denominator.bit_length() for x in roots)))
    return tested


if __name__ == "__main__":
    print("Exact rectangular uniform laws:",rectangular(),flush=True)
    print("Independent normalized syndrome cells:",syndrome_controls(),flush=True)
    print("Stochastic strip lengths, widths, step floors and denominator bits:",long_strips())
    print("Printed packet counts, clauses, widths, acceptance:",printed())
