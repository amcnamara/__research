"""Enumerate safe exchanges, contract physical cap counts and test coherent exterior samples."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import asin, pi, sqrt

import networkx as nx
import numpy as np

from adaptive_caps_for_opposite_four_cycle_precolors import RayClosure, tolerance
from check_adaptive_caps_for_opposite_four_cycle_precolors import native
from check_four_cycle_precolorings_with_constant_permission_pins import vertex_extensions
from check_one_unpinned_count_for_a_four_cycle_precoloring import (
    PRECOLORS, contract, precision_pair, profile)
from four_cycle_precolorings_with_constant_permission_pins import PrecoloringCompletion, pattern
from four_terminals_for_pinned_plane_matchings import edge
from planar_four_terminal_coloring_relations import ACTIVE, primitives
from three_pins_and_boundary_samples_on_four_cycle_precolors import (
    PIN_RAYS, exterior_tv, pin_coefficients, second_disk, second_pair_counts, total)


def literal_exchanges():
    stats = Counter()
    families = set()
    for piece in primitives().values():
        first_leaf = max(piece.graph)+1
        outer = [edge(v,first_leaf+i) for i,v in enumerate(piece.ports)]
        order = piece.edges+outer
        for size in range(4):
            for pins in combinations(piece.edges,size):
                allowed = piece.selector(pins)
                states = {inside+word for m,rows in piece.rows.items() if not m&~allowed
                          for word,inside in rows}
                g = [0]*4
                links = Counter()
                for state in states:
                    inside = dict(zip(order,state,strict=True))
                    word = state[-4:]
                    g[ACTIVE.index(pattern(word))] += 1
                    if len(set(word))!=1:
                        continue
                    shade = word[0]
                    alternatives = (0,1) if shade==2 else (1-shade,)
                    targets = []
                    for other in alternatives:
                        paths = nx.Graph(e for e,k in inside.items() if k in (shade,other))
                        for component in nx.connected_components(paths):
                            ends = [v-first_leaf for v in component if v>=first_leaf]
                            if not ends:
                                continue
                            assert len(ends)==2 and (ends[0]-ends[1])%2==1
                            changed = tuple((other if k==shade else shade)
                                            if e[0] in component and k in (shade,other) else k
                                            for e,k in zip(order,state,strict=True))
                            if changed in states:
                                targets.append(changed)
                    if shade==2:
                        assert targets
                        targets = targets[:1]
                    else:
                        assert len(set(targets))==2
                    for target in targets:
                        assert pattern(target[-4:]) in (ACTIVE[1],ACTIVE[3])
                        links[target] += 1
                        stats["literal safe path swaps"] += 1
                assert all(mult<=(1 if 2 in s[-4:] else 2) for s,mult in links.items())
                assert g[0]<=g[1]+g[3]
                families.add(tuple(g))
                stats["explicit pin lists"] += 1
                stats["named exterior colorings"] += len(states)
    print("three-pin boundary exchanges",dict(stats),"distinct observed profiles",len(families))
    return families


def arithmetic(families):
    stats = Counter()
    for a,b,c,d in product(range(8),repeat=4):
        if a<=b+d:
            families.add((a,b,c,d))
    for n in (0,1,2,3,4,6,13,33):
        k = 1<<n
        p,q = second_pair_counts(n)
        lo = Fraction(4*k*k-3*k+3,4*k*k+2*k+2)
        hi = Fraction(4*k+5,4*k-2)
        largest_event = Fraction(4,4*k+5) if k>=4 else Fraction(q[0],q[0]+min(q[1],q[3]))
        values = []
        events = []
        for g in families:
            coeff = pin_coefficients(g)
            assert min(coeff.values())>=0
            assert tuple(sum(coeff[r]*PIN_RAYS[r][i] for r in coeff) for i in range(4))==g
            t0,t1 = total(p,g),total(q,g)
            assert tolerance(t0,t1)<=Fraction(7,8*k+3)
            if t0:
                values.append(Fraction(t1,t0))
                events.append(Fraction(q[0]*g[0],t1))
                assert exterior_tv(p,q,g)<=Fraction(4,k)
                stats["exterior laws"] += 1
            else:
                assert not t1
        assert (min(values),max(values),max(events))==(lo,hi,largest_event)
        assert tolerance(hi,1)==Fraction(7,8*k+3)
    print("cap cone, extremizers and full-law bounds",dict(stats))


def actual_counts():
    stats = Counter()
    for n in (0,1,2,4,9):
        for yes,(seed,p) in enumerate(zip(precision_pair(0),second_pair_counts(n),strict=True)):
            src = second_disk(seed,n)
            assert len(src.triangles)==16+12*n and len(src.vertices)==11+6*n
            assert len(set(map(frozenset,src.edges)))==len(src.edges)
            if n<=1:
                assert profile(src)==p
                stats["full primal profiles"] += 1
            for i,pre in enumerate(PRECOLORS):
                cap = PrecoloringCompletion(src,pre)
                assert len(cap.pins)==(4 if i==0 else 3)
                z,_ = contract(cap.graph,cap.pins)
                assert z==2*p[i]
                stats["physical cap contractions"] += 1
                if n==1 and p[i]:
                    vertex = next(vertex_extensions(src,pre))
                    color = cap.lift(vertex,0)
                    assert cap.decode(color)[0]==vertex
                    _,rows = native(cap,color)
                    stats["perfect native rows"] += rows
            for r in ("AB","AD"):
                cap = RayClosure(src,r,(0,1))
                z,_ = contract(cap.graph,cap.pins)
                assert z==8*total(p,PIN_RAYS[r])
                stats["physical cap contractions"] += 1
                if n<=1:
                    precolor = (0,1,0,2) if r=="AB" else (0,1,3,1)
                    _,rows = native(cap,cap.coloring(next(vertex_extensions(src,precolor))))
                    stats["perfect native rows"] += rows
    print("original cubic graphs and source counts",dict(stats))


def coherent():
    # These are the full exterior colorings of the two marked diamonds.
    # Each carries its wire color and its ordering of the two other colors.
    states = list(product(range(2),repeat=4))
    marked = np.array([False]+[a==b for a,b,_,_ in states])
    vacuum = np.eye(17)[0]
    phase = np.diag(np.where(marked,-1.,1.))
    mirror = 2*np.outer(vacuum,vacuum)-np.eye(17)
    amplitudes = 0
    for n in range(2,13):
        k = 1<<n
        sources = second_pair_counts(n)
        lifts = []
        for p in sources:
            weight = np.array([0.]+[p[0] if a==b else p[1] for a,b,_,_ in states])
            v = np.sqrt(weight/sum(weight))
            w = (vacuum-v)/sqrt(2)
            unitary = np.eye(17)-2*np.outer(w,w)
            assert np.allclose(unitary@vacuum,v) and np.allclose(unitary@unitary,np.eye(17))
            lifts.append((unitary,v))
        (u,v),(s,w) = lifts
        assert np.linalg.norm(u-s,ord=2)<=2*sqrt(2)*np.linalg.norm(v-w)+1e-13
        power = Fraction(4,4*k+5)
        assert np.isclose(np.sum(w[marked]**2),float(power))
        assert np.isclose(sum(abs(v*v-w*w))/2,float(power))
        angle = asin(sqrt(float(power)))
        turns = int(pi/(4*angle))
        for matrix,initial in lifts:
            state = initial.copy()
            for _ in range(turns):
                state = matrix@mirror@matrix@phase@state
            success = sum(state[marked]**2)
            if matrix is u:
                assert success<1e-13
            else:
                assert success>=1-float(power)-1e-12
            amplitudes += len(state)*(turns+1)
    print("canonical coherent conditional exterior",len(states),"named diamond states",amplitudes,"amplitude entries")


if __name__=="__main__":
    arithmetic(literal_exchanges())
    actual_counts()
    coherent()
