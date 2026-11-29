"""Check the original bounds, log clusters, block corrections and literal grid completions."""

from fractions import Fraction as F
from itertools import combinations,product
from math import factorial,prod
from random import Random
from types import SimpleNamespace
from unittest.mock import patch

from check_affine_physical_xor_path import literal_weight
from check_fractional_matching_orientations import physical_fixture,literal_masses_for_words
from check_physical_gate_graph import body_fixture
from known_order_frustrated_grid_sampler import (
    PhysicalGridCells,cell_syndrome_map,from_grid_cell_clauses,horizon,original_cell_bounds,
    residual_weights)
from relative_readouts_on_frustrated_grids import TiledGrid


def certificates():
    h,mixed,span = original_cell_bounds()
    assert h.bit_length() == 1928 and mixed < F(1,1 << 1800) and span < 2624
    assert F(4096-4)*F(2,3) > 2624
    compared = 0
    for rows,cols in ((2,2),(2,4),(4,4),(4,6)):
        k = rows*cols//4
        for sign in (0,(1<<k)-1, (1<<k)//3):
            grid = TiledGrid(rows,cols,[(sign >> i) & 1 for i in range(k)],h)
            for cell in grid.cells:
                used = sum(2*grid.sizes[v] for v in cell)
                adjacent = sum((a in cell) != (b in cell) for a,b,_ in grid.cut.edges)
                assert used <= 40*h+40 and adjacent <= 8
                compared += 1
    return h.bit_length(),compared


def truncated_clusters():
    # Independently expand log of a three-site path gas with a size marker,
    # and reconstruct every coefficient through degree four from incompatible lists.
    vertices = range(3)
    candidates = [(0,),(1,),(2,),(0,1),(1,2),(0,1,2)]
    checks = 0
    rate = [F(1,256),F(1,512),F(1,1024)]
    zeta = sum(rate)
    def touch(a,b):
        return any(abs(u-v)<=1 for u in a for v in b)
    for setting in product(range(2),repeat=3):
        weight = {c:prod(rate[v] for v in c)/(1+sum(setting[v] for v in c)) for c in candidates}
        z = [F(0)]*5
        for subset in range(1 << len(candidates)):
            cs = [c for i,c in enumerate(candidates) if subset & (1<<i)]
            if all(not touch(a,b) for a,b in combinations(cs,2)):
                z[sum(map(len,cs))] += prod(weight[c] for c in cs)
        log = [F(0)]*5
        for d in range(1,5):
            log[d] = z[d]-sum((j*log[j]*z[d-j] for j in range(1,d)),F(0))/d
        connected = [F(0)]*5
        rooted = [F(0)]*3
        for length in range(1,5):
            for cs in product(candidates,repeat=length):
                size = sum(map(len,cs))
                if size > 4:
                    continue
                edges = [(i,j) for i,j in combinations(range(length),2) if touch(cs[i],cs[j])]
                coefficient = 0
                for mask in range(1 << len(edges)):
                    seen = {0}
                    for _ in range(length-1):
                        for p,(i,j) in enumerate(edges):
                            if mask & (1<<p) and (i in seen or j in seen):
                                seen.update((i,j))
                    if len(seen) == length:
                        coefficient += (-1)**mask.bit_count()
                term = F(coefficient,factorial(length))*prod(weight[c] for c in cs)
                connected[size] += term
                if size >= 2:
                    for v in vertices:
                        if any(v in c for c in cs):
                            rooted[v] += size*abs(term)
        assert connected == log
        assert all(bound <= F(1024,7)*zeta*rate[v] for v,bound in enumerate(rooted))
        checks += 7
    return checks


def independent_update(masses,law):
    cells = (len(law).bit_length()-1)//4
    new = [F(0)]*len(law)
    for i in range(cells):
        mask = 15 << (4*i)
        for w in range(len(law)):
            if w & mask:
                continue
            states = [w | (b << (4*i)) for b in range(16)]
            flow = sum(law[v] for v in states)/(cells*sum(masses[v] for v in states))
            for v in states:
                new[v] += masses[v]*flow
    return new


def table_tests():
    rng = Random(927)
    count = comparisons = 0
    for cells in (1,2):
        for trial in range(3):
            left = [rng.randrange(20,41) for _ in range(16)]
            right = [rng.randrange(20,41) for _ in range(16)]
            masses = [left[w&15]*right[(w>>4)&15]*(31+int((w^(w>>4))%5==trial))
                      for w in range(16**cells)]
            law = [F(1,len(masses)) for _ in masses]
            for steps in range(1,7):
                law = independent_update(masses,law)
                if steps < 3:
                    continue
                inverse = 4
                want = [inverse*F(w,sum(masses))-(inverse-1)*p for w,p in zip(masses,law)]
                if min(want) < 0:
                    continue
                result = residual_weights(masses,steps,2)
                assert [F(w,sum(result)) for w in result] == want
                assert all(F(3,4)*p+F(q,4)==F(w,sum(masses))
                           for p,q,w in zip(law,want,masses))
                count += len(want)
            if cells == 2:
                for a,b in combinations(range(16),2):
                    p = [masses[x|(a<<4)] for x in range(16)]
                    q = [masses[x|(b<<4)] for x in range(16)]
                    tv = sum(abs(F(v,sum(p))-F(w,sum(q))) for v,w in zip(p,q))/2
                    drift = max(F(v*qq,w*pp) for v,w in zip(p,q) for pp,qq in zip(p,q))-1
                    assert tv <= drift
                    comparisons += 1
    assert horizon(2,5) > 2*4096
    return count,comparisons


def both_return_branches():
    # On uniform masses the uniform start is stationary already at the first step.
    # Force each branch through the public entry, pinning the middle of three cells.
    class BranchRandom(Random):
        def __init__(self,rare):
            super().__init__(927)
            self.rare = rare
        def getrandbits(self,width):
            if self.rare is not None and width == 56:
                coin_value = 0 if self.rare else 1
                self.rare = None
                return coin_value
            return super().getrandbits(width)

    for rare in (False,True):
        evaluations,updates = [],[]
        def individual(word):
            evaluations.append(word)
            return SimpleNamespace(exact_count=lambda:7)
        def update(base,site):
            updates.append((base,site))
            return lambda rng:base | rng.randrange(16) << (4*site)
        model = SimpleNamespace(cells=3,booleans=8,individual=individual,update=update,
                                connector_repetition=1,cell_shape=None)
        rng = BranchRandom(rare)
        with patch("known_order_frustrated_grid_sampler.horizon",return_value=3):
            result = PhysicalGridCells.draw_word(model,rng,{1:11})
        assert rng.rare is None and ((result>>4)&15)==11
        if rare:
            assert evaluations == [x | (11<<4) | (y<<8) for y in range(16) for x in range(16)]
            assert not updates
        else:
            assert not evaluations and len(updates)==3
            assert all(((base>>4)&15)==11 and site in (0,2) for base,site in updates)
    return 256,3


def matched_geometry():
    rng = Random(67196)
    tests = 0
    for rows,cols in ((2,2),(2,4),(4,4)):
        k = rows*cols//4
        grid = TiledGrid(rows,cols,[i%2 for i in range(k)],2)
        first,_,last = grid.layers
        corners = [tuple(grid.start[v] for v in vs) for vs in grid.cells]
        for twisted in (False,True):
            # Reverse selected corner offsets to check recovery from arbitrarily chosen rails.
            chosen = [tuple(v ^ (twisted and j%2) for j,v in enumerate(c)) for c in corners]
            mapping = cell_syndrome_map(grid.width,first,last,chosen)
            for _ in range(14):
                x = rng.getrandbits(4*k)
                raw = [((x >> j)&1)^d for j,d in mapping]
                assert all(raw[a]^raw[b] for (a,b),_ in first+last)
                assert all(raw[v] == ((x>>(4*i+j))&1) for i,c in enumerate(chosen) for j,v in enumerate(c))
                tests += 1
    return tests


def tiny_matchings():
    first = [((2*j,2*j+1),6) for j in range(4)]
    return first,[(pair,14) for pair,_ in first],[(0,3,4,7)]


def native_miniature():
    # The binary transfer sums both actual selector phases. Two copy packets per parity
    # and a short ring keep the independent literal calculation finite.
    body,rows = physical_fixture(8,{i:(i%2) for i in range(9)})
    first,last,corners = tiny_matchings()
    edges = tuple((i,i+1) for i in range(8))
    target = PhysicalGridCells(body,edges,first,last,corners,2)
    physical_words = {}
    for w in range(16):
        mapping = target.individual(w).syndromes
        physical_words[w] = sum(mapping[e]<<i for i,e in enumerate(edges))
    totals = literal_masses_for_words(body,rows,physical_words.values())
    assert len(set(totals.values())) >= 2
    from affine_physical_xor_path import local_interval
    compared = 0
    for w,p in physical_words.items():
        lo,hi = local_interval(target.individual(w),F(1,8))
        assert lo <= totals[p] <= hi and hi <= F(9,8)*lo
        compared += 1
    rng = Random(866)
    for i in range(3):
        pins = {} if i < 2 else {0:11}
        bits,colors = target.sample_exact(rng,pins)
        work = tuple(tuple(bits[v] for v in ids) for ids in body.work_ids)
        raw = [work[2*j][0]^work[2*j+1][0] for j in range(8)]
        cell = sum(raw[v]<<j for j,v in enumerate(corners[0]))
        assert (not pins or cell == 11) and all(raw[u]^raw[v] for (u,v),_ in first)
        stage = target.individual(cell)
        parents = tuple(bits[v] for v in body.parent_ids)
        state = (bits[body.selector_ids[0]],),work,colors
        assert stage.atom_weight(parents,state) == literal_weight(rows,stage.base,bits,colors)
    return compared,3,len(rows),len(bits),len(colors)


def literal_reader():
    starts = [(i,i+1) for i in range(8) for _ in range(24)]
    rows,_,names = body_fixture(9,starts,None,1,1,23811)
    first,last,corners = tiny_matchings()
    target = from_grid_cell_clauses(rows,2,31,[tuple(reversed(names[i:i+2])) for i in range(8)],
                                   first,last,corners)
    for w in range(16):
        st = target.individual(w)
        assert len(st.edge_groups) == 8 and all(len(group)==24 for group in st.edge_groups)
        assert sum(st.syndromes.values()) == 4
    return len(rows),16


if __name__ == "__main__":
    print("original repetition bits and geometric bounds",*certificates())
    print("finite log coefficients and rooted tails",truncated_clusters())
    print("exact sixteen-state corrections and neighbor comparisons",*table_tests())
    print("forced correction atoms and ordinary updates",*both_return_branches())
    print("matched affine samples",matched_geometry())
    print("literal conditional enclosures, named draws, rows, bits and colors",*native_miniature())
    print("relabeled 24-copy rows and received syndrome maps",*literal_reader())
