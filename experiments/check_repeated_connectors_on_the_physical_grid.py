"""Check repeated literal rails, all local backgrounds and the registered threshold."""

from fractions import Fraction as F
from itertools import combinations, product
from math import ceil
from random import Random
from types import SimpleNamespace
from unittest.mock import patch

from known_order_frustrated_grid_sampler import PhysicalGridCells, cell_syndrome_map, horizon
from relative_readouts_on_frustrated_grids import TiledGrid
from repeated_connectors_on_the_physical_grid import (
    calibrated_bounds, connector_from_inventory, connector_sweeps, exp_interval, free_neighbor_degree,
    interior_row)


def critical_interval():
    lo,hi = F(3,10),F(1,3)
    for _ in range(215):
        mid = (lo+hi)/2
        a,b = exp_interval(2*mid)
        z,w = (a-1)/(a+1),(b-1)/(b+1)
        if interior_row(w)<1:
            lo = mid
        else:
            assert interior_row(z)>1
            hi = mid
    return lo,hi


def calibration():
    g,h,span,mixed = calibrated_bounds()
    assert h.bit_length()==1928 and g*(h-1)<64<=g*h
    assert 40*span+2*mixed<F(1,1<<1800)
    assert (pow(2559,200000)<<112)<pow(2560,200000)
    assert 2*(94*F(1,1<<112))**2 < F(1,1<<209)
    lo,hi = critical_interval()
    assert F(3237662561591645,10**16)<lo<hi<F(3237662561591646,10**16)
    margin = F(1,1<<200)
    low_b,high_b = int((lo-margin)/g),ceil((hi+margin)/g)
    assert 1 < connector_sweeps(low_b) < 1<<202
    for b in (high_b,ceil(F(324,1000)/g),h):
        try:
            connector_sweeps(b)
        except ValueError:
            continue
        raise AssertionError("a supercritical bulk row was certified")
    tested = []
    for x in (F(1,10),F(1,4),F(3,10),F(32,100),F(3237,10000)):
        tested.append(connector_sweeps(int(x/g)))
    return float((lo+hi)/2),tested,connector_sweeps(low_b).bit_length()


def printed_geometry():
    _,h,_,_ = calibrated_bounds()
    rng = Random(847)
    cases = rails = syndromes = 0
    for rows,cols in ((2,2),(2,4),(4,4),(4,6),(6,6)):
        k = rows*cols//4
        signs = [rng.getrandbits(1) for _ in range(k)]
        for b in (1,2,5,h//200,h):
            g = TiledGrid(rows,cols,signs,h,connector_repetition=b)
            assert connector_from_inventory(g.width,rows//2,cols//2)==(b if k>1 else 1)
            owners = {v:i for i,cell in enumerate(g.cells) for v in cell}
            for e,((v,w,parity),weight) in enumerate(zip(g.cut.edges,g.multiplicities)):
                assert g.term_offsets[e+1]-g.term_offsets[e]==weight
                if owners[v]!=owners[w]:
                    assert weight==b
                a,c = g.term_ports[e]
                for rank in {0,weight-1,weight//2}:
                    for rail in (0,1):
                        u,t = (a+2*rank)^rail,(c+2*rank)^rail
                        assert (u^t)&1==parity
                        assert g.start[v]<=u<g.start[v]+2*g.sizes[v]
                        assert g.start[w]<=t<g.start[w]+2*g.sizes[w]
                        rails += 1
            assert all(sum(2*g.sizes[v] for v in cell)<=40*h+16*b+24 for cell in g.cells)
            cases += 1
        for b in (1,3):
            grid = TiledGrid(rows,cols,signs,2,connector_repetition=b)
            first,_,last = grid.layers
            anchors = [tuple(grid.start[v] for v in cell) for cell in grid.cells]
            mapping = cell_syndrome_map(grid.width,first,last,anchors)
            for _ in range(8):
                word = rng.getrandbits(4*k)
                raw = [((word>>i)&1)^d for i,d in mapping]
                assert sum(raw)*2==grid.width and all(raw[a]^raw[v] for (a,v),_ in first+last)
                syndromes += 1
    return cases,rails,syndromes


def middle_scores(sign):
    """Read central and connecting reward counts directly from the signed printer."""
    signs = [int((i+sign)%3==0) for i in range(9)]
    signs[4] = sign
    g = TiledGrid(6,6,signs,1)
    center = g.cells[4]
    owners = {v:i for i,group in enumerate(g.cells) for v in group}
    neighbors = (1,5,7,3)
    local,outer = [],[[] for _ in neighbors]
    for (v,w,t),weight in zip(g.cut.edges,g.multiplicities):
        if v in center and w in center:
            local.append((center.index(v),center.index(w),t,weight))
        elif (v in center)!=(w in center):
            if w in center:
                v,w = w,v
            outer[neighbors.index(owners[w])].append((center.index(v),w,t))
    assert all(len(pair)==2 and pair[0][1]!=pair[1][1] for pair in outer)
    internal = [sum(weight for i,j,t,weight in local if (((w>>i)^(w>>j))&1)==t)
                for w in range(16)]
    backgrounds = {}
    for env in product(range(4),repeat=4):
        rewards = []
        for w in range(16):
            satisfied = sum((((w>>i)^(env[d]>>h))&1)==t for d,pair in enumerate(outer)
                            for h,(i,_,t) in enumerate(pair))
            rewards.append(satisfied)
        backgrounds[env] = rewards
    assert internal.count(9)==4 and 7 not in internal and 8 not in internal
    return internal,backgrounds


def one_row(internal,backgrounds,u,v,frozen):
    values = {}
    for env,scores in backgrounds.items():
        atoms = [u.numerator**i*u.denominator**(10-i)*v.numerator**e*v.denominator**(8-e)
                 if not frozen or i==9 else 0 for i,e in zip(internal,scores)]
        values[env] = atoms,sum(atoms)
    influence = []
    count = 0
    for side in range(4):
        largest = F(0)
        for rest in product(range(4),repeat=3):
            rows = [values[rest[:side]+(x,)+rest[side:]] for x in range(4)]
            for (a,sa),(b,sb) in combinations(rows,2):
                tv = F(sum(abs(y*sb-z*sa) for y,z in zip(a,b)),2*sa*sb)
                largest = max(largest,tv)
                count += 1
        influence.append(largest)
    return influence,count


def literal_conditionals():
    total = 0
    reported = []
    for sign in (0,1):
        local,external = middle_scores(sign)
        for v in map(F,(1,F(5,4),F(4,3),F(691,500),F(7,5),F(3,2),2)):
            u = F(1<<92)
            exact,count = one_row(local,external,u,v,False)
            frozen,nf = one_row(local,external,u,v,True)
            y = v*v
            z = (y-1)/(y+1)
            def p(m):
                return y**m/(1+y**m)
            mixed = max(p(m+1)*p(1)-p(m)/2 for m in range(-3,3))
            assert frozen==[z,z,mixed,mixed]
            assert all(abs(a-b)<=6*v**8/u**3 for a,b in zip(exact,frozen))
            if F(5,3)<=y<=2:
                assert sum(frozen)==interior_row(z)
            if not sign:
                reported.append(round(float(sum(exact)),10))
            total += count+nf
        high,count = one_row(local,external,F(1<<92),F(1<<92),False)
        assert high[0]+high[1]>F(19,10)
        total += count
    return total,reported


def public_update():
    g,_,_,_ = calibrated_bounds()
    b = int(F(32,100)/g)
    seen = []
    def mock_horizon(free,bits,sweeps):
        seen.append((free,bits,sweeps))
        return 4
    model = SimpleNamespace(cells=3,booleans=8,connector_repetition=b,cell_shape=None,
                            update=lambda base,site:lambda rng:base|(rng.randrange(16)<<(4*site)))
    with patch("known_order_frustrated_grid_sampler.horizon",side_effect=mock_horizon):
        result = PhysicalGridCells.draw_word(model,Random(6873),{1:13})
    free,bits,sweeps = seen.pop()
    assert (result>>4)&15==13 and free==2 and sweeps==connector_sweeps(b)>2
    assert horizon(free,bits,sweeps)*2==sweeps*horizon(free,bits)
    return sweeps,horizon(free,bits,sweeps)


def pin_control():
    g,h,_,_ = calibrated_bounds()
    rows,cols = 3,4
    edges = [(i,j) for i in range(rows*cols) for j in range(i+1,rows*cols)
             if abs(i//cols-j//cols)+abs(i%cols-j%cols)==1]
    for mask in range(1<<(rows*cols)):
        free = {i for i in range(rows*cols) if (mask>>i)&1}
        degree = max((sum(i in edge and set(edge)<=free for edge in edges) for i in free),default=0)
        assert free_neighbor_degree(free,(rows,cols))==degree
    assert connector_sweeps(h,0)==2 and connector_sweeps(h,1)<1<<201
    assert connector_sweeps(int(F(1,2)/g),2)<20
    model = SimpleNamespace(cells=3,booleans=8,connector_repetition=h,cell_shape=(1,3),
                            update=lambda base,site:lambda rng:base|(rng.randrange(16)<<(4*site)))
    with patch("known_order_frustrated_grid_sampler.horizon",return_value=3) as time:
        word = PhysicalGridCells.draw_word(model,Random(6873),{1:13})
    assert (word>>4)&15==13 and time.call_args.args[-1]==2
    return 1<<(rows*cols),connector_sweeps(h,1).bit_length()


if __name__=="__main__":
    print("registered crossing, practical sweep factors, edge factor bit length",*calibration(),flush=True)
    print("printed geometries, indexed signed rails, complete opposed syndromes",*printed_geometry(),flush=True)
    print("sixteen-state TV comparisons and full finite row sums",*literal_conditionals(),flush=True)
    print("pinned updated sampler sweep factor and unshortened horizon",*public_update(),flush=True)
    print("exposed graphs and maximum-strength degree-one sweep bits",*pin_control(),flush=True)
