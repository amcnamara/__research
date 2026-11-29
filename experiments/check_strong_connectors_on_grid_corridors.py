"""Finite interval couplings and single-cell comparison for pinned physical grid corridors."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import ceil, prod
from random import Random
from types import SimpleNamespace
from unittest.mock import patch

import networkx as nx

from known_order_frustrated_grid_sampler import PhysicalGridCells, horizon
from relative_readouts_on_frustrated_grids import TiledGrid
from repeated_connectors_on_the_physical_grid import (
    calibrated_bounds, free_neighbor_degree, physical_grid_sweeps)


STATES = range(16)


class RewardStrip:
    """Read all four-corner unaries and all two-bond connector tables from the printer."""

    def __init__(self,rows,cols,signs,inner,connector):
        grid = TiledGrid(2*rows,2*cols,signs,1)
        self.n = rows*cols
        self.unary = [[1]*16 for _ in grid.cells]
        self.links = {}
        self.terms = []
        owners = {v:(i,p) for i,cell in enumerate(grid.cells) for p,v in enumerate(cell)}
        for (v,w,parity),count in zip(grid.cut.edges,grid.multiplicities):
            i,p = owners[v]
            j,q = owners[w]
            value = inner**count if i==j else connector
            self.terms.append((i,p,j,q,parity,value))
            if i==j:
                for x in STATES:
                    if ((x>>p ^ x>>q)&1)==parity:
                        self.unary[i][x] *= value
            else:
                table = self.links.setdefault((i,j),[[1]*16 for _ in STATES])
                for x,y in product(STATES,repeat=2):
                    if ((x>>p ^ y>>q)&1)==parity:
                        table[x][y] *= value
        for (i,j),matrix in list(self.links.items()):
            self.links[j,i] = tuple(zip(*matrix))

    def weight(self,word):
        return prod(value for i,p,j,q,parity,value in self.terms
                    if ((word[i]>>p ^ word[j]>>q)&1)==parity)

    def kernels(self,order,preceding,exterior):
        # The near boundary is supplied to the first kernel. A second contact of the
        # same exterior site, on a cycle, uses its far value in the last unary.
        result = []
        backward = None
        for position in reversed(range(len(order))):
            v = order[position]
            previous = order[position-1] if position else preceding
            unary = self.unary[v].copy()
            for j,state in enumerate(exterior):
                if j in order or (v,j) not in self.links or (not position and j==preceding):
                    continue
                unary = [weight*self.links[v,j][x][state] for x,weight in enumerate(unary)]
            if backward is not None:
                unary = [a*b for a,b in zip(unary,backward)]
            rows = [[self.links[previous,v][old][x]*unary[x] for x in STATES] for old in STATES]
            backward = [sum(row) for row in rows]
            result.append(tuple(tuple(F(v,total) for v in row) for row,total in zip(rows,backward)))
        return list(reversed(result))


@cache
def maximal_pairs(left,right):
    common = [min(a,b) for a,b in zip(left,right)]
    mass = 1-sum(common)
    entries = [(i,i,w) for i,w in enumerate(common) if w]
    if mass:
        entries.extend((i,j,(a-common[i])*(b-common[j])/mass)
                       for i,a in enumerate(left) if a>common[i]
                       for j,b in enumerate(right) if b>common[j])
    for i in STATES:
        assert sum(w for x,_,w in entries if x==i)==left[i]
        assert sum(w for _,y,w in entries if y==i)==right[i]
    assert sum(w for x,y,w in entries if x!=y)==mass
    return tuple(entries)


def sequential_transport(kernels,z):
    """Expected full Hamming cost of successive maximal couplings with exact marginals."""
    cost = [[F(0)]*16 for _ in STATES]
    bound = F(0)
    for rows in reversed(kernels):
        bound = z*(1+bound)
        values = {}
        for i,j in product(STATES,repeat=2):
            key = rows[i],rows[j]
            if key not in values:
                coupling = maximal_pairs(*key)
                assert sum(w for x,y,w in coupling if x!=y)<=z
                values[key] = sum(w*(int(x!=y)+cost[x][y]) for x,y,w in coupling)
        cost = [[values[rows[i],rows[j]] for j in STATES] for i in STATES]
        assert max(map(max,cost))<=bound
    return max(map(max,cost))


def strip_couplings():
    pairs = atoms = remote = 0
    maximum = F(0)
    for shape,order,near in (((2,3),(0,1,2),3),((2,3),(1,2,5),0),((2,2),(0,1,3),2)):
        n = prod(shape)
        for gauge,connector in ((0,2),(1,5)):
            strip = RewardStrip(*shape,[(i+gauge)%2 for i in range(n)],3,connector)
            exterior = [(3*i+7*gauge)%16 for i in range(n)]
            kernels = strip.kernels(order,near,exterior)
            z = F(connector**2-1,connector**2+1)
            maximum = max(maximum,sequential_transport(kernels,z))
            pairs += 256*len(kernels)
            base = []
            probabilities = []
            for values in product(STATES,repeat=len(order)):
                word = exterior.copy()
                for v,x in zip(order,values):
                    word[v] = x
                base.append(strip.weight(word))
                previous = (exterior[near],*values[:-1])
                probabilities.append(prod(row[a][b] for row,a,b in zip(kernels,previous,values)))
            total = sum(base)
            assert all(p*total==w for p,w in zip(probabilities,base))
            atoms += len(base)
            # A remote binary record toggles one genuine three-cell perturbation.
            # The likelihood ratio has span 2 log(r). Its maximal coupling is exact.
            r = F(257,256)
            event = [((x[0]^x[1]^x[2])&1)==1 for x in product(STATES,repeat=len(order))]
            plus = [w*(r if e else 1) for w,e in zip(base,event)]
            minus = [w*(1 if e else r) for w,e in zip(base,event)]
            a,b = sum(plus),sum(minus)
            total_variation = sum(abs(x/a-y/b) for x,y in zip(plus,minus))/2
            assert 0<total_variation<=(r-1)/(r+1)
            remote += len(base)
    return pairs,atoms,remote,float(maximum)


def windows(order,cycle,length):
    n = len(order)
    if n<=length:
        return [frozenset(order)]*length
    if cycle:
        return [frozenset(order[(start+j)%n] for j in range(length)) for start in range(n)]
    return [frozenset(order[max(0,start):min(n,start+length)]) for start in range(1-length,n)]


def arbitrary_pins():
    rows,cols = 3,4
    graph = nx.grid_2d_graph(rows,cols)
    graph = nx.relabel_nodes(graph,{p:p[0]*cols+p[1] for p in graph})
    masks = schedules = contacts = double = 0
    for mask in range(1<<(rows*cols)):
        free = {v for v in graph if mask>>v&1}
        sub = graph.subgraph(free)
        degree = max((d for _,d in sub.degree()),default=0)
        assert free_neighbor_degree(free,(rows,cols))==degree
        if degree>2:
            continue
        masks += 1
        components = []
        for sites in nx.connected_components(sub):
            ends = [v for v in sites if sub.degree(v)<2]
            cycle = not ends
            path = [min(ends or sites)]
            while len(path)<len(sites):
                path.append(min(set(sub[path[-1]])-set(path)))
            components.append((path,cycle))
        for length in (1,2,3,5):
            blocks = [w for path,cycle in components for w in windows(path,cycle,length)]
            schedules += 1
            for v in free:
                assert sum(v in w for w in blocks)==length
                hit = [len(w.intersection(sub[v])) for w in blocks if v not in w]
                assert sum(hit)<=2
                double += hit.count(2)
                contacts += len(hit)
    return masks,schedules,contacts,double


def canonical_splices():
    rng = Random(6148)
    cases = seams = 0
    for cycle in (False,True):
        order = (0,1,3,2) if cycle else (0,1)
        strip = RewardStrip(2,2,[1,0,1,1],3,2)
        def weight(values):
            full = [5,7,13,9]
            for v,x in zip(order,values):
                full[v] = x
            return strip.weight(full)*F(65,64)**((sum(values)&1)==0)
        pairs = ((tuple(rng.randrange(16) for _ in order),tuple(rng.randrange(16) for _ in order))
                 for _ in range(1024)) if cycle else product(product(STATES,repeat=2),repeat=2)
        table = {}
        def value(x):
            if x not in table:
                table[x] = weight(x)
            return table[x]
        for x,y in pairs:
            for i in range(len(order)):
                left = set(order[:i])
                crossing = sum((u in left)!=(v in left) for u,v in zip(order,order[1:]))
                if cycle:
                    crossing += (order[0] in left)!=(order[-1] in left)
                z,w = y[:i]+x[i:],x[:i]+y[i:]
                assert x==w[:i]+z[i:] and y==z[:i]+w[i:]
                assert value(x)*value(y)<=value(z)*value(w)*2**(4*crossing)*F(65,64)**2
                seams += 1
            cases += 1
    return cases,seams


def separated_pairs():
    """Condition the two physical reward bonds on both neighboring separator values."""
    counted = averaged = 0
    strength = 3
    weak = F(65,64)
    for gauge in range(4):
        strip = RewardStrip(1,6,[(gauge>>(v%2))&1 for v in range(6)],2,strength)
        first,second = strip.unary[1:3]
        link = strip.links[1,2]
        x,y = next((x,y) for x,y in product(STATES,repeat=2) if first[x]==max(first)
                   and second[y]==max(second) and link[x][y]==strength**2)
        assert [link[x][y],link[x^15][y],link[x][y^15],link[x^15][y^15]]==[
            strength**2,1,1,strength**2]
        for left,right in product(STATES,repeat=2):
            a = [first[i]*strip.links[0,1][left][i] for i in STATES]
            b = [second[j]*strip.links[2,3][j][right] for j in STATES]
            total = sum(a[i]*b[j]*link[i][j] for i,j in product(STATES,repeat=2))
            face = [a[i]*b[j]*link[i][j] for i,j in ((x,y),(x^15,y),(x,y^15),(x^15,y^15))]
            assert face[0]*face[3]==strength**4*face[1]*face[2]
            assert min(face)*256*strength**6>=total
            counted += 1
        # Couple these two cells weakly to the other free pair; explicitly average
        # over its entire state, a one-cell prefix, or a completely revealed pair.
        left,right = 2,9
        hidden = {(i,j):strip.unary[4][i]*strip.unary[5][j]
                   *strip.links[3,4][right][i]*strip.links[4,5][i][j]
                   for i,j in product(STATES,repeat=2)}
        for pins in ((),(7,),(7,13)):
            bins = [sum(w for ij,w in hidden.items() if ij[:len(pins)]==pins
                        and ((ij[0]^ij[1])&1)==bit) for bit in (0,1)]
            table = []
            for i in STATES:
                row = []
                for j in STATES:
                    parity = (i^j)&1
                    row.append(strip.unary[1][i]*strip.unary[2][j]*link[i][j]
                               *strip.links[0,1][left][i]*strip.links[2,3][j][right]
                               *(weak*bins[parity]+bins[1-parity]))
                table.append(row)
            total = sum(map(sum,table))
            face = [table[i][j] for i,j in ((x,y),(x^15,y),(x,y^15),(x^15,y^15))]
            assert face[0]*face[3]>=F(strength**4,weak**2)*face[1]*face[2]
            assert min(face)*256*strength**6*weak>=total
            ratios = [sum(table[i])*sum(row[j] for row in table)/(total*table[i][j])
                      for i,j in ((x,y),(x^15,y),(x,y^15),(x^15,y^15))]
            assert min(ratios)<=F(1,2) or max(ratios)>=2
            averaged += 256
    return counted,averaged


def original_strengths():
    g,h,u,v = calibrated_bounds()
    assert g*h==64
    assert 40*u+2*v<F(1,1<<1800)
    rates = []
    for b in (ceil(F(3,5)/g),ceil(8/g),h):
        beta = b*g
        length = 1 << (2+ceil(3*beta))
        bound = 4*length*(1<<ceil(24*beta))
        actual = physical_grid_sweeps(b,2)
        assert actual==bound and bound<h and 2*length*u+v<F(1,2)
        assert length*(u+v/4)<F(1,4)
        rates.append((length.bit_length()-1,actual.bit_length()-1))
    assert physical_grid_sweeps(h,1)<1<<201
    for degree in (3,4):
        try:
            physical_grid_sweeps(h,degree)
        except ValueError:
            continue
        raise AssertionError("a branching maximum-strength graph used the corridor bound")
    # Enter the actual 16-state draw_word code with two long rows separated by pins.
    model = SimpleNamespace(cells=12,cell_shape=(3,4),connector_repetition=h,booleans=64,
        update=lambda base,site:lambda rng:base|(rng.randrange(16)<<(4*site)))
    pins = {v:15-v for v in range(4,8)}
    with patch("known_order_frustrated_grid_sampler.horizon",return_value=7) as shorten:
        word = PhysicalGridCells.draw_word(model,Random(943),pins)
    assert all(((word>>(4*v))&15)==x for v,x in pins.items())
    nf,bits,sweeps = shorten.call_args.args
    assert nf==8 and bits==208 and sweeps==physical_grid_sweeps(h,2)
    assert horizon(nf,bits,sweeps)>horizon(nf,bits)
    return rates,h.bit_length(),nf


if __name__=="__main__":
    print("maximal strip comparisons, literal atoms, remote perturbed atoms, maximum Hamming cost",
          *strip_couplings(),flush=True)
    print("corridor pin sets, coverage tests, exterior-window counts, double contacts",
          *arbitrary_pins(),flush=True)
    print("splice pairs and prefix comparisons",*canonical_splices(),flush=True)
    print("ground-orientation odds across separator pins and averaged pair atoms",*separated_pairs(),flush=True)
    print("registered length and sweep exponents, printed multiplicity bits, free caller cells",
          *original_strengths(),flush=True)
