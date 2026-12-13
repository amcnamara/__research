"""From a supplied pair graph and its compiler layout to an exact named cold draw."""
from collections import Counter
from math import prod
from random import Random
import sys

import networkx as nx

from check_exact_draws_by_interval_refinement_on_mixed_prism_ports import ForcedTail
from check_signed_continuations_on_numbered_prism_ports import (
    COLD_CELL, PairedBundles, checked_repeated_words, fixture, grid_weight, minima, physical_pins,
    received_bundles, signed_price, stream_digest,
)
from exact_draws_by_interval_refinement_on_mixed_prism_ports import ExactPairs, Work, thermal
from measuring_supported_affine_codes_on_planar_sat_ornaments import physical_spin_check
from mixed_signed_prism_block_ratios import ALIGNED, OPPOSITE
from two_unmeasured_sat_names_in_a_parsimonious_prism import GuardedExactOne, compile_exact_one_prism


class GateGraph:
    """Each edge gets private b,d,x. Only a,c reuse ports. Labels are zero based."""

    def __init__(self,n,edges,side=None):
        self.n,self.edges = n,tuple(edges)
        pairs,rows = [],[]
        for j,(a,c,sign) in enumerate(self.edges):
            if sign not in (0,1) or not 0 <= a < n or not 0 <= c < n:
                raise ValueError("bad signed edge")
            b = n+3*j+1
            rows.extend(((1+a,b,b+2),(1+c,b+1,(-1)**sign*(b+2))))
            pairs.append((a,c,OPPOSITE if sign else ALIGNED))
        self.law = ExactPairs({j:(1,1) for j in range(n)},pairs)
        self.job = compile_exact_one_prism(GuardedExactOne(n+3*len(self.edges),tuple(rows),1),side)
        self.nold = len(self.job.prism)
        colors = nx.bipartite.color(self.job.prism)
        self.old = sum(1 << v for v,c in colors.items() if c)
        self.fill = [(minima(colors[a],colors[b]),0 if colors[a] else 5)
                     for a,b in self.job.prism.edges()]
        deg = Counter(abs(lit) for row in rows for lit in row)
        deg[1] += 1
        self.lengths = [2*max(1,(deg[i]-1)//2) for i in range(1,self.job.circuit.variables+1)]
        assert sum(self.lengths) == self.job.source_edges

    def assignments(self,rng,work):
        terminal = self.law.draw_exact(rng,work)
        y = [terminal[v] for v in range(self.n)]
        for a,c,s in self.edges:
            if not (y[a] or y[c]):
                x = rng.getrandbits(1)
            else:
                x = y[c]*s
            b,d = 1-y[a]-x,1-y[c]-(x ^ s)
            assert b in (0,1) and d in (0,1)
            y.extend((b,d,x))
        return y

    def options(self,y):
        # Work in the compiler's numbering. All service ports are pinned here.
        choices = [group for group,_ in self.fill]
        edge = 3
        for digit,length in zip(y,self.lengths,strict=True):
            for k in range(length):
                vals,start = self.fill[edge]
                choices[edge] = tuple(x for x in vals if (x >> (start+3) & 1) == (digit ^ (k%2)))
                edge += 1
        for row in self.job.circuit.clauses:
            vals,start = self.fill[edge]
            target = tuple(y[abs(v)-1] ^ int(v<0) for v in row)
            choices[edge] = tuple(x for x in vals if tuple(x >> (start+i) & 1 for i in (5,6,3)) == target)
            assert len(choices[edge]) == 1
            edge += 1
        assert prod(map(len,choices)) == self.job.ground_factor
        return choices

    def draw_ground(self,rng,work):
        y = self.assignments(rng,work)
        fills = self.options(y)
        spin = self.old | sum(xs[rng.randrange(len(xs))] << (self.nold+12*i) for i,xs in enumerate(fills))
        assert all((spin >> a ^ spin >> b) & 1 == t for a,b,t in self.job.checks)
        return spin


def complete_graph():
    for n in (2,6,13,41):
        graph = GateGraph(n, [(i,j,(i+j)%2) for i in range(n) for j in range(i,n)])
        work = Work()
        spin = graph.draw_ground(Random(402+n),work)
        assert spin.bit_length() <= graph.nold+12*len(graph.fill)
        print("complete multigate",n,len(graph.edges),len(graph.fill),graph.job.ground_factor.bit_length(),work)


def numbered(dec,data=None):
    graph = GateGraph(2,[(0,1,1)],6)
    case,reader = data or fixture(6,dec)
    frame = case.frame(0,Random(64571))
    pins = physical_pins(case,frame)
    repeats = 487
    ref = reader.condition(reader.read_pins(pins),grid_weight(COLD_CELL)**repeats)
    assert ref.field == 0 and ref.spins.floor == -96
    physical,probe = graph.job.physical(case)
    bundles = received_bundles(reader.native,ref)
    system = PairedBundles(bundles,physical)
    assert system.dimension == 6221 and len(system.checks) == 13
    inverse = {frozenset(ns):(i,b) for i,(ns,b) in enumerate(bundles)}
    change = []
    for j in range(len(bundles)):
        names,target = physical_spin_check(case,(j,),0)
        i,b = inverse[frozenset(names)]
        change.append((i,b ^ target))
    assert sorted(i for i,_ in change) == list(range(len(bundles)))

    def drawn(rng,work):
        x = graph.draw_ground(rng,work)
        y = sum(((x >> j & 1) ^ b) << i for j,(i,b) in enumerate(change))
        assert ref.spins.energy(y) == -96 and feasible(y)
        return y

    def feasible(y):
        return all((mask & y).bit_count()%2 == rhs for mask,rhs in system.checks)

    q = ref.spins.q
    rng = Random(26206+dec)
    work = Work()
    N = len(bundles)
    f = ref.spins.floor
    first = thermal(N,q,f,feasible,ref.spins.energy,lambda:drawn(rng,work),rng,work)
    assert ref.spins.energy(first) == f
    # Change one actual free spin. Force one proposed hot iteration to pass
    # both the extra energy test and the independent ground equality test.
    altered = next(first ^ (1 << i) for i in range(N) if feasible(first ^ (1 << i))
                   and ref.spins.energy(first ^ (1 << i)) == f+1)
    tail = ForcedTail(N,q,altered)
    second = thermal(N,q,f,feasible,ref.spins.energy,lambda:drawn(tail,work),tail,work)
    assert second == altered and work.hot_proposals == work.collisions == 1
    returned = []
    status = []
    for y in (first,second):
        raw = system.lift(system.section(y),rng)
        cost,w = signed_price(reader,case,pins,physical,pins|raw)
        status.append((ref.spins.energy(y),raw[probe[0]] ^ raw[probe[1]],cost))
        returned.append(w)
    p,size,rows,losses = checked_repeated_words(reader.native,reader.fibers.pinned,repeats,returned)
    assert losses == ((1056785,1143471) if dec else (1042209,1133765))
    assert 16*losses[0] < 45*p < 16*losses[1]
    print("registered, single layer digest, measured pairs, log2 lifts, energy/bit/cost, pivots, names, rows, costs",
          dec,stream_digest(case.native.printed),len(physical),system.dimension,status,p,size,rows,losses,work,flush=True)


if __name__ == "__main__":
    complete_graph()
    for flag in sys.argv[1:] or ("0","1"):
        assert flag in ("0","1")
        numbered(bool(int(flag)))
