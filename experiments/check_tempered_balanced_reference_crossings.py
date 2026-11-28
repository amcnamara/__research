"""Exact controls for the normalized reference-index cut and full-state transition rule."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, lcm
from random import Random
from types import SimpleNamespace
from unittest.mock import patch

import networkx as nx

from balanced_native_witnesses_from_seven_windows import balanced_source
from crossed_control_rows_on_the_xor_path import PrintedXorRing
from native_witness_weights_on_the_common_template import registered_error
from sat_bit_from_ordered_neutral_cycles import GuardedCut, NeutralCutCycles
from tempering_the_balanced_reference_index import (
    ball_count, filtered_index_update, forced_source, indexed_comparator, literal_true,
    named_report, prepare_physical_reference_walk, read_forced_word, reference_cut_masses,
    reference_near_count, report_addresses)


def satisfies(rows, word):
    return all(any(literal_true(v, word) for v in row) for row in rows)


class FixedDraw:
    """Enumerate the integer choices of the logical witness and the transition's fair coin."""
    def __init__(self, choice, pad=0):
        self.choice = choice
        self.pad = pad

    def randrange(self, size):
        assert 0 <= self.choice < size
        return self.choice

    def getrandbits(self, size):
        assert 0 <= self.pad < 1 << size
        return self.pad


def literal_controls():
    configs = lifts = powered = 0
    for witness in range(8):
        raw = forced_source(3, witness)
        assert [u for u in range(8) if satisfies(raw,u)] == [witness]
        for j in range(4):
            comp = indexed_comparator(3,witness,j)
            found = {u for u in range(1 << comp.declared) if satisfies(comp.guarded_rows, u)}
            wanted = {comp.draw_witness(FixedDraw(c)) for c in range((1 << j)+1)}
            assert wanted == found
            configs += 1 << comp.declared
            lifts += len(wanted)
    for size in (4,6):
        for witness in (0,(1 << size)-1,(1 << size)//3):
            source = forced_source(size,witness)
            graph = nx.Graph()
            for i,row in enumerate(source):
                graph.add_edges_from((("clause",i),abs(v)) for v in row)
            assert nx.is_connected(graph) and len(source) == 7*(size-2)
            assert max(graph.degree(v) for v in range(1,size+1)) <= 21
            for j in range(size+1):
                comp = indexed_comparator(size,witness,j)
                for arm,x in product((0,1),range(1 << size)):
                    value = comp.lift(arm,x)
                    assert satisfies(comp.guarded_rows,value) == (x==witness if arm else x < (1 << j))
                    lifts += 1
    for copies in (1,2):
        for target in (0,7):
            width = 3*copies+4
            for j in range(width+1):
                comp = indexed_comparator(3,target,j,copies)
                count = comp.declared-comp.switch-len(comp.ternaries)
                reports = Counter()
                for c in range((1 << j)+16):
                    for unused in range(1 << count):
                        value = comp.draw_witness(FixedDraw(c,unused))
                        assert satisfies(comp.guarded_rows,value)
                        reports[(value >> (comp.switch-1))&1,value % (1 << width)] += 1
                        powered += 1
                assert set(reports.values()) == {1 << count}
                for arm in (0,1):
                    words = {x for b,x in reports if b==arm}
                    assert words == (set(range(1 << j)) if arm==0 else
                                     {comp.target | (z << comp.forced_bits) for z in range(16)})
    return configs,lifts,powered


def geometry():
    checks = sums = 0
    for n in range(1,9):
        for word in range(1 << n):
            for j in range(n+1):
                bins = Counter((x^word).bit_count() for x in range(1 << j))
                for r in range(n+1):
                    assert reference_near_count(n,word,j,r) == sum(v for h,v in bins.items() if h<=r)
                    checks += 1
    for n in range(2,101):
        for r in sorted({0,n//8,n//3,(n-1)//2}):
            p = [F(reference_near_count(n,(1 << n)-1,j,r),1 << j) for j in range(n+1)]
            assert p[-1] == F(ball_count(n,r),1 << n)
            assert all(a*n <= 2*r*b for a,b in zip(p,p[1:]))
            near,one = reference_cut_masses(n,(1 << n)-1,r)
            assert p[-1]/2 <= near*(n+1) <= p[-1]*F(n,n-2*r)
            zero,_ = reference_cut_masses(n,0,0)
            assert zero == one
            sums += len(p)
    ratios = []
    for n in (16,64,256,1024):
        r = n//8
        near = sum(F(ball_count(j,r-(n-j)),(1 << j)+1) for j in range(n-r,n+1))
        ratio = near*(1 << n)/ball_count(n,r)
        assert F(5,4) < ratio < F(4,3)
        ratios.append(round(float(ratio),9))
    return checks,sums,ratios


def finite_laws(n,witness):
    # Two nonuniform maximizing helpers per logical witness and a positive
    # nonmaximizing atom for every raw word and both switch settings.
    laws = []
    for j in range(n+1):
        weights = {}
        for b,x in product((0,1),range(1 << n)):
            weights[b,x,0] = 1+((j+3*x+b)%5)
            if (b and x==witness) or (not b and x < 1 << j):
                for h in (1,2):
                    weights[b,x,h] = (1024 + (17*j+13*x+7*h+5*b)%41) << (12*n)
        total = sum(weights.values())
        laws.append({s:F(v,total) for s,v in weights.items()})
    return laws


def cut_flow(laws,witness,radius):
    n = len(laws)-1
    caps = [defaultdict(F),defaultdict(F)]
    near = one = leak = F(0)
    for law in laws:
        for (b,x,h),mass in law.items():
            value = mass/(n+1)
            caps[b][x] += value
            if not h:
                leak += value
            elif b:
                one += value
            elif (x^witness).bit_count() <= radius:
                near += value
    scale = lcm(*(q.denominator for row in caps for q in row.values()))
    network = nx.DiGraph()
    for b in (0,1):
        for x,q in caps[b].items():
            u,v = ("s",(b,x)) if b==0 else ((b,x),"t")
            network.add_edge(u,v,capacity=int(scale*q))
    for x,y in product(caps[0],caps[1]):
        if (x^y).bit_count() <= radius:
            network.add_edge((0,x),(1,y),capacity=scale)
    optimum = F(nx.maximum_flow_value(network,"s","t"),scale)
    assert min(near,one) <= optimum <= min(near,one)+2*leak
    return optimum


def transfer(laws,radius):
    end = len(laws)-1
    channel = {}
    checked = 0
    for j,law in enumerate(laws):
        for state,prior in law.items():
            row = defaultdict(F)
            channel[j,state] = row
            for action in (0,1):
                dest = end-j if action and j in (0,end) else j
                for candidate,weight in laws[dest].items():
                    def propose(index,rng):
                        assert index == dest
                        return candidate
                    out = filtered_index_update(j,state,0,end,radius,propose,
                                                lambda i,s:s[:2],FixedDraw(action))
                    row[out] += weight/2
                    checked += 1
            assert sum(row.values()) == 1
    for (j,s),row in channel.items():
        for (i,t),prob in row.items():
            assert laws[j][s]*prob == laws[i][t]*channel[i,t].get((j,s),0)
    survival = dict.fromkeys(channel,F(1))
    for _ in range(3):
        survival = {key:sum(q*survival[out] for out,q in row.items() if out[1][0]==key[1][0])
                    for key,row in channel.items()}
    p = F(ball_count(end,radius),1 << end)
    assert all(1-v >= p/512 for (j,_),v in survival.items() if j in (0,end))
    return checked


def stationary_controls():
    flows = kernels = 0
    for n in (2,3,4,5):
        for w in {0,(1 << n)-1,(1 << n)//3}:
            laws = finite_laws(n,w)
            for r in range(n+1):
                assert cut_flow(laws,w,r) > 0
                flows += 1
                if n<=3 and r in {0,1}:
                    kernels += transfer(laws,r)
    return flows,kernels


def source_sizes():
    checks = []
    for n,copies in ((3,None),(4,None),(12,None),(32,None),(3,2),(4,3)):
        comp = indexed_comparator(n,(1 << n)-1,0,copies)
        padded = comp.declared+2
        balanced = padded+1+9*comb(padded,3)
        if n==3 and copies is None:
            actual,rows = balanced_source(comp.declared,comp.guarded_rows)
            assert actual == balanced and len(rows)>0
        m = 48*comb(balanced+2,3)
        j,oscillation = registered_error(m,1)
        assert m>=n and j%5==0 and oscillation<F(1,8)
        checks.append((m.bit_length(),j))
    return checks


def native_addresses_and_walk():
    rng = Random(7120)
    for w in range(64):
        rows = [tuple(reversed(row)) for row in forced_source(6,w)]
        rng.shuffle(rows)
        assert read_forced_word(6,rows)==w
    cut = GuardedCut([(1,2,3),(2,3,4)],1,2)
    layout = SimpleNamespace(code=NeutralCutCycles(cut,1))
    ring = PrintedXorRing(layout.code.width,504,15)
    addresses = report_addresses(layout,3)
    for names in addresses:
        for v in names:
            copy = v-(layout.code.width+2)
            assert -v in ring.row(21*copy*ring.repeats)
    for w in range(16):
        bits = {}
        for j,names in enumerate(addresses):
            for v in names[:-1]:
                bits[v]=rng.getrandbits(1)
            bits[names[-1]] = ((w>>j)&1) ^ (sum(bits[v] for v in names[:-1])%2)
        assert named_report(addresses,(bits,()))==(w>>3,w&7)

    # Keep the physical named-bit readout and witness callback in the public adapter
    # while substituting a finite layout and deterministic encoding for the huge printer.
    def mini_sampler(n,rows,retained,witness,*,tolerance):
        def draw(rng):
            w = witness(rng)
            assert satisfies(rows,w)
            bits = {v:0 for names in addresses for v in names}
            for j,names in enumerate(addresses):
                bits[names[-1]] = (w>>j)&1
            return bits,(0,1,2)
        return draw
    changes = 0
    with patch("tempering_the_balanced_reference_index.balanced_full_sampler",mini_sampler), \
         patch("tempering_the_balanced_reference_index.balanced_physical_layout",
               return_value=(layout,{})):
        for w in (0,7):
            get,step = prepare_physical_reference_walk(3,forced_source(3,w),0)
            j,state = 0,get(0,rng)
            for _ in range(512):
                old = named_report(addresses,state)
                j,state = step(j,state,rng)
                new = named_report(addresses,state)
                assert j in (0,3) and (old[0]==new[0] or old[1]==new[1])
                changes += old[0]!=new[0]
    assert changes>0
    return sum(map(len,addresses)),16,1024,changes


if __name__=="__main__":
    print("literal guarded assignments, lifts and powered padded witnesses",*literal_controls(),flush=True)
    print("prefix balls, geometric slice comparisons and unit-prefactor ratios",*geometry(),flush=True)
    print("exact extremal flows and full-state transition proposals",*stationary_controls(),flush=True)
    print("registered program-size bits and equality strengths",source_sizes(),flush=True)
    print("named row addresses, readouts, adapter steps and crossings",*native_addresses_and_walk(),flush=True)
