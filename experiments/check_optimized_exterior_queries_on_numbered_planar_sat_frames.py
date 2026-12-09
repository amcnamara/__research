"""Check fixed-pin optimized feedback, numerical decoding and all names of the returned SAT word."""

from collections import Counter
from itertools import product
from random import Random

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import checksum, literal_loss
from check_physical_sign_gauges_on_fixed_planar_sat_frames import DIGESTS
from few_field_draws_from_numbered_ornamented_sat_stars import NumberedFewFieldSAT
from physical_sign_gauges_on_fixed_planar_sat_frames import (
    ScoreGaugeReader, canonical, even_gauge, free_groups, physical, pin_frame, replace_signs, transported,
)
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print
from pricing_observed_planar_sat_frames_at_the_native_verifier import CUTOFF, ObservedFramePrices
from recovering_planar_sat_signs_from_optimized_exterior_scores import (
    OptimizedExteriorReader, unordered_banks, weighing_matrix,
)


class HiddenLoss:
    """The reader receives a scalar callable. Only the test harness sees the hidden file."""

    def __init__(self, live, pins):
        self.live = live
        self.rows = live.native.printed
        self.pins = pins
        self.queries = 0
        self.literal_replays = 0
        self.names = {abs(live.native.mapping[v]) for v in live.native.sites}
        weights = Counter()
        native = live.native
        tables = ObservedFramePrices.received(live).tables
        for _,_,ends,weight in tables:
            physical_ends = []
            for end in ends:
                physical_end = []
                for index,sign in end:
                    rail = native.mapping[native.sites[index]]
                    physical_end.append((abs(rail),sign ^ (rail<0)))
                physical_ends.append(physical_end)
            pairs = tuple((*a,*b) for a,b in zip(*physical_ends,strict=True))
            weights[unordered_banks(pairs)] += weight
        self.banks = [(left,right,w) for (left,right),w in weights.items()]

    def score(self, outside):
        return sum(weight*min(sum(outside[x]==a and outside[y]==b for x,a,y,b in left),
                              sum(outside[x]==a and outside[y]==b for x,a,y,b in right))
                   for left,right,weight in self.banks)

    def __call__(self, outside):
        assert outside.keys()==self.names and all(outside[v]==b for v,b in self.pins.items())
        score = self.score(outside)
        if self.queries in (0,1,31,55,127,199):
            opt,full = self.live.native.complete(canonical(self.live,outside))
            assert opt==score==literal_loss(self.rows,full,set(full))
            assert all(full[v]==b for v,b in outside.items())
            self.literal_replays += 1
        self.queries += 1
        return score


def matrix_checks():
    rng = Random(193411)
    attempts = 0
    examples = []
    for n in (1,11,33,64,65,70,71,128,150,349):
        solver = weighing_matrix(n)
        for trial in range(35):
            digits = [rng.randrange(-5,6) for _ in range(n)] if trial else [5*(-1)**i for i in range(n)]
            assert solver.decode([sum(digits[i] for i in row) for row in solver.rows])==digits
            attempts += 1
        examples.append((n,len(solver.rows)))
    print("polynomial integer decoding",attempts,examples,flush=True)


def bank_count_test():
    def four_counts(total):
        return [(a,b,c,total-a-b-c) for a in range(total+1) for b in range(total-a+1)
                for c in range(total-a-b+1)]
    left,right = four_counts(14),four_counts(15)
    least = min(sum(a<b for a,b in zip(first,second,strict=True)) for first in left for second in right)
    assert least==1 and len(left)*len(right)==554880
    print("four simultaneous endpoint settings",len(left)*len(right),"count pairs, minimum strict improvements",least)


def seventy_original_banks(reader, oracle):
    """Use independent gauges on 70 copies of one actual fixture to check a compressed slope."""
    group = reader.classes[0][0]
    lane = reader.lanes[group][0]
    base_exterior = reader.context([group],0,(0,0,0))
    other = base_exterior.copy()
    other[lane] = 1
    rng = Random(513875)
    levels,shifts = [],[]
    for _ in range(70):
        hidden = even_gauge(reader.groups,rng)
        levels.append(oracle.score(transported(base_exterior,hidden)))
        shifts.append(oracle.score(transported(other,hidden)))
    matrix = weighing_matrix(70)
    offset = sum(levels)
    replies = []
    for row in matrix.rows:
        active = set(row)
        aggregate = sum(shifts[i] if i in active else levels[i] for i in range(70))
        scaled,remainder = divmod(aggregate-offset,reader.repeats)
        assert not remainder
        replies.append(scaled)
    wanted = [(y-x)//reader.repeats for x,y in zip(levels,shifts,strict=True)]
    assert len(replies)==64 and matrix.decode(replies)==wanted and min(wanted)<0<max(wanted)
    print("70 independent observed bank slopes in 64 differences",sorted(Counter(wanted).items()),flush=True)


def numbered_checks():
    graph = nx.MultiGraph()
    graph.add_edges_from([(0,1)]*3)
    for decor in (False,True):
        raw = independent_set_print(graph,decor,seed=193114+decor).native.printed
        assert checksum(raw)==DIGESTS[decor][0]
        base = NumberedFewFieldSAT(raw)
        prices,pins = pin_frame(base)
        groups = free_groups(prices,base)
        old = ScoreGaugeReader(base,groups,pins)
        reader = OptimizedExteriorReader(base,pins)
        if not decor:
            seventy_original_banks(reader,HiddenLoss(base,pins))
        for index,seed in enumerate((1301,20261209),1):
            gauge = even_gauge(groups,Random(seed))
            changed = replace_signs(raw,gauge)
            assert checksum(changed)==DIGESTS[decor][index]
            live = NumberedFewFieldSAT(changed)
            oracle = HiddenLoss(live,pins)
            old_probes = []
            def old_query(full):
                exterior = physical(base,canonical(base,full))
                old_probes.append((exterior,oracle.score(exterior)))
                # This lets the old routine emit each of its eight fixed probes.
                return old.offset
            old.read(old_query)
            assert len(old_probes)==8 and all(t==old_probes[0] for t in old_probes)
            full,found,stats = reader.recover(oracle)
            assert found==gauge and stats[0]==oracle.queries
            assert set(full)==set(reader.base_word) and all(full[v]==b for v,b in pins.items())
            cost = literal_loss(changed,full,set(full))
            signed = ObservedFramePrices.received(live)
            reference,_ = live.native.complete(signed.section(live.read_pins(pins)))
            assert cost==reference==(84 if decor else 85)
            assert cost<CUTOFF*251<old_probes[0][1]
            print("P251",decor,seed,"old optimized, received calls/contexts/zeroes, raw replays and full cost",
                  old_probes[0][1],stats,oracle.literal_replays,len(full),len(raw),cost,flush=True)


def connected_batch():
    graph = nx.MultiGraph(nx.cycle_graph(6))
    graph.add_edges_from(((0,1),(2,3),(4,5)))
    raw = independent_set_print(graph,False,seed=43019).native.printed
    base = NumberedFewFieldSAT(raw)
    _,pins = pin_frame(base)
    reader = OptimizedExteriorReader(base,pins)
    color = max(reader.classes,key=len)
    assert len(color)>=2
    gauge = even_gauge(reader.groups,Random(82476))
    changed = replace_signs(raw,gauge)
    live = NumberedFewFieldSAT(changed)
    oracle = HiddenLoss(live,pins)
    count = 0
    for lane in (0,14,28):
        targets = [reader.lanes[g][lane] for g in color]
        positive = set()
        for pattern in product((0,1),repeat=3):
            outside = reader.context(color,lane,pattern)
            offset = oracle.score(outside)
            single = []
            for v in targets:
                word = outside.copy()
                word[v] ^= 1
                delta = oracle.score(word)-offset
                assert delta%reader.repeats==0
                if delta:
                    positive.add(v)
                single.append(delta)
            both = outside.copy()
            for v in targets:
                both[v] ^= 1
            assert oracle.score(both)-offset==sum(single)
            count += 1
        assert positive==set(targets)
    full,found,stats = reader.recover(oracle)
    assert found==gauge and stats[0]==oracle.queries
    cost = literal_loss(changed,full,set(full))
    p = len(live.native.checks.pivots)
    assert cost == live.native.complete(canonical(live,full))[0] < CUTOFF*p
    print("connected six-vertex closed neighborhoods",len(color),count,stats,p,len(raw),len(full),cost,flush=True)


if __name__=="__main__":
    matrix_checks()
    bank_count_test()
    numbered_checks()
    connected_batch()
