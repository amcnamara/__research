"""Exhaust conditional prices, delete actual dense obstructions and score supplied physical words."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

import networkx as nx

from check_closed_signed_laws_of_compact_components import same_law
from check_deterministic_star_sampling_on_separated_banks import star
from check_sat_loss_at_five_row_junctions import print_native
from check_small_components_of_the_balanced_exterior import literal_score, pad, transformed
from check_whole_component_pivot_laws import complete_corner_model, cycle_clique, triangle_and_path
from closed_signed_laws_of_compact_components import affine_word_law, closed_word_law, shared_incidents
from derandomizing_dense_sets_of_compact_banks import (
    GlobalBankPotential, coloring_tail, deletion_bound, row_rate, sparse_scales,
)
from global_events_in_the_compact_bank_sampler import BankTrials, equality_event
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from recovering_signed_five_row_paths import recover_printed_junctions
from rounding_a_word_from_separated_component_banks import BankWordDecoder
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from whole_component_pivot_laws import joint_odd_law, model_from_rows


def all_tables(trials, pins):
    free = [v for v in range(len(trials.sizes)) if v not in pins]
    for values in product(*(range(trials.sizes[v]) for v in free)):
        yield pins | dict(zip(free, values, strict=True))


def conditional_budget():
    t = BankTrials(star(1), 2, 1, 2)
    potential = GlobalBankPotential(t, 4, 2, 2, 3, F(1, 8))
    fixed = {v: 0 for v, size in enumerate(t.sizes) if size == 1}
    active = [v for v in range(len(t.sizes)) if v not in fixed]
    completed = [(pins, potential.value(pins)) for pins in all_tables(t, fixed)]
    for pins, budget in completed:
        removed, _ = potential.deletion_set(pins)
        assert len(removed) <= budget
    for depth in range(len(active)+1):
        for bits in product(range(2), repeat=depth):
            partial = fixed | dict(zip(active[:depth], bits, strict=True))
            values = [budget for pins, budget in completed if all(pins[v] == x for v,x in partial.items())]
            assert potential.value(partial) == sum(values)/len(values)
    chosen, before, after = potential.choose()
    removed, _ = potential.deletion_set(chosen)
    assert (len(completed), before, after, len(removed)) == (16, F(39,4), 0, 0)
    assert before/len(t.coordinates) <= sum(deletion_bound(1,1,1,2,1,1,2,2,F(1,8),4))
    layout = t.surviving_layout(chosen, removed)
    used = sorted({abs(v) for _, a, b in layout.rows for v in (a,b)})
    largest = 0
    for bits in product(range(2), repeat=len(used)):
        word = dict(zip(used, bits, strict=True))
        cost = literal_score(layout.rows, optimal_word(layout.rows, word))
        raw, loss, mean = BankWordDecoder(layout, word).recover()
        assert loss == literal_score(t.model.rows,raw) <= mean
        largest = max(largest, abs(F(cost,t.count)-mean)/len(t.model.rows))
    assert largest == F(1,8)
    # Different endpoints in one row share a bank, even if both enter the same cycle event.
    t = BankTrials(star(1), 2, 2, 2)
    first, second = tuple(t.coordinates)
    names = [abs(v) for v in t.layout.stars[first[0]][0][2:]]
    ties = tuple(pair for site in names for pair in t.site_equal(first,second,site))
    event = equality_event("both endpoints", (first,second), t.sizes,ties)
    assert event.probability({}) == F(1,8)
    a,b = ties[0]
    assert event.probability({a:0,b:1}) == 0
    assert equality_event("impossible", (first,second), t.sizes,ties,((a,0),(b,1))) is None
    t = BankTrials(star(2), 3, 1, 1)
    slots = [a for a,_,_ in next(iter(t.coordinates.values()))]
    assert equality_event("disjoint", (), t.sizes,pinned=[(v,0) for v in slots]).probability({}) == F(1,81)
    repeated = [(v,0) for v in (slots[0],slots[1],slots[1],slots[2])]
    assert equality_event("overlap", (), t.sizes,pinned=repeated).probability({}) == F(1,27)
    return len(completed), before, after, 2**len(used), largest


def dependent_price():
    t = BankTrials(star(1), 2, 2, 2)
    shape = (((1,3),(3,2)), ((3,1),(1,2)))
    target = F(1,2)
    for row in shape:
        target *= sum(a.bit_count()*b.bit_count() for a,b in row)/F(8)
    cases = 0
    for pins in ({}, {0:1,2:0}, {0:1,1:1,3:0,8:1}, {4:1,6:1,11:0}):
        direct = []
        for full in all_tables(t, pins):
            hits = 0
            for node in t.coordinates:
                local = []
                for row,(a,j,k) in zip(shape,t.sampled_tuple(node,full),strict=True):
                    local.append((row[a][0] >> j) & (row[a][1] >> k) & 1)
                hits += min(local)
            direct.append(F(hits,2*t.count))
        for epsilon in (F(1,32), F(1,8), F(5,16)):
            observed = F(sum(abs(x-target) > epsilon for x in direct),len(direct))
            assert coloring_tail(t,1,shape,target,epsilon,pins) == observed
            cases += 1
    coords = t.coordinates[1,0][0]
    assert row_rate(((3,0),(0,3)),coords,{},2) == 0
    return cases, target


def charged_cleanup():
    original = cycle_clique(3, True, 2)
    t = BankTrials(original,2,1,1)
    pins = {v:0 for v in range(len(t.sizes))}
    before = model_from_rows(t.surviving_layout(pins,set()).rows,2)
    assert joint_odd_law(before) == (None,None)
    cycle = [e for e in t.cycle_events(3) if e.probability(pins)]
    assert len(cycle) == 16
    results = []
    for budget in (F(3,2),F(2)):
        dense = list(t.dense_events(3,budget))
        witnessed = [e for e in dense if e.probability(pins)]
        for e in dense:
            assert e.probability({}) == F(1,2)**len(e.groups)
            assert all(len(names) == 1 for _,names,_ in e.groups)
            assert len(e.groups) % 2 == 0
        removed = {e.pivots[0] for e in witnessed+cycle}
        out = model_from_rows(t.surviving_layout(pins,removed).rows,2)
        before_max = max(F(shared_incidents(before,w),3) for w in combinations(before.sites,3))
        assert before_max == 2
        assert all(shared_incidents(out,w) <= budget*size for size in range(1,4)
                   for w in combinations(out.sites,size))
        global_law = affine_word_law(out,out.sites)
        comparisons = 0
        for w in combinations(out.sites,2):
            local = closed_word_law(out,w,3)
            assert same_law(local,global_law.restrict(local.names))
            comparisons += 1
        results.append((str(budget),len(dense),len(witnessed),len(removed),len(out.rows),comparisons))
    return len(before.rows),results


def long_triangle(length):
    paths = []
    fresh = 4
    for i in range(3):
        internal = list(range(fresh,fresh+length-2))
        fresh += len(internal)
        paths.append([1+i,*internal,1+(i+1)%3])
    pivots = range(1,fresh)
    rows = []
    for path in paths:
        rows.extend((p,fresh+j,fresh+j+1) for j,p in enumerate(path))
        fresh += len(path)+1
    model = model_from_rows(pad(rows,pivots,fresh,2),2)
    t = BankTrials(model,1,1,1)
    pins = {v:0 for v in range(len(t.sizes))}
    layout = t.surviving_layout(pins,set())
    native = model_from_rows(layout.rows,2)
    assert nx.girth(native.interaction) == 6
    ordinary = nx.girth(layout.incidence)
    assert ordinary > 96
    assert not any(e.probability(pins) for e in t.cycle_events(48))
    assert not any(e.probability(pins) for e in t.dense_events(3,3))
    assert not list(t.square_events())
    centers = [c for c,sites in native.sites.items() if len(sites) == length+1]
    assert len(centers) == 3 and shared_incidents(native,centers) == 6
    return len(native.rows), ordinary, nx.girth(native.interaction), shared_incidents(native,centers)


def native_words(rng):
    results = []
    for decorated in (False,True):
        old = triangle_and_path()
        shown = [r for block in print_native(old.rows,decorated)[2] for r in block]
        hidden,_ = transformed(shown,rng)
        rows,kind,mapping = recover_printed_junctions(hidden)
        model = model_from_rows(rows)
        t = BankTrials(model,5,2,5)
        shared = max(model.sites,key=lambda c:len(model.sites[c]))
        pins = {}
        for rank,p in enumerate(sorted(t.layout.stars)):
            for i in range(5):
                j = 1 if rank == 0 and i == 0 else i
                for (c,_,x,y), coordinates in zip(t.layout.stars[p],t.coordinates[p,i],strict=True):
                    values = ((j+rank*(c == shared))%5,(j+abs(x))%2,(j+abs(y))%2)
                    pins.update(zip(coordinates,values,strict=True))
        repeated = [e for e in t.square_events() if e.probability(pins)]
        removed = {e.pivots[0] for e in repeated}
        assert len(repeated) == 435 and len(removed) == 1
        before, after = [t.surviving_layout(pins,tomb) for tomb in (set(),removed)]
        repaired = after.connected_rows()
        assert nx.is_connected(model_from_rows(repaired).interaction)
        costs = []
        for k in range(4):
            bits = {after.site(v,a,j): rng.randrange(2) for sites in model.sites.values() for v in sites
                    for a,j in product(range(5),range(2))}
            extra = {abs(v):1 for _,a,b in repaired for v in (a,b) if abs(v) not in bits}
            def lost(rr):
                return literal_score(rr,optimal_word(rr,bits | extra))
            full, kept, joined = (lost(rr) for rr in (before.rows,after.rows,repaired))
            assert 0 <= full-kept <= 15 and joined == kept
            raw, old_loss, mean = BankWordDecoder(after,bits).recover()
            physical = _physical_word(hidden,rows,kind,mapping,raw,old_loss)
            assert literal_score(hidden,physical) == old_loss <= mean
            # Actual initial empirical shortfall and the one missing pivot pay for this word.
            empirical_shortfall = max(0,5*mean-full)
            assert 5*old_loss <= kept+empirical_shortfall+15
            costs.append((full,kept,old_loss))
        results.append((len(hidden),len(before.rows),len(after.rows),len(repaired),costs))
    return results


def fixed_gap_control(rng):
    model = complete_corner_model()
    t = BankTrials(model,2,1,2)
    pins = {v:(rng.randrange(size) if size > 1 else 0) for v,size in enumerate(t.sizes)}
    ranked = sorted(t.coordinates)
    removed = set(ranked[7::9])
    before, after = [t.surviving_layout(pins,tomb) for tomb in (set(),removed)]
    counts = Counter(p for p,i in ranked if (p,i) not in removed)
    assert set(counts.values()) == {1,2}
    largest = 0
    for _ in range(8):
        bits = {after.site(v,a,0):rng.randrange(2) for sites in model.sites.values() for v in sites for a in range(2)}
        losses = [literal_score(x.rows,optimal_word(x.rows,bits)) for x in (before,after)]
        raw,old_loss,mean = BankWordDecoder(after,bits).recover()
        assert old_loss == mean == literal_score(model.rows,raw) == 50
        delta = losses[0]-losses[1]
        largest = max(largest,delta)
        assert 0 <= delta <= 2*len(removed)
        assert 2*old_loss <= losses[1]+max(0,2*mean-losses[0])+2*len(removed)
    c = F(3,4)
    a = b = (1-c)/10
    z = 1-3*b
    assert (2*c+a+b-z,c+a+b-z) == (F(5,8),F(-1,8))
    return len(model.rows),len(removed),largest,old_loss


def asymptotic_parameters():
    c = F(3,4)
    R,q,H = sparse_scales(1 << 400,16,c)
    assert (R,q,H) == (1 << 370,1 << 10,1 << 300)
    # Use integer logarithms for the varying-width example; its actual graph is only a bound.
    u = 256**2
    R,q,H = sparse_scales(1 << u,16,None)
    assert (R.bit_length()-1,q.bit_length()-1,H) == (u-1024,256,2)
    w, base_bits = 65536,5
    u = w*w
    penalty = 16+10000*base_bits
    log_width = u-penalty*w
    assert log_width > 0
    assert (penalty-7)*w*w//(384*base_bits) > 3*u
    return (370,10,300),(u,log_width)


if __name__ == "__main__":
    rng = Random(672399)
    print("All table completions, conditional deletion budgets and named word prices",conditional_budget(),flush=True)
    print("Pinned common-bank tails against complete enumeration",dependent_price(),flush=True)
    print("Charged subsystems, realized dense witnesses, surviving pair marginals",charged_cleanup(),flush=True)
    print("A retained whole-component six-cycle with long ordinary paths",long_triangle(25),flush=True)
    print("Duplicate full stars, unequal retention and actual microscopic words",native_words(rng),flush=True)
    print("Unequally trimmed fixed-gap 2+2 source",fixed_gap_control(rng),flush=True)
    print("Parameter exponents at fixed and varying girth",asymptotic_parameters(),flush=True)
