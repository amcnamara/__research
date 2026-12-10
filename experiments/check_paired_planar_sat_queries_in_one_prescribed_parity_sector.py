"""Replay parity-preserving scalar queries and score every bit in the returned named word."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import islice, product
from random import Random

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import checksum, literal_loss
from check_optimized_exterior_queries_on_numbered_planar_sat_frames import HiddenLoss
from check_physical_sign_gauges_on_fixed_planar_sat_frames import DIGESTS
from conditional_lane_prices_on_prescribed_planar_sat_parities import certificate, mixed_increment, ordinary_increment
from few_field_draws_from_numbered_ornamented_sat_stars import NumberedFewFieldSAT
from paired_exterior_queries_in_a_prescribed_planar_sat_sector import PrescribedSectorReader
from physical_sign_gauges_on_fixed_planar_sat_frames import canonical, even_gauge, free_groups, pin_frame, replace_signs, transported
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print
from pricing_observed_planar_sat_frames_at_the_native_verifier import CUTOFF, ObservedFramePrices
from recovering_planar_sat_signs_from_optimized_exterior_scores import weighing_matrix


def physical_slopes(reader, oracle):
    """Read the actual two banks with their physical false polarities. Normalize by R."""
    sums = defaultdict(Fraction)
    for group, names in reader.by_group.items():
        bundle = frozenset(names)
        pure = set(reader.lanes[group])
        for left, right, weight in oracle.banks:
            if not bundle.intersection((left[0][0], left[0][2])):
                continue
            sides = (left, right)
            if left[0][0] not in bundle:
                sides = tuple(tuple((y,b,x,a) for x,a,y,b in side) for side in sides)
            both = sides[0] + sides[1]
            assert {x for x,_,_,_ in both} == bundle
            px = (reader.sector[bundle] + sum(a for _,a,_,_ in both)) % 2
            partners = frozenset(y for _,_,y,_ in both)
            if partners in reader.sector:
                py = (reader.sector[partners] + sum(b for _,_,_,b in both)) % 2
                delta = ordinary_increment(px, py)
                for x,a,_,_ in both:
                    if x in pure:
                        sums[x] += (2*a-1) * weight * delta
            else:
                assert partners <= reader.pins.keys()
                for side, opposite in (sides, sides[::-1]):
                    same = sum(reader.pins[y] == b for _,_,y,b in side)
                    other = sum(reader.pins[y] == b for _,_,y,b in opposite)
                    for x,a,y,b in side:
                        if x in pure:
                            marked = int(reader.pins[y] == b)
                            delta = mixed_increment(marked, same-marked, other, px)
                            sums[x] += (2*a-1) * weight * delta
    return {x: v / reader.repeats for x,v in sums.items()}


def check_compressed_queries(reader, oracle):
    group = reader.classes[0][0]
    target = reader.lanes[group][0]
    buddy = reader.last[group]
    rng = Random(229053)
    outside = reader.random_frame(rng, [group], 0)
    toggled = transported(outside, {target,buddy})
    assert reader.inside(toggled) and not reader.inside(transported(outside, {target}))
    levels, shifts = [], []
    for _ in range(130):
        gauge = even_gauge(reader.groups, rng)
        before, after = transported(outside, gauge), transported(toggled, gauge)
        assert reader.inside(before) and reader.inside(after)
        levels.append(oracle.score(before))
        shifts.append(oracle.score(after))
    matrix = weighing_matrix(len(levels), 10)
    differences = []
    for row in matrix.rows:
        active = set(row)
        score = sum(shifts[i] if i in active else cost for i,cost in enumerate(levels))
        quotient, remainder = divmod(score-sum(levels), reader.repeats)
        assert remainder == 0
        differences.append(quotient)
    weights = [(hi-lo)//reader.repeats for hi,lo in zip(shifts,levels,strict=True)]
    assert min(weights) < 0 < max(weights) and matrix.decode(differences) == weights
    assert len(differences) == 128
    print("130 genuine paired bank prices in 128 differences", sorted(Counter(weights).items()), flush=True)


def checked_query(reader, oracle):
    def ask(outside):
        assert reader.inside(outside)
        return oracle(outside)
    return ask


def small_frames(check_default):
    graph = nx.MultiGraph()
    graph.add_edges_from([(0,1)]*3)
    bound = certificate()
    for decorated in (False, True):
        raw = independent_set_print(graph, decorated, seed=193114+decorated).native.printed
        assert checksum(raw) == DIGESTS[decorated][0]
        template = NumberedFewFieldSAT(raw)
        prices, pins = pin_frame(template)
        groups = free_groups(prices, template)
        template_oracle = HiddenLoss(template, pins)
        signs = []
        for index, seed in enumerate((1301,20261209), 1):
            gauge = even_gauge(groups, Random(seed))
            changed = replace_signs(raw, gauge)
            assert checksum(changed) == DIGESTS[decorated][index]
            live = NumberedFewFieldSAT(changed)
            signs.append((seed,gauge,HiddenLoss(live,pins),ObservedFramePrices.received(live)))

        slopes, short_prices = [], []
        for bits in product((0,1), repeat=len(groups)):
            parities = dict(zip(map(frozenset,groups), bits, strict=True))
            reader = PrescribedSectorReader(template, pins, parities)
            original = physical_slopes(reader, template_oracle)
            assert len(original) == 58 and all((v<0) == reader.preferred[x] for x,v in original.items())
            assert min(map(abs,original.values())) >= bound
            slopes.extend(map(abs,original.values()))
            if bits == (0,1) and not decorated:
                check_compressed_queries(reader, template_oracle)
            for seed, gauge, oracle, hidden_prices in signs:
                actual = physical_slopes(reader, oracle)
                assert actual == {x: -v if x in gauge else v for x,v in original.items()}
                oracle.queries = oracle.literal_replays = 0
                ask = checked_query(reader, oracle)
                full, found, stats = reader.estimate(ask, samples=64, seed=495813)
                assert stats[0] == oracle.queries == 7424
                assert oracle.literal_replays == 6 and reader.inside(full)
                assert full.keys() == reader.base_word.keys()
                literal = literal_loss(oracle.rows, full, set(reader.base_word))
                signed_bits = hidden_prices.section(canonical(oracle.live,full))
                optimum, _ = oracle.live.native.complete(signed_bits)
                assert optimum == (84 if decorated else 85)
                regular_errors = len(found ^ gauge)
                assert optimum <= literal <= optimum + 15*reader.repeats*regular_errors
                assert literal < CUTOFF*251
                stale = literal_loss(oracle.rows, reader.base_word, set(reader.base_word))
                quick, guess, _ = reader.estimate(ask, samples=1, seed=495813)
                errors = len(guess ^ gauge)
                quick_loss = literal_loss(oracle.rows, quick, set(reader.base_word))
                assert reader.inside(quick) and quick_loss <= optimum + 15*reader.repeats*errors
                short_prices.append((errors,quick_loss))
                print("P251", decorated, seed, bits, "paired stats", stats, "errors/loss",
                      regular_errors, literal, "stale", stale, "one context errors/loss",
                      errors, quick_loss, flush=True)
                if decorated and seed == 1301 and bits == (0,0):
                    extended, recovered, extra = reader.estimate(ask, samples=256, seed=495813)
                    assert recovered == gauge and reader.inside(extended)
                    assert literal_loss(oracle.rows, extended, set(reader.base_word)) == optimum
                    print("P251 decorated first sector, 256 contexts", extra, optimum, flush=True)
                if check_default and not decorated and seed == 1301 and bits == (0,1):
                    baseline, recovered, default_stats = reader.estimate(ask, seed=495813)
                    assert recovered == gauge and reader.inside(baseline)
                    assert literal_loss(oracle.rows, baseline, set(reader.base_word)) == optimum
                    print("P251 original 4800-context default", default_stats, optimum, flush=True)
        uses = Counter(abs(literal) for row in raw for literal in row)
        assert all(uses[x] == 15*reader.repeats for names in groups for x in names)
        print("hard-pin absolute conditional slopes / R", decorated, min(slopes), max(slopes),
              "one-context control range", min(v for _,v in short_prices),
              max(v for _,v in short_prices), flush=True)


def connected_frame():
    graph = nx.MultiGraph(nx.cycle_graph(6))
    graph.add_edges_from(((0,1),(2,3),(4,5)))
    raw = independent_set_print(graph, False, seed=43019).native.printed
    template = NumberedFewFieldSAT(raw)
    prices, pins = pin_frame(template)
    groups = free_groups(prices, template)
    parities = {frozenset(s): i%2 for i,s in enumerate(groups)}
    reader = PrescribedSectorReader(template, pins, parities)
    gauges = even_gauge(groups, Random(82476))
    live = NumberedFewFieldSAT(replace_signs(raw,gauges))
    oracle = HiddenLoss(live, pins)
    color = max(reader.classes, key=len)
    assert len(color) >= 2
    rng = Random(74705)
    checks = 0
    for lane in (0,14,28):
        pairs = [{reader.lanes[g][lane], reader.last[g]} for g in color]
        frames = list(islice(reader.exact_frames(color,lane), 8))
        frames.extend(reader.random_frame(rng,color,lane) for _ in range(16))
        for frame in frames:
            offset = oracle.score(frame)
            all_pairs = transported(frame, set.union(*pairs))
            assert reader.inside(frame) and reader.inside(all_pairs)
            single = sum(oracle.score(transported(frame,pair))-offset for pair in pairs)
            assert oracle.score(all_pairs)-offset == single
            checks += 1
    full, found, stats = reader.estimate(checked_query(reader,oracle), samples=128, seed=11039)
    assert found == gauges and reader.inside(full) and oracle.queries == stats[0]
    names = set(reader.base_word)
    loss = literal_loss(oracle.rows, full, names)
    assert loss == live.native.complete(canonical(live,full))[0] == 257 < CUTOFF*921
    print("connected P921", checks, "paired sum identities", stats, len(names),
          len(oracle.rows), loss, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--full-budget", action="store_true",
                        help="also run the proved 4800-context schedule on the bare P251 file")
    small_frames(parser.parse_args().full_budget)
    connected_frame()
