"""Test oriented conditional frequencies, split dictator counts and literal twin readouts."""

from collections import Counter
from fractions import Fraction as F
from functools import partial
from itertools import combinations, product
from math import comb, lcm
from random import Random

from charged_quartet_cuts_on_expanding_sat_sources import majority_word
from check_original_sat_bits_in_repeated_bank_signatures import repeated_tables
from check_signed_sat_domains_after_support_erasure import supported_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from identifying_left_queries_from_opposite_folded_banks import ObservedBanks, consistent
from merging_differently_trimmed_queries_on_twin_sat_sites import oriented_alias_classes, twin_numbered_word
from reading_union_labels_on_punctured_folded_sat_scopes import overlap_numbered_word
from recovering_original_clauses_from_repeated_query_evaluations import recover_original


def predicate_distances():
    count = 0
    minimum = 49
    for h, k in product(range(8), repeat=2):
        labels = [(x, y) for x, y in product(range(8), repeat=2) if x != h and y != k]
        masks = set()
        for a, b in product(range(3), repeat=2):
            for f in range(1, 15):
                masks.add(sum((f >> ((x >> a & 1) + 2*(y >> b & 1)) & 1) << i
                              for i, (x, y) in enumerate(labels)))
        for x, y in combinations(masks, 2):
            distance = (x ^ y).bit_count()
            assert distance >= 3
            minimum = min(minimum, distance)
            count += 1
    return count, minimum


def fifteen_draws(weights):
    keys = sorted(weights)
    def fill(i, left, bag, ways):
        if i+1 == len(keys):
            key = keys[i]
            yield tuple(bag+[key]*left), ways*weights[key]**left
            return
        key = keys[i]
        for j in range(left+1):
            yield from fill(i+1, left-j, bag+[key]*j, ways*comb(left, j)*weights[key]**j)
    return tuple(fill(0, 15, [], 1))


def conditioned_banks(e, run_frequencies):
    # Two 7-corner cubes, first old site a dictator. Three separate optional labels
    # supply H, A and B. One opposite optional label supplies L. C is the remainder.
    small, large = 21, 28
    marker = (1-e)*e**(large-1)
    surplus = e**small-e**large
    assert 0 < 2*marker < surplus
    total = 1-e**small
    light = {"L":1-e, "C":e-e**small}
    laws = [({"H":1-e, keep:marker, "C":e-e**small-marker}, light) for keep in ("A", "B")]
    assert all(sum(arm.values()) == total and min(arm.values()) > 0 for pair in laws for arm in pair)
    if not run_frequencies:
        return float(marker/total)
    scale = lcm(*(x.denominator for pair in laws for arm in pair for x in arm.values()))
    stars = Counter()
    for weight, arms in zip((2, 3), laws, strict=True):
        a, b = [fifteen_draws({key:int(x*scale) for key, x in arm.items()}) for arm in arms]
        for x, wx in a:
            for y, wy in b:
                stars[tuple(sorted((x,y)))] += weight*wx*wy
    assert sum(stars.values()) == 5*int(scale*total)**30
    observed = ObservedBanks(stars)
    earlier = set(observed.identify_supports(5))
    directed = {tuple(map(frozenset, pair)) for pair in laws}
    assert earlier == directed | {(y, x) for x, y in directed}
    result = oriented_alias_classes(observed, 5, F(1, 8*25))
    union = frozenset(("H","A","B","C")), frozenset(("L","C"))
    assert result.supports == {union, tuple(reversed(union))}
    assert 0 < result.pure_events < result.parent_events
    return (len(stars), len(earlier), len(result.supports), result.parent_events, result.child_events,
            result.distinct_means, result.pure_events)


def twin_rules():
    # The same scope has two or three indexed copies of its signed clause.
    rules = [((2*i, 2*i+1, 4+j), (0,)*(2 if i == j else 3)) for i, j in product(range(2), repeat=2)]
    incidence = {v:tuple(idx for idx, (scope, _) in enumerate(rules) if v in scope) for v in range(6)}
    assert incidence[0] == incidence[1] and incidence[2] == incidence[3]
    assert all(sum(len(rules[j][1]) for j in inc) == 5 for inc in incidence.values())
    return rules


def repeated_cuts():
    # One full three-copy right selection. Equal rows of the input are indexed occurrences.
    labels = list(product(range(1, 8), repeat=3))
    full = (1 << len(labels))-1
    merged, split = {}, {}
    columns = {}
    for axes in product(range(3), repeat=3):
        fiber = [0]*8
        for i, xs in enumerate(labels):
            y = sum((x >> a & 1) << j for j, (x, a) in enumerate(zip(xs, axes, strict=True)))
            fiber[y] |= 1 << i
        for f in range(2, 255, 2):
            essential = tuple(j for j in range(3) if any((f >> y ^ f >> (y ^ (1 << j))) & 1
                                                         for y in range(8)))
            types = tuple(a if j in essential else ("list", int(a == 2)) for j, a in enumerate(axes))
            cut = sum(fiber[y] for y in range(8) if f >> y & 1)
            cut = min(cut, full ^ cut)
            key = f, types
            assert merged.setdefault(key, cut) == cut
            victim = essential == (0,) and axes[0] == 0
            split[key, axes if victim else ()] = cut
            columns[cut] = essential
    old, new = Counter(split.values()), Counter(merged.values())
    lost = {cut for cut, price in new.items() if 2*price > max(new.values()) and 2*old[cut] <= max(old.values())}
    assert max(old.values()) == 9 and max(new.values()) == 4 and len(lost) == 8
    assert sum(2*p > max(old.values()) for p in old.values()) == 1
    assert {cut for cut, p in new.items() if 2*p > max(new.values())} == {
        cut for cut, essential in columns.items() if len(essential) == 1}
    for class_map in (split, merged):
        cuts = tuple(class_map.values())
        labels_at_scope = {tuple(c >> i & 1 for c in cuts) for i in range(len(labels))}
        assert len(labels_at_scope) == len(labels)
        try:
            parsed = recover_original([(range(1, len(cuts)+1), dict.fromkeys(labels_at_scope))],
                                      [labels_at_scope])
        except ValueError as exc:
            if class_map is merged or "partition the old sites" not in str(exc):
                raise
        else:
            assert class_map is merged and len(parsed.clauses) == 3
    n, relations, union, _, tables = repeated_tables(twin_rules(), copies=2)
    old_source = recover_original(relations, union)
    old_word = majority_word(old_source.clauses)
    assert n == 6 and len(old_source.clauses) == 8 and literal_score(old_source.clauses, old_word) == 0
    chosen = old_source.scope_choices(old_word, relations)
    assert len(chosen) == 16
    selected = [lookup[label] for label, (_, lookup) in zip(chosen, tables, strict=True)]
    assert set(selected) == {(7, 7)}
    for v in sorted(old_word):
        alternative = old_word | {v:1-old_word[v]}
        assert literal_score(old_source.clauses, alternative) == 0
        labels = old_source.scope_choices(alternative, relations)
        if labels[0] != chosen[0]:
            bits = tables[0][1][labels[0]]
            assert sum((7 ^ x).bit_count() for x in bits) == 1
            return (len(split), len(merged), len(old), len(lost), len(chosen)), bits
    raise AssertionError("every variable of the first scope must be present")


def held_out_native(chosen):
    # Four actual clauses from disjoint copies. Each of the first two has seven labels.
    # The remaining two carry 49 labels over each moving pair of labels.
    labels = tuple(product(range(1, 8), repeat=2))
    target = labels.index(chosen)
    order = [z for z in range(49) if z != target] + [target]
    groups = [((1 << 49)-1) << (49*z) for z in range(49)]
    full = (1 << (49**2))-1
    truth = [[xy[j//3] >> (j%3) & 1 for j in range(6)] for xy in labels]
    victim, = [j for j in range(6) if not truth[target][j]]
    axes = list(range(6))+[victim]
    # The two aliases use opposite members of the same old occurrence list in an ignored copy.
    singleton = [1 << (49*z+2) for z in range(49) if truth[z][victim]][:5]
    cube = [sum(singleton[j] for j in range(5) if mask >> j & 1) for mask in range(32)]
    training = [[set(), set()] for _ in axes]
    holdout = [[set(), set()] for _ in axes]
    permitted = [sum(groups[z] for z in range(49) if truth[z][j]) for j in axes]
    erased = {victim:singleton[0], 6:singleton[1]}

    def edge(i, bank, first, unchanged):
        optional = permitted[i] if bank == 0 else full ^ permitted[i]
        assert unchanged and not unchanged & ~optional
        if bank == 0 and erased.get(i) == unchanged:
            return None
        second = first ^ full ^ unchanged
        a, b = min(first, first ^ full), min(second, second ^ full)
        assert a != b
        return *sorted((a,b)), int((first != a) ^ (second != b))

    for i, j in enumerate(axes):
        prefix = 0
        for z in order:
            bank = 1-truth[z][j]
            for first in (0, prefix):
                training[i][bank].add(edge(i, bank, first, groups[z]))
            prefix ^= groups[z]
        assert prefix == full
        for z, t in combinations(range(49), 2):
            if truth[z][j] == truth[t][j]:
                bank = 1-truth[z][j]
                holdout[i][bank].add(edge(i, bank, groups[z], groups[z] | groups[t]))
        if i in erased:
            for value in cube[1:]:
                token = edge(i, 0, 0, value)
                if token is not None:
                    training[i][0].add(token)
    retained_rare = Counter()
    for i, other in ((victim, 6), (6, victim)):
        for value in cube:
            kept = edge(i, 0, value, erased[other])
            assert kept is not None and edge(other, 0, value, erased[other]) is None
            if kept not in training[i][0] and kept not in holdout[i][0]:
                holdout[i][0].add(kept)
                retained_rare[i] += 1
    assert sorted(retained_rare.values()) == [15,15]

    rng = Random(955123)
    sites = sorted({x for arms in training for arm in arms for a, b, _ in arm for x in (a,b)})
    ids = rng.sample(range(1, 5*len(sites)), len(sites))
    names = {x:v if rng.randrange(2) else -v for x, v in zip(sites, ids, strict=True)}
    pivots = [rng.randrange(2) for _ in axes]
    def hide(arms):
        signed = []
        for i, pair in enumerate(arms):
            def rename(token):
                a,b,h = token
                x,y = names[a], names[b]
                return *sorted((abs(x),abs(y))), h ^ (x < 0) ^ (y < 0)
            sides = [frozenset(map(rename, arm)) for arm in pair]
            signed.append(tuple(sides[::-1] if pivots[i] else sides))
        return signed

    received, held_out = hide(training), hide(holdout)
    choices = [truth[target][j] ^ gauge for j, gauge in zip(axes, pivots, strict=True)]
    active = set().union(*(arms[b] for arms, b in zip(received, choices, strict=True)))
    bits = consistent(active, set(map(abs, names.values())))
    assert bits is not None
    verified = 0
    for train, test, b in zip(received, held_out, choices, strict=True):
        assert train[b].isdisjoint(test[b])
        for x, y, h in test[b]:
            assert bits[x] ^ bits[y] == 1 ^ h
            verified += 1
    return (len(sites), verified, sum(retained_rare.values()),
            supported_native(held_out, bits, frames_per_query=9,
                             baseline_reader=partial(overlap_numbered_word, repetitions=4),
                             extra_reader=partial(twin_numbered_word, repetitions=4)))


if __name__ == "__main__":
    print("signed predicate pairs, minimum distance", predicate_distances())
    for e in (F(1, 8), F(1, 2**25)):
        print("noise, retained marker fraction, stars, old/new classes, parents, children, means, pure parents",
              e, conditioned_banks(e, False), conditioned_banks(e, True))
    counts, chosen = repeated_cuts()
    print("split/merged columns, cuts, lost axes, recovered scopes, chosen old bits", counts, chosen)
    print("training sites, unseen active edges, alias-specific edges and literal words", held_out_native(chosen))
