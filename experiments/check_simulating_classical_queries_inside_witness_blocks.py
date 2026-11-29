"""Exact visible and private transcript laws for adaptively interleaved conditional blocks."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

from named_witnesses_on_composed_cubic_defects import PATTERNS, incidence
from simulating_classical_queries_inside_witness_blocks import BlockLaws, OnlineBlock


def majority_laws():
    zero = []
    for word in range(16):
        score = word.bit_count() + (word & 1)
        zero.append((2 if word & 1 else 1) if score == 2 else 0)
    return BlockLaws(zero, zero[::-1])


def schedule(seed, history, masks):
    depth = len(history)
    key = seed + 17
    for edge, site, value in history:
        key = (137 * key + 31 * edge + 13 * site + value) % 65537
    if depth >= 8 or (depth >= 3 and key % 9 == 0):
        return None
    if history and key % 11 == 0:
        return history[key % depth][:2]
    choices = [(e, j) for e, mask in enumerate(masks) for j in range(4) if not mask >> j & 1]
    return choices[key % len(choices)] if choices else None


def flagged_outcomes(law, mask, values, site, flag, label):
    """Transition probabilities, retaining whether the outer query has been made."""
    if mask >> site & 1:
        return [(values >> site & 1, flag, F(1))]
    unknown, residual = law.split(mask, values, site)
    outcomes = []
    if flag:
        reveal = F(1)
    else:
        total = sum(unknown)
        outcomes.extend((v, False, unknown[v] / total) for v in (0, 1) if unknown[v])
        reveal = unknown[2] / total
    if reveal:
        weights = residual[label]
        outcomes.extend((v, True, reveal * weights[v] / sum(weights))
                        for v in (0, 1) if weights[v])
    assert sum(p for _, _, p in outcomes) == 1
    return outcomes


def check_tree(law, labels, seed, stats):
    count = len(labels)
    events = Counter()

    def walk(history, masks, values, flags):
        # Independent oracle calculation by summing full atom probabilities.
        local = [tuple(sum(p for word, p in enumerate(table) if word & mask == value)
                       for table in law.laws) for mask, value in zip(masks, values)]
        common = list(map(min, local))
        direct = prod(p[label] for p, label in zip(local, labels))
        assert sum(flags.values()) == direct
        for key in range(1 << count):
            want = prod((p[label] - q if key >> i & 1 else q)
                        for i, (p, label, q) in enumerate(zip(local, labels, common)))
            assert flags.get(key, 0) == want
            stats["exact joint prefix and private reveal-mask probabilities"] += 1
        query = schedule(seed, history, masks)
        if query is None:
            events["stops"] += direct
            return
        edge, site = query
        previous = masks[edge].bit_count()
        fresh = not masks[edge] >> site & 1
        if not fresh:
            stats["visible repeated queries"] += 1
        events["inner"] += direct * fresh
        children = [defaultdict(F), defaultdict(F)]
        for key, prob in flags.items():
            old = bool(key >> edge & 1)
            for value, now, chance in flagged_outcomes(
                    law, masks[edge], values[edge], site, old, labels[edge]):
                children[value][key | (int(now) << edge)] += prob * chance
                if now and not old:
                    events["reveals"] += prob * chance
                    if previous == 0:
                        events["early"] += prob * chance
        for value, outcomes in enumerate(children):
            if not outcomes:
                continue
            child_masks, child_values = list(masks), list(values)
            child_masks[edge] |= 1 << site
            child_values[edge] |= value << site
            a, b = local[edge]
            c, d = law.masses(child_masks[edge], child_values[edge])
            if (a - b) * (c - d) < 0:
                stats["strict reversals of the smaller prefix likelihood"] += 1
            if min(c, d) == 0:
                stats["reachable prefixes of zero common mass"] += 1
            walk(history + ((edge, site, value),), child_masks, child_values, outcomes)

    walk((), [0] * count, [0] * count, {0: F(1)})
    assert events["stops"] == 1
    assert events["early"] <= F(count, 5)
    assert events["reveals"] - events["early"] <= events["inner"] / 2
    stats["stopped-tree expected early and late query inequalities"] += 1


def check_real_engine(law, stats):
    rng = Random(13213)
    for trial in range(256):
        labels = (trial & 1, trial >> 1 & 1)
        calls = [0, 0]

        def query(i):
            calls[i] += 1
            return labels[i]

        blocks = [OnlineBlock(law, lambda i=i: query(i), rng) for i in range(2)]
        sequence = list(product(range(2), range(4)))
        rng.shuffle(sequence)
        for edge, site in sequence + sequence:
            value = blocks[edge].read(site)
            assert value == blocks[edge].values >> site & 1
        for i, block in enumerate(blocks):
            assert calls[i] == 1 and law.laws[labels[i]][block.values] > 0
            stats["completed rational draws with exactly one paid label"] += 1


def cubic_projection(law, stats):
    stars = incidence(4, tuple(combinations(range(4), 2)))
    charge = (0, 1, 1, 1)
    prior = []
    for source in range(64):
        failed = [v for v, star in enumerate(stars)
                  if (sum(source >> e & 1 for e in star) + charge[v]) % 2]
        if len(failed) == 1:
            prior.append((source, failed[0]))
    assert len(prior) == 32
    atoms = [[(word, int(p * 5)) for word, p in enumerate(table) if p] for table in law.laws]
    bins = defaultdict(Counter)
    for source, vertex in prior:
        for sampled in product(*(atoms[source >> e & 1] for e in range(6))):
            observed = sum((word & 1) << e for e, (word, _) in enumerate(sampled))
            bins[observed][vertex] += prod(weight for _, weight in sampled)
            stats["weighted full block tuples at a unique cubic defect"] += 1
    for observed in range(64):
        predicted = Counter()
        for source, vertex in prior:
            errors = (observed ^ source).bit_count()
            predicted[vertex] += 2**errors * 3**(6 - errors)
        assert bins[observed] == predicted
    weight = len(prior) * 5**6
    best = F(sum(max(bin_.values()) for bin_ in bins.values()), weight)
    assert best == F(159, 625)
    print(f"K4, one true query per block: optimal vertex success {best}, expected reveals 6/5")

    # Revisit one incident block of the most likely defect. Its address depends
    # on all earlier replies. Compare exact posterior decisions for full names.
    cells = [next(i for i, pat in enumerate(PATTERNS)
                  if all(a == "*" or int(a) == word >> j & 1 for j, a in enumerate(pat)))
             for word in range(16)]
    revisit = {}
    for observed, posterior in bins.items():
        vertex = max(range(4), key=lambda v: posterior[v])
        edge = stars[vertex][(observed.bit_count() + vertex) % 3]
        site = 1 + ((observed >> edge) % 3)
        revisit[observed] = edge, site
    one_probe_names = defaultdict(Counter)
    by_name = defaultdict(Counter)
    twice_revisited = defaultdict(Counter)
    checked = defaultdict(F)
    new_reveals = F(0)
    eighth_reveals = F(0)
    for source, vertex in prior:
        supports = [[(w, int(p * 5)) for w, p in enumerate(law.laws[source >> e & 1]) if p]
                    for e in range(6)]
        for sample in product(*supports):
            words, weights = zip(*sample)
            observed = sum((w & 1) << e for e, w in enumerate(words))
            edge, site = revisit[observed]
            answer = words[edge] >> site & 1
            name = (vertex, tuple(cells[words[e]] for e in stars[vertex]))
            one_probe_names[observed][name] += prod(weights)
            by_name[observed, answer][name] += prod(weights)
            last_site = 1 + (site + answer) % 3
            last_answer = words[edge] >> last_site & 1
            twice_revisited[observed, answer, last_answer][name] += prod(weights)
        for observed, (edge, site) in revisit.items():
            value = observed >> edge & 1
            other = prod(law.masses(1, observed >> i & 1)[source >> i & 1]
                         for i in range(6) if i != edge)
            next_masses = [law.masses(1 | (1 << site), value | (outcome << site))
                           for outcome in (0, 1)]
            new_reveals += (min(law.masses(1, value)) - sum(min(p) for p in next_masses)) * other
            for answer, pair in enumerate(next_masses):
                checked[observed, answer] += other * pair[source >> edge & 1]
                last_site = 1 + (site + answer) % 3
                assert last_site != site
                last_mask = 1 | (1 << site) | (1 << last_site)
                values = value | (answer << site)
                last_common = sum(min(law.masses(last_mask, values | (v << last_site)))
                                  for v in (0, 1))
                eighth_reveals += (min(pair) - last_common) * other
    for key, posterior in by_name.items():
        assert checked[key] / len(prior) == F(sum(posterior.values()), weight)
    named_rates = [F(sum(max(p.values()) for p in counters.values()), weight)
                   for counters in (one_probe_names, by_name, twice_revisited)]
    extra = new_reveals / len(prior)
    last_extra = eighth_reveals / len(prior)
    assert extra == 0 and 0 < last_extra < 1 and named_rates[1] == F(711, 15625)
    assert 0 < named_rates[0] <= named_rates[1] <= named_rates[2] < best
    print("Six, seven, eight reads: optimal full-name success", ", ".join(map(str, named_rates)))
    print(f"Additional reveals on the two adaptive revisits: {extra}, {last_extra}")
    stats["joint transcript masses after the adaptive cubic revisit"] += len(checked)


def main():
    stats = Counter()
    law = majority_laws()
    for i in range(4):
        assert law.masses(1 << i, 1 << i) == (F(2, 5), F(3, 5))
    # A full conditional draw after revealing would double-count the shared part.
    unknown, residual = law.split(0, 0, 0)
    assert unknown == (F(2, 5), F(2, 5), F(1, 5))
    assert unknown[1] + unknown[2] * F(2, 5) == F(12, 25) != F(2, 5)
    assert residual[0][1] == 0
    for count in (1, 2, 3):
        for labels in product((0, 1), repeat=count):
            for seed in range(6):
                check_tree(law, labels, seed, stats)
    assert stats["strict reversals of the smaller prefix likelihood"] > 0
    check_real_engine(law, stats)
    cubic_projection(law, stats)
    for name, value in stats.items():
        print(value, name)


if __name__ == "__main__":
    main()
