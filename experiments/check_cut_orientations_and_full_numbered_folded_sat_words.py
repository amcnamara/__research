"""Independent quotient-cut prices, signed gauge replay, and complete native scores."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from connected_five_clause_folded_sat_fixture import marked_counts, numbered_rows, path_inventory
from measured_cuts_on_the_numbered_folded_sat_quotient import fit_measured_cuts
from replaying_cut_orientations_on_the_numbered_folded_quotient import (
    IndexedNativeWord, audit_numbered_cut, heaviest_parity_certificate,
    price_orientations, quartet_loss, repeated_bank_counts,
)
from weak_starts_from_the_signed_pivot_pair_quotient import received_pivot_quotient


def finite_orientation_prices():
    rng = Random(58019)
    total = 0
    for _ in range(160):
        n = rng.randint(4, 11)
        raw = {v: rng.randrange(2) for v in range(n)}
        labels = defaultdict(list)
        for v in raw:
            labels[rng.randrange(5)].append(v)
        pieces = tuple(map(tuple, labels.values()))
        tables = defaultdict(Counter)
        for _ in range(10):
            scope = tuple(sorted(rng.sample(range(n), 4)))
            tables[scope][rng.randrange(2)] += rng.randint(1, 19)
        # A repeated endpoint cancels in a parity even before any piece flips.
        tables[(0, 0, 1, 2)][rng.randrange(2)] += 7
        result = price_orientations(tables, pieces, raw)
        prices = []
        for z in product((0, 1), repeat=len(pieces)):
            word = {v: raw[v] ^ bit for piece, bit in zip(pieces, z) for v in piece}
            prices.append(quartet_loss(tables, word))
        assert 2 * sum(prices) == len(prices) * result.doubled_fair_cost
        assert result.loss == quartet_loss(tables, result.word)
        assert min(prices) <= result.loss <= result.doubled_fair_cost // 2
        total += len(prices)
    try:
        price_orientations({(0, 1, 2, 3): {0: 1}}, [(0, 1, 2), (2, 3)],
                           dict.fromkeys(range(4), 0))
    except ValueError:
        pass
    else:
        raise AssertionError("overlap received two independent flips")
    ratios = [Fraction(min(a, b), h) for a in range(16) for b in range(16)
              if (h := a*b + (15-a)*(15-b))]
    assert max(ratios) == Fraction(11, 137)
    return total, len(ratios)


def literal_loss(rows, word):
    return sum(not any(word[abs(lit)] ^ (lit < 0) for lit in row) for row in rows)


def two_gauges():
    original = numbered_rows(path_inventory(2, 3, seed=7411), 4)
    summaries = []
    for decorated in (False, True):
        _, _, blocks = print_native(original, decorated)
        printed = [row for block in blocks for row in block]
        Random(2607).shuffle(printed)
        _, _, mapping, checks, _, _ = received_pivot_quotient(printed)
        rng = Random(7413)
        flipped = {v for v in sorted(abs(mapping[u]) for u in checks.sampler.names)
                   if rng.getrandbits(1)}
        assert len(flipped) == 66
        baseline = None
        for switched in (False, True):
            seen = [tuple(-lit if switched and abs(lit) in flipped else lit for lit in row)
                    for row in printed]
            def from_counts(table):
                fit = fit_measured_cuts(table, 15)
                return fit.pieces, fit.word
            results = []
            for all_pairs, canonical in ((False, False), (True, False), (True, True)):
                audit, errors, outputs, ordinary = audit_numbered_cut(
                    seen, from_counts, all_pairs=all_pairs, canonical_frame=canonical)
                actual = tuple(literal_loss(seen, word) for word, _ in outputs)
                assert actual == tuple(cost for _, cost in outputs)
                assert ordinary == 1440 and 3*ordinary == 32*135
                if all_pairs:
                    assert errors == audit.loss == 120
                    assert actual == ((0, 0) if canonical else (4, 4))
                else:
                    assert (audit.loss, actual) == (0, (188, 188) if switched else (72, 72))
                if canonical:
                    if switched:
                        for (old, _), (new, _) in zip(baseline, outputs):
                            assert old.keys() == new.keys()
                            assert all(new[v] == (old[v] ^ (v in flipped)) for v in old)
                    else:
                        baseline = outputs
                results.append((audit.loss, errors, actual))
            summaries.append((len(seen), switched, results))
    return summaries


def literal_frame_totals(indexed):
    """Check real numbered rows in the first/last copies, then sum the fixed-frame mass."""
    begin = total = actual_rows = 0
    for frame, end in zip(indexed.frames, indexed.ends):
        repeated_losses = []
        for p in sorted({begin, end - 1}):
            pivot = indexed.first + p
            old = [(pivot if j < 30 else -pivot, frame[j], frame[j+1])
                   for j in range(0, 60, 2)]
            root, _, blocks = print_native(old, indexed.decorated)
            def translate(name):
                if name < root:
                    return name
                if name == root:
                    return indexed.anchor
                return indexed.anchor + p * 30 * indexed.stride + name - root
            losses = 0
            for block in blocks:
                for clause in block:
                    losses += all(indexed.bit(translate(abs(lit))) == (lit < 0) for lit in clause)
                    actual_rows += 1
            repeated_losses.append(losses)
        assert len(set(repeated_losses)) == 1
        total += (end-begin) * repeated_losses[0]
        begin = end
    assert total == indexed.cost
    return actual_rows


def growing_block():
    results = []
    for k in (2, 4, 8):
        inv = path_inventory(k, 4096, seed=7411)
        copies = 450
        cyclic = marked_counts(inv, copies)
        full = repeated_bank_counts(inv, copies)
        pivots = copies*sum(repeats for _, repeats in inv)
        assert {scope: Counter({t: 225*n for t, n in w.items()})
                for scope, w in cyclic.items()} == full
        graph = nx.Graph()
        for scope in full:
            graph.add_edges_from(combinations(scope, 2))
        block = max(map(len, nx.biconnected_components(graph)))
        assert block >= 30*(2*k-1)

        # The independent audit takes the parent's solved pieces, not its native scores.
        fit = fit_measured_cuts(cyclic, 3*(pivots.bit_length()-1))
        audit = price_orientations(full, fit.pieces, fit.word)
        high, bound = heaviest_parity_certificate(full)
        assert quartet_loss(full, high) <= bound
        assert 880*bound < 137*225*pivots
        actual_rows = 0
        scores = []
        for base in (audit.word, high):
            orientations = []
            for flip in (0, 1):
                raw = {v: bit ^ flip for v, bit in base.items()}
                complete = [IndexedNativeWord(inv, copies, raw, d) for d in (False, True)]
                assert complete[0].cost == complete[1].cost
                assert 32*complete[0].cost < 3*30*pivots
                actual_rows += sum(literal_frame_totals(w) for w in complete)
                orientations.append(complete[0].cost)
            scores.append(tuple(orientations))
        results.append((k, pivots, block, audit.loss, bound, scores, actual_rows))

    for k in (2, 3, 5, 8):
        for heavy, threshold in ((7, 440), (17, 880)):
            inv = path_inventory(k, heavy, seed=8031)
            full = repeated_bank_counts(inv, 1)
            word, bound = heaviest_parity_certificate(full)
            mass = sum(w.total() for w in full.values())
            assert threshold*bound < 137*mass and quartet_loss(full, word) <= bound
    return results


if __name__ == "__main__":
    print("exhaustive signed piece orientations and sharp positive-denominator bank ratios",
          finite_orientation_prices())
    print("materialized native clauses, extent of the switch and complete scores", two_gauges())
    print("cores, pivots, block, paid comparisons, heavy cap, both costs and literal checks",
          growing_block())
