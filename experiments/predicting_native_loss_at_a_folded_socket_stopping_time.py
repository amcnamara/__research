"""Native loss conditional on the signed socket positions inspected by a stopped sweep."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import prod
from random import Random

from first_polarized_fill_on_received_folded_socket_marks import first_entry, score_at_stop
from signed_closure_and_full_scores_on_complement_paired_socket_blocks import marked_slots


def sum_tails(probabilities):
    """Integer numerators for Pr(count >= h), including h=0 and the final zero."""
    weights = [1]
    for p in probabilities:
        yes, total = p.numerator, p.denominator
        next_weights = [0] * (len(weights) + 1)
        for h, w in enumerate(weights):
            next_weights[h] += w * (total - yes)
            next_weights[h + 1] += w * yes
        weights = next_weights
    tails = [0] * (len(weights) + 1)
    for h in range(len(weights) - 1, -1, -1):
        tails[h] = weights[h] + tails[h + 1]
    return tails


def mean_minimum(left, right, size, known_left=0, known_right=0):
    mass = sum(left[h-known_left] * right[h-known_right] for h in range(1, size+1))
    return Fraction(mass, left[0] * right[0])


def block_mean(probabilities, unseen, observed):
    rows = [probabilities[i]*probabilities[i+1] for i in range(0, 60, 2)]
    plus, minus = rows[:15], rows[15:]
    total = unseen * mean_minimum(sum_tails(plus), sum_tails(minus), 15)
    plus_omit = [sum_tails(plus[:i] + plus[i+1:]) for i in range(15)]
    minus_omit = [sum_tails(minus[:i] + minus[i+1:]) for i in range(15)]
    for (i, j, hit_plus, hit_minus), count in observed.items():
        total += count * mean_minimum(plus_omit[i], minus_omit[j], 15, hit_plus, hit_minus)
    return total


def stopped_means(lift, word, seen):
    """Use only the tagged positions, the named word and the signed residual stocks."""
    assert len(lift.queried) == 4*len(seen)
    stocks = {}
    for (typ, sign), deck in lift.decks.items():
        local = (word >> lift.offsets[typ]) & ((1 << lift.clones)-1)
        ones = deck.remaining_ones(local)
        raw_one = Fraction(ones, deck.left) if deck.left else Fraction(0)
        stocks[typ, sign] = 1-raw_one if sign else raw_one

    observed = defaultdict(Counter)
    totals = Counter()
    for j in seen:
        block = j // lift.copies
        frame = lift.frames[block]
        slots = marked_slots(j)
        truths = [((word >> lift.queried[j, s]) & 1) ^ (frame[s] < 0) for s in slots]
        i, k = divmod(j % 225, 15)
        totals[block] += 1
        for flip in range(2):
            plus = truths[0] == truths[1] == flip
            minus = truths[2] == truths[3] == flip
            observed[block, flip][i, k, int(plus), int(minus)] += 1

    result = [Fraction(0), Fraction(0)]
    for block, frame in enumerate(lift.frames):
        literal_ones = [stocks[abs(lit), lit < 0] for lit in frame]
        for flip in range(2):
            false = literal_ones if flip else [1-p for p in literal_ones]
            result[flip] += block_mean(false, lift.copies-totals[block], observed[block, flip])
    return tuple(result)


def literal_pivot_check():
    """Two rows in each bank at all 256 literal words, with heterogeneous chances."""
    probs = [Fraction(i, 9) for i in (1, 2, 4, 5, 7, 8, 6, 3)]
    checked = 0
    for values in (probs, [1-p for p in probs]):
        for known in (None, (0, 0), (0, 1), (1, 0), (1, 1)):
            fresh = values if known is None else values[2:4] + values[6:8]
            total = Fraction(0)
            for bits in product(range(2), repeat=len(fresh)):
                mass = prod(p if x else 1-p for p, x in zip(fresh, bits))
                hits = [bits[i]*bits[i+1] for i in range(0, len(bits), 2)]
                if known is None:
                    cost = min(sum(hits[:2]), sum(hits[2:]))
                else:
                    cost = min(known[0]+hits[0], known[1]+hits[1])
                total += mass*cost
                checked += 1
            p = [fresh[i]*fresh[i+1] for i in range(0, len(fresh), 2)]
            k = len(p)//2
            assert total == mean_minimum(sum_tails(p[:k]), sum_tails(p[k:]), 2,
                                         *(known or (0, 0)))
    return checked


def adaptive_deck_check():
    """Enumerate four shared pools, an adaptive named observation and its stopped word."""
    totals = defaultdict(lambda: [0, 0, 0])
    for columns in product(permutations(range(3)), repeat=4):
        first = columns[0][0]
        row = 1 + first % 2
        second = columns[1][row]
        observations = [(0, 0, first), (1, row, second)]
        if (row+second) % 2:
            observations += [(j, row, columns[j][row]) for j in (2, 3)]
        hist = tuple(observations)
        bits = adaptive_word(hist)
        bucket = totals[hist]
        bucket[0] += 1
        for j in range(3):
            literal = [bits[s][columns[s][j]] ^ ((j+s)//2 % 2) for s in range(4)]
            for flip in range(2):
                bucket[1+flip] += int(all(v == flip for v in literal))
    for hist, (count, m0, m1) in totals.items():
        bits = adaptive_word(hist)
        known = {(s, row): v for s, row, v in hist}
        remaining = [set(range(3)) - {v for s0, _, v in hist if s0 == s} for s in range(4)]
        for flip, actual in enumerate((m0, m1)):
            mean = Fraction(0)
            for row in range(3):
                chances = []
                for s in range(4):
                    labels = [known[s, row]] if (s, row) in known else remaining[s]
                    wanted = flip ^ ((row+s)//2 % 2)
                    chances.append(Fraction(sum(bits[s][v] == wanted for v in labels), len(labels)))
                mean += mean_minimum(sum_tails([chances[0]*chances[1]]),
                                     sum_tails([chances[2]*chances[3]]), 1)
            assert mean == Fraction(actual, count)
    return sum(v[0] for v in totals.values()), 2*len(totals)


def adaptive_word(history):
    seed = 7
    for s, row, v in history:
        seed = 109*seed + 9*s + 3*row + v
    rng = Random(seed)
    return [[rng.randrange(2) for _ in range(3)] for _ in range(4)]


def actual_stops():
    fixtures = (
        (2620, 1, (16072712428, 16072712186)),
        (2680, 3, (15971410202, 15971409451)),
        (2685, 13, (16129845006, 16129844747)),
        (2703, 16, (16199078423, 16199079603)),
        (2705, 3, (16446535921, 16446535854)),
    )
    for seed, stop, hundredths in fixtures:
        lift, word, _, t, hit, _, _, seen = first_entry(seed, stop)
        assert hit and t == stop
        means = stopped_means(lift, word, seen)
        scores, clauses = score_at_stop(lift, word, seen, 19233+seed)
        assert tuple(round(100*mu) for mu in means) == hundredths
        if seed == 2620:
            cutoff = Fraction(45*lift.pivots, 16)
            assert min(means) > cutoff and scores[1] < cutoff < scores[0]
        yield seed, len(seen), tuple(round(m, 2) for m in map(float, means)), scores, clauses


if __name__ == "__main__":
    print("literal bank assignments and adaptive layouts/transcript orientations",
          literal_pivot_check(), adaptive_deck_check(), flush=True)
    for receipt in actual_stops():
        print("first-entering seed, queried pivots, predicted/observed totals, private clauses",
              receipt, flush=True)
