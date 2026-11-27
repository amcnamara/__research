"""Exact closed walks and direct projective measurements for the clock construction."""

from fractions import Fraction
from itertools import combinations, product


def clock(r):
    colors = (0, *range(1, r + 1), 0, *range(r, 0, -1))
    size = 1 << (len(colors) - 1).bit_length()
    transitions = []
    for color in range(r + 1):
        row = [(i, 0) for i in range(size)]
        for i, edge_color in enumerate(colors):
            if edge_color == color:
                j = (i + 1) % len(colors)
                row[i], row[j] = (j, int(j == 0)), (i, -int(j == 0))
        transitions.append(row)
    return transitions


def closed_walks(transitions, word):
    windings = []
    for start in range(len(transitions[0])):
        position = start
        winding = 0
        for color in word:
            position, crossing = transitions[color][position]
            winding += crossing
        if position == start:
            windings.append(winding)
    return windings


def direct_loss(transitions, twist):
    # Average pure clock inputs. Keep the unnormalized projected vectors exactly.
    size = len(transitions[0])
    tested = (0, *range(1, len(transitions)), 0)
    probability = Fraction(0)
    for start in range(size):
        for outcomes in product((-1, 1), repeat=len(tested)):
            if outcomes[0] != 1 or outcomes[-1] != -1:
                continue
            vector = [int(i == start) for i in range(size)]
            for color, sign in zip(tested, outcomes):
                doubled_projection = vector.copy()
                for i, (j, crossing) in enumerate(transitions[color]):
                    phase = twist if crossing else 1
                    doubled_projection[j] += sign * phase * vector[i]
                vector = doubled_projection
            probability += Fraction(sum(a * a for a in vector), size * 4**len(tested))
    return probability / len(transitions)


def main():
    short_checks = terms = direct_checks = 0
    for r in range(2, 8):
        transitions = clock(r)
        size = len(transitions[0])
        if r == 2:
            for length in range(6):
                for word in product(range(r + 1), repeat=length):
                    assert not any(closed_walks(transitions, word))
                    short_checks += 1
            assert closed_walks(transitions, (0, 1, 0, 1)) == [0] * 4
            assert closed_walks(transitions, (0, 2, 0, 2)) == [0] * 4
        trace_sum = {1: 0, -1: 0}
        for length in range(r + 1):
            for subset in combinations(range(1, r + 1), length):
                windings = closed_walks(transitions, (0, *subset, 0, *reversed(subset)))
                winding_starts = sum(abs(w) for w in windings)
                assert all(abs(w) <= 1 for w in windings)
                assert (winding_starts > 0) == (length == r)
                trace_sum[1] += len(windings)
                trace_sum[-1] += len(windings) - 2 * winding_starts
                terms += 1
        losses = {}
        for twist in (-1, 1):
            correlation = Fraction(trace_sum[twist], size * 2**r)
            losses[twist] = (1 - correlation) / (4 * (r + 1))
            if r <= 5:
                assert losses[twist] == direct_loss(transitions, twist)
                direct_checks += 1
            if r == 2:
                assert losses[twist] == Fraction(7 - twist, 192)
        assert losses[-1] - losses[1] == Fraction(winding_starts, 2**(r + 1) * size * (r + 1))
    print(f"{short_checks} short words, {terms} channel terms, {direct_checks} direct losses passed")


if __name__ == "__main__":
    main()
