"""Check the microscopic zero-energy paths and stationary exit counts for one row."""

from collections import Counter, deque
from fractions import Fraction
from itertools import combinations


def control():
    # 0,1,2 are the data. 3,4,5 are intermediate terminals, 6..14 are private centers.
    ends = list(combinations(range(3), 2))
    for i in range(3):
        ends.extend([(i,i+3), (i+3,15)])  # fixed-zero reference at site 15

    def bit(word, i):
        return (word >> i) & 1

    def ground(word):
        return all(bit(word, c) in (bit(word, x), bit(word, y)) for c,(x,y) in enumerate(ends, 6))

    words = {word for word in range(1 << 15) if ground(word)}
    counts = Counter(word & 7 for word in words)
    assert [counts[(1 << k)-1] for k in range(4)] == [125,400,320,64]
    seed = min(word for word in words if (word & 7) == 1)
    distance = {seed: 0}
    todo = deque([seed])
    while todo:
        word = todo.popleft()
        for i in range(15):
            new = word ^ (1 << i)
            if new in words and new not in distance:
                distance[new] = distance[word]+1
                todo.append(new)
    assert distance.keys() == words
    # Construct rather than search a valid zero-barrier path between supplied words.
    for start in sorted(words)[::29]:
        for end in sorted(words)[::73]:
            word = start
            steps = 0
            for i in range(6):
                if bit(word, i) != bit(end, i):
                    for c,(x,y) in enumerate(ends, 6):
                        if i in (x,y):
                            stationary = y if i == x else x
                            if bit(word,c) != bit(word,stationary):
                                word ^= 1 << c
                                steps += 1
                                assert word in words
                    word ^= 1 << i
                    steps += 1
                    assert word in words
            for c in range(6,15):
                if bit(word,c) != bit(end,c):
                    word ^= 1 << c
                    steps += 1
                    assert word in words
            assert word == end and steps <= 6 + 3*len(ends)
    dummy = [w for w in words if (w & 7) == 1]
    overlap = [sum((w ^ (1 << i)) in words for w in dummy) for i in range(3)]
    for copies in (1,2,8,64):
        exit_probability = sum(Fraction(c,400)**copies for c in overlap) / (3+12*copies)
        neighbor_ratio = sum(Fraction(counts[1 ^ (1 << i)],400)**copies for i in range(3))
        assert exit_probability <= neighbor_ratio <= 3*Fraction(4,5)**copies
    return len(words), max(distance.values()), overlap


if __name__ == "__main__":
    print("connected zero-energy words, eccentricity of a dummy lift, and microscopic boundary counts", control())
