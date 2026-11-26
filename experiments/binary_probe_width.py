"""Check dependent block transition sums and the one-block kernel bound."""
from itertools import combinations
from random import Random


def next_row(row, matrix):
    result = 0
    for i, value in enumerate(matrix):
        if (row >> i) & 1:
            result ^= value
    return result


def run(row, choices, word):
    for lookup, bit in zip(choices, word):
        row = next_row(row, lookup[bit])
    return row


def words_with_counter(g):
    words = []
    for triple in combinations(range(g), 3):
        data = tuple(int(i in triple) for i in range(g))
        # Include deterministic witnesses for the counter's state (five one-hot wires).
        total = 0
        trace = []
        for bit in data:
            total = min(4, total + bit)
            trace.extend(int(total == j) for j in range(5))
        words.append(data + tuple(trace))
    return words


def main():
    rng = Random(2651)
    evaluations = 0
    comparisons = 0
    for width in (1, 2, 3):
        words = words_with_counter(4)
        m = len(words)
        for _ in range(32):
            choices = [[tuple(rng.randrange(1 << width) for _ in range(width))
                        for bit in range(2)] for _ in words[0]]
            for v in range(1, 1 << width):
                table = [run(v, choices, word) for word in words]
                zeros = 0
                for subset in range(1, 1 << m):
                    result = 0
                    for j, value in enumerate(table):
                        if (subset >> j) & 1:
                            result ^= value
                    zeros += (result == 0)
                    evaluations += 1
                assert zeros >= (1 << (m-width))-1
            # Two blocks with possibly dependent choices inside each individual probe.
            s, t = [rng.sample(words, rng.randint(1,m)) for _ in range(2)]
            left = 0
            for word in s:
                left ^= run(1, choices, word)
            fast = 0
            for word in t:
                fast ^= run(left, choices, word)
            slow = 0
            for one in s:
                for two in t:
                    slow ^= run(1, choices*2, one+two)
            assert slow == fast
            comparisons += 1
    print(f'{evaluations} nonempty subset transitions and {comparisons} composed block sums')


if __name__ == '__main__':
    main()
