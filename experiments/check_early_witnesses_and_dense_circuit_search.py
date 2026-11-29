"""Check lexicographic transcript decoding and the deterministic dense-block reduction."""

from collections import Counter
from itertools import product
from math import isqrt
from random import Random

from early_failed_rows_on_a_succinct_dense_ring import EarlyRing, failed_label
from early_witnesses_and_dense_circuit_search import choose_with_dense_finder, copies_for_row_exponent, decode_group


MODES = (("raw", 1), ("bare", 19), ("decorated", 25))


def genuine(ring, label, mode, anchor):
    if mode == "raw":
        return all(literal > 0 for literal in ring.source_row(label))
    decorated = mode == "decorated"
    return not any(ring.optimal_bit(abs(lit), decorated, anchor) == (lit > 0)
                   for lit in ring.native_row(label, decorated))


def robust_groups(stats):
    rng = Random(7801)
    for m in (0, 1, 3, 8, 30, 101):
        k = 1 << m
        for p, q in ((1, 1), (1, 2), (2, 3), (1, 4), (4, 5)):
            copies = copies_for_row_exponent(m, p, q)
            for least in (None, 0, k-1, rng.randrange(k)):
                ring = EarlyRing(m, lambda x: least is not None and x >= least and (x-least)%3 == 0, copies)
                group = k if least is None else least
                for mode, width in MODES:
                    rows = ring.rows*width
                    assert rows**(q-p) <= copies**q
                    for anchor in ((0,) if mode == "raw" else (0, 1)):
                        for offset in {0, copies-1, rng.randrange(copies)}:
                            label = failed_label(group*copies+offset, mode, anchor)
                            assert genuine(ring, label, mode, anchor)
                            assert decode_group(ring, label, mode, anchor) == least
                            stats["large binary-index robust lexicographic witness rows"] += 1


def adaptive_transcripts(stats):
    rng = Random(991)
    for trial in range(48):
        # Rows at the three successive depths are genuinely different functions
        # of all earlier oracle answers. Each four-bit mask is an actual SAT query on two bits.
        tree = [[rng.randrange(16) for _ in range(1<<step)] for step in range(3)]
        tree[1] = [0, 15] if trial % 2 else [15, 0]
        history = 0
        for step in range(3):
            history = 2*history + int(tree[step][history] == 0)
        def valid(seed):
            path = seed >> 6
            prefix = 0
            for step in range(3):
                answer = path >> (2-step) & 1
                witness = seed >> (2*step) & 3
                if answer == 0 and not (tree[step][prefix] >> witness & 1):
                    return False
                prefix = 2*prefix + answer
            return True
        good = [seed for seed in range(512) if valid(seed)]
        assert good and good[0] >> 6 == history
        ring = EarlyRing(9, valid, copies_for_row_exponent(9, 1, 2))
        for mode, width in MODES:
            budget = isqrt(ring.rows*width)
            assert 1 <= budget <= ring.copies
            for rank in (1, max(1, budget//2), budget):
                label = failed_label(good[0]*ring.copies+rank-1, mode)
                assert genuine(ring, label, mode, 0) and decode_group(ring, label, mode) >> 6 == history
                stats["rank-band adaptive oracle transcripts decoded from genuine rows"] += 1
        stats["certified and infeasible full answer/witness transcripts"] += 512


def fixed_rank(stats):
    for m in range(4):
        k = 1 << m
        for table in range(1<<k):
            ring = EarlyRing(m, lambda y: table >> y & 1)
            for mode, width in MODES:
                label = failed_label(k, mode)
                observed = sum(genuine(ring, i, mode, 0) for i in range(label+1))
                assert observed == table.bit_count()+1
                if k > 1:
                    assert (observed <= k//2) == ((k-table.bit_count())*2 > k)
                stats["signed rows counted through the fixed padding failure"] += label+1


def dense_blocks(stats):
    rng = Random(1305)
    for m in (2, 3, 4, 5, 6):
        k = 1 << m
        tables = list(range(1<<k)) if m <= 3 else [0, (1<<k)-1]+[rng.getrandbits(k) for _ in range(22)]
        for rank in sorted({1, 2, k//4, k//2, 3*k//4, k-1, k}):
            block_bits = max(0, (rank//2).bit_length()-1)
            block = 1 << block_bits
            trials = (4*k+rank-1)//rank
            for table in tables:
                ones = [j for j in range(k) if table >> j & 1]
                for sparse_behavior in ("miss", "last", "bad-tape"):
                    def finder(input_bits, predicate):
                        assert input_bits == block_bits*trials
                        # A constant tuple tests each input of the unamplified block.
                        repeated = [sum(j << (block_bits*i) for i in range(trials)) for j in range(block)]
                        accepting = [t for t in repeated if predicate(t)]
                        dense = 2*(block-len(accepting))**trials <= block**trials
                        stats["amplified block density and tape decisions"] += 1
                        if dense or sparse_behavior == "last" and accepting:
                            return accepting[-1]
                        return (1 << input_bits) if sparse_behavior == "bad-tape" else None
                    group = choose_with_dense_finder(m, rank, lambda y: table >> y & 1, finder)
                    if group == k:
                        assert len(ones) < rank
                    else:
                        assert group in ones[:rank]
                    stats["complete deterministic rank searches with arbitrary sparse answers"] += 1
    # Classify all possible true block counts and all choices among the passing blocks.
    for block_count, block, rank in ((4, 2, 4), (4, 4, 8), (3, 4, 8), (4, 4, 10)):
        k = block_count*block
        for counts in product(range(block+1), repeat=block_count):
            can_miss = [4*k*a < rank*block for a in counts]
            for i in range(block_count):
                if all(can_miss[:i]) and counts[i]:
                    assert sum(counts[:i+1]) <= rank
                    stats["worst permitted within-block ranks"] += 1
            if all(can_miss):
                assert sum(counts) < rank


def main():
    stats = Counter()
    robust_groups(stats)
    adaptive_transcripts(stats)
    fixed_rank(stats)
    dense_blocks(stats)
    for name, count in stats.items():
        print(count, name)


if __name__ == "__main__":
    main()
