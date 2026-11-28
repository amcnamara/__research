"""A bounded-occurrence planar pair body and an extensive cyclic XOR residual."""

from collections import Counter
from fractions import Fraction
from math import comb
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_planar_cold_clause_partition import grid, grid_rows, rank
from planar_cold_clause_partition import COLD, characters
from semilinear_shift_grouping import xor_clauses


def grid_cycle_rows(side, no, gauge=None):
    """Return (all signed clauses, signed core clauses, positive packet scopes).

    Each scope is (black grid site, first cycle site, next cycle site).
    The unswitched XOR charge is one. An optional map flips the named sites.
    Sides at least three give intersection rank one.
    """
    if not isinstance(side, int) or side < 1 or no not in (False, True):
        raise ValueError("expected a positive grid side and a Boolean NO flag")
    edges, _, _ = grid(side)
    core = grid_rows(side, no, False)
    first = max(abs(v) for row in core for v in row) + 1
    scopes = []
    for i, (a, b) in enumerate(edges):
        row, col = divmod(a-1, side+1)
        black = a if (row+col) % 2 == 0 else b
        scopes.append((black, first+i, first+(i+1) % len(edges)))
    residual = tuple(row for scope in scopes for row in sorted(xor_clauses(scope, 1)))
    if gauge:
        names = {abs(v) for row in core+residual for v in row}
        if any(v not in names or b not in (0, 1) for v, b in gauge.items()):
            raise ValueError("gauge must give bits on declared sites")
        def flip(rows):
            return tuple(tuple(-v if gauge.get(abs(v), 0) else v for v in row) for row in rows)
        core, residual = flip(core), flip(residual)
    return core+residual, core, tuple(scopes)


def private_histogram(edge_count, shared_bit):
    """Condition on a fixed grid word. The returned counts include both cycle roots."""
    return {j: 2*comb(edge_count, j) for j in range((edge_count+shared_bit) % 2, edge_count+1, 2)}


def checks():
    rng = Random(29113)
    dimensions = []
    literal_words = 0
    for side in (3, 4, 5, 8, 16):
        rows, core, scopes = grid_cycle_rows(side, False)
        no_rows, _, _ = grid_cycle_rows(side, True)
        assert all(tuple(map(abs, yes)) == tuple(map(abs, no))
                   for yes, no in zip(rows, no_rows, strict=True))
        count = len(scopes)
        assert len(rows) == 16*count and len(core) == 12*count
        assert all(len({abs(v) for v in row}) == 3 for row in rows)
        occurrences = Counter(abs(v) for row in rows for v in row)
        assert max(occurrences.values()) <= 64
        mask = lambda sites: sum(1 << (v-1) for v in sites)
        pairs = list(map(mask, grid(side)[0]))
        triples = list(map(mask, scopes))
        rank_pair, rank_residual, rank_all = map(rank, (pairs, triples, pairs+triples))
        assert rank_pair == (side+1)**2-1 and rank_residual == count
        assert rank_pair+rank_residual-rank_all == 1
        shared = 0
        for v, _, _ in scopes:
            shared ^= 1 << (v-1)
        assert shared and shared.bit_count() % 2 == 0
        dimensions.append((side, count, shared.bit_count()))
        # Residual deletion exceeds the score tolerance under either shared parity.
        assert count * (1 << (127*count-255)) > 1 << (6*len(rows))
        if side <= 5:
            gauge = {v: rng.randrange(2) for v in occurrences}
            for no in (False, True):
                signed, signed_core, _ = grid_cycle_rows(side, no, gauge)
                _, terms = characters(signed)
                assert {k for k in terms if len(k) == 3} == {tuple(sorted(s)) for s in scopes}
                assert sum(abs(c) for s, c in terms.items() if len(s) == 3) == 4*count
                planted = {v: int(v <= (side+1)**2) ^ bit for v, bit in gauge.items()}
                assert direct_loss(signed, planted) == int(no)*count
                for _ in range(12):
                    old = {v: rng.randrange(2) for v in occurrences}
                    switched = {v: bit ^ gauge[v] for v, bit in old.items()}
                    expected = sum(1 ^ old[u] ^ old[v] ^ old[w] for u, v, w in scopes)
                    assert direct_loss(signed, switched)-direct_loss(signed_core, switched) == expected
                    literal_words += 1
    # Exhaust all 256 hub words times all 256 private words on an eight-packet ring.
    e = 8
    for hubs in range(1 << e):
        counts = Counter()
        for bits in range(1 << e):
            shifted = (bits >> 1) | ((bits & 1) << (e-1))
            failed = ((1 << e)-1) ^ hubs ^ bits ^ shifted
            counts[failed.bit_count()] += 1
        assert counts == private_histogram(e, hubs.bit_count() % 2)
    for bit in (0, 1):
        e = 24
        true = sum(n*COLD**j for j, n in private_histogram(e, bit).items())
        assert true == (1+COLD)**e + (-1)**bit*(1-COLD)**e
        assert true / (2**e * COLD**(e//2)) > Fraction(2**(96*e))
    return dimensions, literal_words, 1 << 16


if __name__ == "__main__":
    print("Grid side, residual rank, marked sites; signed word checks; cycle fillings:", checks())
