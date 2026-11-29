"""Sharp upper count rates, their drift, and neutral paths creating adjacent singletons."""

from itertools import product
from random import Random

from active_core_sets_on_the_split_expander import EXPECTED
from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from paired_core_counts_in_the_split_walk import PairedCoreTopology
from walking_after_mandatory_occurrence_splitting import SplitRows


def local_paths():
    patterns = 0
    for d in (6, 7):
        for word in product(range(3), repeat=d):
            local = sum(min(word[i], 2-word[(i+1) % d]) - max(0, word[i]-word[(i+1) % d])
                        for i in range(d))
            assert local == sum(word[i] == word[(i+1) % d] == 1 for i in range(d))
            if max(word) == 0 or min(word) == 2:
                continue
            if local == 0:
                i = next(j for j in range(d) if word[j] > word[(j+1) % d])
                j = (i+1) % d
                row = list(word)
                if row[j] == 0:
                    assert min(row[i], 2-row[j]) >= 1
                    row[j] += 1
                if row[i] == 2:
                    assert max(0, row[i]-row[j]) >= 1
                    row[i] -= 1
                assert row[i] == row[j] == 1
            patterns += 1
    return patterns


def expansion_and_drift():
    rng = Random(87146)
    cuts = snapshots = 0
    for k in (4, 7):
        graph = PairedCoreTopology(SplitRows(frontend(k, oriented_graph(k, rng))), k)
        arcs = [(i, dest) for i, rows in enumerate(graph.outgoing) for _, dest, _ in rows[::2]]
        # Rows of the same directed arc are consecutive in the literal printer.
        assert len(set(arcs)) == 4*k
        for mask in range(1 << (2*k)):
            full = {i for i in range(2*k) if mask >> i & 1}
            boundary = sum(i in full and dest not in full for i, dest in arcs)
            assert 5*boundary >= min(len(full), 2*k-len(full))
            cuts += 1
        for _ in range(350):
            n = []
            for d in graph.width:
                kind = rng.randrange(5)
                n.append([rng.randrange(3) for _ in range(d)] if kind >= 2 else [2*kind]*d)
            full = {i for i, row in enumerate(n) if min(row) == 2}
            empty = {i for i, row in enumerate(n) if not any(row)}
            mixed = 2*k-len(full)-len(empty)
            direct = sum(i in full and dest in empty for i, dest in arcs)
            ones = sum(map(sum, n))
            assert 154*(mixed+direct) >= min(ones, 26*k-ones)
            literal_rates = 0
            expected = 0
            for i, row in enumerate(n):
                expected += sum(row[j-1] == here == 1 for j, here in enumerate(row))
                for j in range(len(row)):
                    birth, death = graph.extremal_rates(n, i, j, upper=True)
                    literal_rates += birth-death
            for (i, j), receivers in graph.receivers.items():
                h = n[i][j]
                u = sum(n[dest][pos] == 0 for dest, pos in receivers)
                extra = 2*u*(h > 0)-max(0, h+u-2)
                assert extra >= 0
                expected += extra
            assert literal_rates == expected
            snapshots += 1
    return cuts, snapshots


def upper_trajectory(k, seed):
    rng = Random(seed)
    graph = PairedCoreTopology(SplitRows(frontend(k, oriented_graph(k, rng))), k)
    counts = [[2*int(bit) for bit in EXPECTED[int(i >= k)]] for i in range(2*k)]
    ones = sum(map(sum, counts))
    assert ones == 10*k
    coordinates = [(i, j) for i, d in enumerate(graph.width) for j in range(d)]
    minimum = ones
    ticks = 0
    # Eight rate-1/3 independent opportunities per coordinate, in their embedded order.
    while 0 < ones < 26*k:
        if ticks >= 20000*k:
            raise AssertionError("finite upper-chain control exceeded its tick cap")
        i, j = rng.choice(coordinates)
        mark = rng.randrange(8)
        birth, death = graph.extremal_rates(counts, i, j, upper=True)
        delta = int(mark < birth)-int(4 <= mark < 4+death)
        counts[i][j] += delta
        ones += delta
        minimum = min(minimum, ones)
        ticks += 1
    assert ones == 26*k
    return ticks, minimum


if __name__ == "__main__":
    print("nonpure neutral paths", local_paths())
    print("certified directed cuts and independently summed upper generators", *expansion_and_drift())
    for k in (4, 16, 64):
        print("upper-chain finite control, k, ticks to full, minimum ones", k, *upper_trajectory(k, 901+k))
