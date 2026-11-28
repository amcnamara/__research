"""Replay the clock certificate on actual rows, with unrestricted exterior updates."""

from collections import Counter
from fractions import Fraction as F
from math import factorial
from random import Random

from empty_receiver_marks_on_the_split_expander import outgoing_lanes, pack_sources, receiver_neighborhood
from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from split_core_passage_transcript import loss_at, row_test
from walking_after_mandatory_occurrence_splitting import SplitRows


class PrintedClocks:
    def __init__(self, k, arcs):
        self.k = k
        self.lanes = outgoing_lanes(arcs, k)
        self.model = SplitRows(frontend(k, arcs))
        self.tests = list(map(row_test, self.model.effective))
        self.printed_tests = list(map(row_test, self.model.printed))
        self.packets = [[] for _ in self.tests]
        for j, packet in enumerate(self.model.packet):
            self.packets[packet].append(j)
        self.add_right = {(-row[0], row[1]): j for j, row in enumerate(self.model.effective) if len(row) == 2}
        self.arc_rows = {arc: (8*k+2*j, 8*k+2*j+1) for j, arc in enumerate(arcs)}
        self.marked = 0

    def cores(self, v):
        return [self.model.fibers[2*v+1], self.model.fibers[2*v+2]]

    def local_clones(self, v):
        fibers = self.cores(v)
        if v < self.k:
            fibers += [self.model.fibers[4*self.k+3*v+j] for j in (1, 2, 3)]
        return {bit for fiber in fibers for bit in fiber}

    def failed(self, j, word):
        mask, corner = self.tests[j]
        return word & mask == corner

    def attempt(self, word, j, slot):
        native = [index for index in self.packets[j]
                  if word & self.printed_tests[index][0] == self.printed_tests[index][1]]
        assert len(native) == self.failed(j, word)
        if not native:
            return word
        self.marked += 1
        bit = abs(self.model.printed[native[0]][slot])
        return word ^ (1 << (bit-1))


def has(word, bit):
    return (word >> (bit-1)) & 1


def active(clocks, word, site):
    return any(has(word, v) for fiber in clocks.cores(site) for v in fiber)


def full(clocks, word, site):
    return any(all(has(word, v) for v in fiber) for fiber in clocks.cores(site))


def certificate(clocks, local, word, rng):
    k, model = clocks.k, clocks.model
    u, v = local.source, local.child
    z, w = local.other_target, local.next_target
    cleared = set.union(*(clocks.local_clones(site) for site in local.targets_and_sink))
    donors = {bit for site in (u, v) for fiber in clocks.cores(site) for bit in fiber}
    assert len(cleared) <= 84 and len(donors) == 26 and donors.isdisjoint(cleared)
    empty_q = z if z >= k else w
    internal = [j for j, row in enumerate(model.effective)
                if (j < 8*k or j >= model.work_count) and all(abs(b) in cleared for b in row)]
    internal += list(clocks.arc_rows[empty_q, local.sink])
    negative = {j: next(i for i, bit in enumerate(model.effective[j]) if bit < 0) for j in internal}
    allow_later = {(j, 1) for arc in ((u, z), (v, w)) for j in clocks.arc_rows[arc]}
    blocked = set()
    for j, row in enumerate(model.effective):
        for i, bit in enumerate(row):
            if bit in cleared or -bit in donors:
                blocked.add((j, i))
    assert len(blocked) <= 220 and allow_later <= blocked

    def outside(bits):
        # Add legal, unscheduled clocks between the prescribed instructions.
        for _ in range(7):
            j, slot = rng.randrange(len(model.effective)), rng.randrange(3)
            if (j, slot) not in blocked:
                bits = clocks.attempt(bits, j, slot)
        return bits

    source_core = next(fiber for fiber in clocks.cores(u) if any(has(word, b) for b in fiber))
    seed = next(i for i, bit in enumerate(source_core) if has(word, bit))
    word = outside(word)
    deletes = 0
    while True:
        failed = [j for j in internal if clocks.failed(j, word)]
        if not failed:
            break
        j = rng.choice(failed)
        word = outside(clocks.attempt(word, j, negative[j]))
        deletes += 1
        assert deletes <= len(cleared)
    assert all(not active(clocks, word, target) for target in local.targets_and_sink)
    for i in range(len(source_core)-1):
        left, right = (source_core[(seed+i+t) % len(source_core)] for t in (0, 1))
        word = outside(clocks.attempt(word, clocks.add_right[left, right], 1))
    assert full(clocks, word, u)
    j = next(j for j in clocks.arc_rows[u, v] if -model.effective[j][0] in source_core)
    word = outside(clocks.attempt(word, j, 1))
    assert active(clocks, word, v)
    for i in range(2*len(clocks.cores(v)[0])):
        for fiber in clocks.cores(v):
            a, b = fiber[i % len(fiber)], fiber[(i+1) % len(fiber)]
            word = outside(clocks.attempt(word, clocks.add_right[a, b], 1))
    for _ in range(3):
        assert all(full(clocks, word, site) for site in (u, v))
        assert not active(clocks, word, z) and not active(clocks, word, w)
        assert all(any(clocks.failed(j, word) for j in clocks.arc_rows[arc])
                   for arc in ((u, z), (v, w)))
        word = outside(word)
    arrivals = set()
    for j, slot in rng.sample(sorted(allow_later), 4):
        to = z if j in clocks.arc_rows[u, z] else w
        before = active(clocks, word, to)
        word = clocks.attempt(word, j, slot)
        if not before and active(clocks, word, to):
            arrivals.add(to)
        word = outside(word)
    assert arrivals == {z, w}
    return deletes


def main():
    rng = Random(540913)
    paths = deleted = moves = packings = controls = 0
    for k in (4, 7, 24, 64):
        clocks = PrintedClocks(k, oriented_graph(k, rng))
        motifs = [receiver_neighborhood(clocks.lanes, k, u) for u in range(2*k)]
        counts = Counter(v for m in motifs for v in m.sites)
        assert all(counts[v] <= (6 if v < k else 4) for v in counts)
        assert all(sum(not m.sites.isdisjoint(other.sites) for other in motifs) <= 22 for m in motifs)
        for _ in range(24):
            selected = [u for u in range(2*k) if rng.randrange(3)]
            packed = pack_sources(clocks.lanes, k, selected)
            assert 22*len(packed) >= len(selected)
            assert sum(len(m.sites) for m in packed) == len({v for m in packed for v in m.sites})
            packings += 1
        for m in motifs:
            for pattern in range(3):
                word = rng.getrandbits(clocks.model.sites) if pattern else (1 << clocks.model.sites)-1
                fibers = clocks.cores(m.source)
                if pattern == 2:
                    word &= ~sum(1 << (b-1) for fiber in fibers for b in fiber)
                word |= 1 << (rng.choice(rng.choice(fibers))-1)
                deleted += certificate(clocks, m, word, rng)
                paths += 1
        packed = pack_sources(clocks.lanes, k, range(2*k))
        for n in range(1, len(packed)+1):
            sites = {v for m in packed[:n] for v in (m.source, m.child)}
            word = sum(1 << (b-1) for v in sites for b in clocks.cores(v)[0])
            assert 3*n <= loss_at(clocks.printed_tests, word) <= 4*n
            controls += 1
        moves += clocks.marked
    floor = F(4, 11)**294 / (3**84*factorial(84)*19**6*7*85**28*4**4)
    assert floor > F(1, 2**1200)
    assert F(11, 4)**40 < 2**60
    return paths, deleted, moves, packings, controls


if __name__ == "__main__":
    print("Neighborhoods, forced deletions, literal flips, packings and passing controls", main())
