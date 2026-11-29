"""Compare exact prequery laws, minimal completions and signed source outputs."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from early_failed_rows_on_a_succinct_dense_ring import EarlyRing, failed_label
from small_sensitive_blocks_in_sparse_quantum_decisions import (
    collect_changes, disjoint_cover, integer_fractional_cover, is_minimal_change,
    simulate_sparse_decision, simulate_with_fractional_covers, trial_count,
)


def subsets(items, depth=None):
    items = tuple(items)
    limit = len(items) if depth is None else min(depth, len(items))
    for k in range(limit + 1):
        yield from map(frozenset, combinations(items, k))


class GroupCircuit:
    """A sequential AND of two-bit Deutsch parities or four-address Grover searches."""

    def __init__(self, kind, groups):
        self.kind = kind
        self.width = 2 if kind == "parity" else 4
        self.groups = groups
        self.addresses = frozenset(range(groups * self.width))
        self.queries = groups * (1 if kind == "parity" else 2)
        self.slots = 1 << (self.queries - 1).bit_length()

    def group(self, j):
        return range(j * self.width, (j + 1) * self.width)

    def legal(self, marked):
        return self.kind == "parity" or all(len(marked.intersection(self.group(j))) <= 1
                                           for j in range(self.groups))

    @cache
    def run(self, marked):
        assert self.legal(marked)
        mass = Counter()
        accepted = True
        for j in range(self.groups):
            addresses = tuple(self.group(j))
            for x in addresses:
                mass[x] += F(1, self.width * self.slots)
            signs = [1 - 2 * int(x in marked) for x in addresses]
            if self.kind == "parity":
                even, odd = (signs[0] + signs[1]) // 2, (signs[0] - signs[1]) // 2
                assert even ** 2 + odd ** 2 == 1
                accepted = odd ** 2 == 1
            else:
                # Actual four-site inversion about the mean after the phase query.
                after = [F(sum(signs), 4) - F(sign, 2) for sign in signs]
                assert sum(a * a for a in after) == 1
                for x, a in zip(addresses, after):
                    mass[x] += a * a / self.slots
                verified = sum(a * a for x, a in zip(addresses, after) if x in marked)
                assert verified in (0, 1)
                accepted = bool(verified)
            if not accepted:
                break
        return accepted, dict(mass)

    def decide(self, marked):
        return self.run(marked)[0]


def exhaustive_blocks(circuit, known, depth):
    changed = []
    for extra in subsets(sorted(circuit.addresses - known), depth):
        if circuit.legal(known | extra) and circuit.decide(known | extra) != circuit.decide(known):
            changed.append(extra)
    return frozenset(s for s in changed if not any(t < s for t in changed))


def exact_walk(circuit, known, depth):
    base = circuit.decide(known)
    current = {frozenset(): F(1)}
    result = defaultdict(F)
    for _ in range(depth):
        later = defaultdict(F)
        for extra, chance in current.items():
            for address, mass in circuit.run(known | extra)[1].items():
                if not mass or address in known | extra:
                    continue
                extension = extra | {address}
                if not circuit.legal(known | extension):
                    continue
                if circuit.decide(known | extension) == base:
                    later[extension] += chance * mass
                elif is_minimal_change(known, extension, circuit.decide):
                    result[extension] += chance * mass
        current = later
    return result


def enumerate_controls(stats):
    for kind, groups in (("parity", 3), ("grover", 2)):
        circuit = GroupCircuit(kind, groups)
        legal = [s for s in subsets(sorted(circuit.addresses)) if circuit.legal(s)]
        full = {}
        for known in legal:
            complete = exhaustive_blocks(circuit, known, len(circuit.addresses))
            full[known] = tuple(tuple(sorted(block)) for block in complete)
            counts, denom = integer_fractional_cover(full[known], 36 * circuit.queries ** 2)
            assert sum(counts.values()) <= 144 * circuit.queries ** 2 * denom
            for block in complete:
                assert sum(counts.get(x, 0) for x in block) >= denom
                stats["integer fractional-cover constraints"] += 1
            for depth in range(1, groups + 1):
                expected = frozenset(s for s in complete if len(s) <= depth)
                law = exact_walk(circuit, known, depth)
                assert set(law) == expected
                blocks, cover = disjoint_cover(tuple(tuple(sorted(s)) for s in expected))
                assert len(blocks) <= 36 * circuit.queries ** 2
                assert all(s.intersection(cover) for s in expected)
                for block in expected:
                    assert law[block] >= F(1, 72 * circuit.queries ** 2) ** len(block)
                    for subset in subsets(block):
                        if subset == block:
                            continue
                        masses = circuit.run(known | subset)[1]
                        hit = sum(masses.get(i, 0) for i in block - subset)
                        assert hit >= F(1, 72 * circuit.queries ** 2)
                        stats["coherent reference hits on proper subblocks"] += 1
                    stats["positive canonical block probabilities"] += 1
                assert sum(law.values()) <= 1
                stats["complete laws and disjoint covers"] += 1
        for true in legal:
            result, used = simulate_sparse_decision(circuit.decide, full.__getitem__,
                                                    true.__contains__)
            assert result == circuit.decide(true) and used <= len(circuit.addresses)
            weighted, charged = simulate_with_fractional_covers(
                circuit.decide, full.__getitem__, true.__contains__, len(true), circuit.queries)
            assert weighted == result and charged <= 576 * len(true) * circuit.queries ** 2
            stats["deterministic sparse simulations"] += 1

    rng = Random(3033)
    for kind in ("parity", "grover"):
        circuit = GroupCircuit(kind, 2)
        known = frozenset()
        def draw(marked):
            pick = rng.randrange(16 * circuit.slots)
            for address, mass in circuit.run(marked)[1].items():
                width = mass * 16 * circuit.slots
                assert width.denominator == 1
                pick -= int(width)
                if pick < 0:
                    return address
            return None
        samples = collect_changes(known, 2, circuit.decide, circuit.legal, draw, 5000)
        assert {frozenset(s) for s in samples} == exhaustive_blocks(circuit, known, 2)
        assert trial_count(circuit.queries, 2, 10) >= (72 * circuit.queries ** 2) ** 2
        stats["sampled coherent first-change walks"] += 5000


def native_control(stats):
    # At the circuit-independent public optimum the first physical label tests the group predicate.
    circuit = GroupCircuit("parity", 3)
    tables = (set(), {0})
    template = {}
    for active, marks in enumerate(tables):
        ring = EarlyRing(1, marks.__contains__)
        source = [ring.source_row(j) for j in range(ring.rows)]
        for mode, width in (("raw", 1), ("bare", 19), ("decorated", 25)):
            for anchor in (0, 1):
                if mode == "raw":
                    rows = source
                    word = [0] * (ring.sites + 1)
                else:
                    _, total, blocks = print_native(source, mode == "decorated")
                    rows = [row for block in blocks for row in block]
                    word = [0] + [ring.optimal_bit(j, mode == "decorated", anchor)
                                  for j in range(1, total + 1)]
                failed = [j for j, row in enumerate(rows)
                          if not any(word[abs(lit)] == (lit > 0) for lit in row)]
                label = failed_label(0, mode, anchor)
                template[active, mode, anchor] = label in failed
                assert (label in failed) == bool(active)
                assert len(failed) == 3 * ring.seeds + 1 + active
                assert len(rows) == width * ring.rows
                stats["independent ordinary or numbered rows"] += len(rows)
    for marked in subsets(sorted(circuit.addresses)):
        direct = all(len(marked.intersection(circuit.group(j))) == 1 for j in range(3))
        for mode, anchor in product(("raw", "bare", "decorated"), (0, 1)):
            assert template[circuit.decide(marked), mode, anchor] == direct
            stats["native decision outputs on sparse changes"] += 1

    for width, groups in product(range(2, 11), range(1, 9)):
        # Each group contributes one independently chosen marked site to every minimal block.
        if width ** groups <= 20000:
            words = list(product(range(width), repeat=groups))
            assert len(set(words)) == width ** groups
            stats["grouped minimal transversals"] += len(words)
        assert width ** groups >= width and width * groups >= groups
        stats["enumeration and direct-scan budgets"] += 1
    return template


def sat_changes(template, stats):
    rng = Random(914)
    instances = []
    for mask in range(256):
        rows = [((0, 1, 2), corner) for corner in range(8) if mask >> corner & 1]
        instances.append((3, rows))
    for bits in (4, 5):
        for _ in range(18):
            rows = [(rng.sample(range(bits), 3), rng.randrange(8)) for _ in range(3 * bits)]
            instances.append((bits, rows))
    for bits, rows in instances:
        universe = frozenset(range(2 * bits))
        solutions = {
            word for word in product((0, 1), repeat=bits)
            if all(sum(word[i] << j for j, i in enumerate(sites)) != corner
                   for sites, corner in rows)
        }
        expected = {frozenset(2 * i + bit for i, bit in enumerate(word)) for word in solutions}

        def bit(marked):
            if len(marked) != bits or any(2*i not in marked and 2*i+1 not in marked
                                          for i in range(bits)):
                return False
            word = tuple(int(2*i+1 in marked) for i in range(bits))
            return all(any(word[i] != ((corner >> j) & 1) for j, i in enumerate(sites))
                       for sites, corner in rows)

        found = set()
        for marked in subsets(sorted(universe)):
            flag = bit(marked)
            if flag:
                assert is_minimal_change(frozenset(), marked, bit)
                found.add(marked)
            for mode in ("bare", "decorated"):
                assert template[flag, mode, len(marked) % 2] == (marked in expected)
                stats["SAT-completion native decisions"] += 1
        assert found == expected
        topped = lambda marked: marked == universe or bit(marked)
        assert all(not topped(universe - {j}) for j in universe)
        assert is_minimal_change(frozenset(), universe, topped) == (not solutions)
        stats["full-block minimality tests with every deletion resetting"] += 1
        stats["SAT witnesses recovered from a minimal change"] += len(found)


def main():
    stats = Counter()
    enumerate_controls(stats)
    template = native_control(stats)
    sat_changes(template, stats)
    for name, count in stats.items():
        print(count, name)


if __name__ == "__main__":
    main()
