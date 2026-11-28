"""Replay native raw bits using only their preceding printed row histories."""

from bisect import bisect_left
from collections import defaultdict
from dataclasses import dataclass
from itertools import product
from math import isqrt, prod
from random import Random

from interior_selector_marginal import A
from native_loss_after_pin_reversal import trailing_rows
from sampler_cut_mixtures import mgg_edges


@dataclass(frozen=True)
class Row:
    controls: tuple
    forbidden: tuple
    copies: int
    probe: bool = False


def native_rows(n, a, coupling):
    side = isqrt(2*n - 1) + 1
    count = side**2
    selectors = [2*n + i for i in range(count)]
    rewards = [2*n + count + i for i in range(count)]
    edges = defaultdict(list)
    for u, v in mgg_edges(side):
        edges[u].append(v)
    clauses = trailing_rows(n)
    rows = []
    for i, host in enumerate(selectors):
        rows.append(Row((host, rewards[i]), (0, 1), a))
        if i < n:
            rows.append(Row((host, i), (0, 1), a))
        elif i < 2*n:
            j = i - n
            first, left, right = clauses[j]
            gate = n + j
            for t, v in product(range(2), repeat=2):
                rows.append(Row((host, first, gate), (t, 1-v, 1-(t & v)), a))
            rows.append(Row((gate, left, right), (1, 0, 0), a))
        for other in edges[i]:
            rows.append(Row((host, selectors[other]), (1, 0), a * coupling))
            rows.append(Row((selectors[other], host), (1, 0), a * coupling))
        if i == 0:
            rows.append(Row((host,), (0,), 1, probe=True))
    return 2*n + 2*count, rows


class PrintedCycle:
    def __init__(self, n, a, coupling, spacer, twist=1):
        self.n = n
        self.boolean_count, self.rows = native_rows(n, a, coupling)
        self.twist = twist
        self.spacer = spacer
        start = self.boolean_count
        self.memberships = defaultdict(list)
        self.row_for_trit = []
        self.starts = []
        self.port_neighbors = {v: set() for v in range(start)}
        for j, row in enumerate(self.rows):
            stop = start + row.copies * (spacer + 1)
            ports = (*row.controls, start, stop-1)
            for v in ports:
                self.memberships[v].append(j)
                self.port_neighbors.setdefault(v, set()).update(u for u in ports if u != v)
            self.starts.append(start)
            self.row_for_trit.extend([j] * (stop - start))
            start = stop
        self.site_count = start
        for left in self.starts:
            right = self.adjacent(left, -1)
            self.port_neighbors[left].add(right)
            self.port_neighbors[right].add(left)

    def adjacent(self, trit, step):
        return self.boolean_count + (trit - self.boolean_count + step) % len(self.row_for_trit)

    def which_row(self, trit):
        return self.row_for_trit[trit - self.boolean_count]

    def position(self, trit):
        return (trit - self.starts[self.which_row(trit)]) % (self.spacer + 1)

    def control(self, row, word):
        return int(any(word[v] != bit for v, bit in zip(row.controls, row.forbidden)))

    def edge(self, left, word):
        right = self.adjacent(left, 1)
        if self.position(left) == 0:
            truth = self.control(self.rows[self.which_row(left)], word)
            return A + (word[left] == truth * word[right])
        shift = self.twist if right == self.boolean_count else 0
        return A + (word[left] == (word[right] + shift) % 3)

    def field(self, trit, color):
        return 1 + (self.position(trit) == 0 and color != 0
                    and not self.rows[self.which_row(trit)].probe)

    def weights(self, site, word):
        old = word[site]
        weights = []
        for value in range(2 if site < self.boolean_count else 3):
            word[site] = value
            if site < self.boolean_count:
                weight = 1
                for j in self.memberships[site]:
                    row = self.rows[j]
                    truth = self.control(row, word)
                    for k in range(row.copies):
                        left = self.starts[j] + k * (self.spacer + 1)
                        weight *= A + (word[left] == truth * word[left+1])
            else:
                weight = (self.field(site, value) * self.edge(site, word)
                          * self.edge(self.adjacent(site, -1), word))
            weights.append(weight)
        word[site] = old
        return weights

    def joint_weight(self, word):
        return prod(self.field(v, word[v]) * self.edge(v, word)
                    for v in range(self.boolean_count, self.site_count))

    def replay(self, start, tape):
        word = start.copy()
        for site, mark in tape:
            weights = self.weights(site, word)
            denominator = sum(weights)
            cumulative = 0
            for value, weight in enumerate(weights):
                cumulative += weight
                if mark * denominator < (1 << 32) * cumulative:
                    word[site] = value
                    break
        return word

    def ancestor_tape(self, tape, roots):
        # Random access by port or row. No scan of an unrequested room is needed
        # after the input record has been indexed.
        port_records, inside_records = defaultdict(list), defaultdict(list)
        for index, (site, _) in enumerate(tape):
            if site in self.port_neighbors:
                port_records[site].append(index)
            else:
                inside_records[self.which_row(site)].append(index)
        required = list((v, len(tape)) for v in roots)
        visited = {}
        room_until = {}
        selected = set()
        while required:
            v, stop = required.pop()
            last = visited.get(v, 0)
            if stop <= last:
                continue
            visited[v] = stop
            record = port_records[v]
            earlier = record[bisect_left(record, last):bisect_left(record, stop)]
            if not earlier:
                continue
            selected.update(earlier)
            latest = earlier[-1]
            for u in self.port_neighbors[v]:
                required.append((u, latest))
            for j in self.memberships[v]:
                room_until[j] = max(room_until.get(j, 0), latest)
        for j, stop in room_until.items():
            record = inside_records[j]
            selected.update(record[:bisect_left(record, stop)])
        return [tape[i] for i in sorted(selected)]


def check_ports():
    counts = 0
    for n in (3, 6, 12, 18, 54, 72):
        graph = PrintedCycle(n, 1, 1, 1)
        for v, adjacent in graph.port_neighbors.items():
            booleans = sum(u < graph.boolean_count for u in adjacent)
            trits = len(adjacent) - booleans
            if v < graph.boolean_count:
                assert booleans <= 11 and trits <= 44
                assert 11*booleans + 2*trits <= 19*11
            else:
                assert booleans <= 3 and trits <= 2
                assert 11*booleans + 2*trits <= 19*2
            assert all(v in graph.port_neighbors[u] for u in adjacent)
            counts += 1
        if (isqrt(2*n - 1) + 1)**2 <= 2*n + n//20:
            assert len(graph.rows) <= 34*n and len(graph.port_neighbors) <= 76*n
    return counts


def check_paths():
    rng = Random(49271)
    weights = paths = removed = 0
    for n, a, coupling, k in ((3, 1, 1, 1), (6, 2, 1, 2), (6, 1, 2, 3)):
        for shift in range(3):
            graph = PrintedCycle(n, a, coupling, k, twist=shift)
            start = [rng.randrange(2 if v < graph.boolean_count else 3)
                     for v in range(graph.site_count)]
            for v in rng.sample(range(graph.site_count), 32):
                local = graph.weights(v, start)
                old = start[v]
                literal = []
                for value in range(len(local)):
                    start[v] = value
                    literal.append(graph.joint_weight(start))
                start[v] = old
                assert all(w*literal[0] == l*local[0] for w, l in zip(local, literal))
                weights += 1
            for initial in ([0]*graph.site_count, start):
                tape = []
                for _ in range(3*graph.site_count):
                    site = rng.randrange(graph.site_count)
                    # Include marks near the fair binary threshold to expose weak couplings.
                    mark = rng.getrandbits(32)
                    if rng.randrange(3) == 0:
                        mark = (1 << 31) + rng.randrange(-1024, 1025)
                    tape.append((site, mark))
                for length in (len(tape)//7, len(tape)//2, len(tape)):
                    prefix = tape[:length]
                    full = graph.replay(initial, prefix)
                    for j in range(n):
                        roots = [(j+i) % n for i in range(3)]
                        local = graph.ancestor_tape(prefix, roots)
                        recovered = graph.replay(initial, local)
                        assert all(recovered[v] == full[v] for v in roots)
                        removed += len(prefix) - len(local)
                        paths += 1
    assert removed > 0
    return weights, paths, removed


def reachable_ports(graph, seeds, tape):
    reached = set(seeds)
    for v, _ in tape:
        if v in graph.port_neighbors and graph.port_neighbors[v] & reached:
            reached.add(v)
    return reached


def check_perturbations():
    rng = Random(197)
    graph = PrintedCycle(6, 2, 1, 2)
    start = [rng.randrange(2 if v < graph.boolean_count else 3)
             for v in range(graph.site_count)]
    sites = list(graph.port_neighbors)
    count = changed = 0
    for _ in range(32):
        tape = [(rng.randrange(graph.site_count), rng.getrandbits(32))
                for _ in range(2*graph.site_count)]
        base = graph.replay(start, tape)
        for v in (rng.randrange(graph.n), rng.choice(sites)):
            index = rng.randrange(len(tape))
            inserted = tape[:index] + [(v, rng.choice((0, 2**32-1)))] + tape[index:]
            alternate = graph.replay(start, inserted)
            reached = reachable_ports(graph, [v], tape[index:])
            diff = {j for j in range(graph.n) if base[j] != alternate[j]}
            assert diff <= reached
            count += 1
            changed += len(diff)
        row = rng.randrange(len(graph.rows))
        seeds = [v for v in sites if row in graph.memberships[v]]
        altered = [(v, 0 if v not in graph.port_neighbors and graph.which_row(v) == row else mark)
                   for v, mark in tape]
        alternate = graph.replay(start, altered)
        reached = reachable_ports(graph, seeds, tape)
        assert all(base[j] == alternate[j] or j in reached for j in range(graph.n))
        count += 1
    assert changed > 0
    return count


if __name__ == "__main__":
    ports = check_ports()
    conditionals, paths, removed = check_paths()
    perturbations = check_perturbations()
    print(f"Verified {ports:,} port neighborhoods, {conditionals} exact physical "
          f"conditionals, {paths} complete native triple histories and "
          f"{perturbations} changed clock records.")
    print(f"Local replay omitted {removed:,} clock entries over the compared records.")
