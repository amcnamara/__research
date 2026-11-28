"""Print bounded-degree expander copy tables and check the designated physical parity."""

import argparse
import json
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import isqrt
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_soft_copy_clause_coordinates import clause_rows
from flat_identification import gf2_solve
from matching_weighted_expander_interiors import generators
from soft_matching_first_path_parity import sources


def guard(old):
    if len(old) % 32:
        old = list(old) * 32
    switch = max(abs(lit) for row in old for lit in row) + 1
    clauses = [(switch, switch, switch)] * (len(old) // 32)
    for j, (a, b, c) in enumerate(old):
        helper = switch + 1 + j
        clauses.extend(((-switch, a, helper), (-helper, b, c)))
    return clauses, switch


def positions(mask):
    return tuple(i for i in range(mask.bit_length()) if mask >> i & 1)


def printed(site):
    # Move the second pair to the front, with the check-side terminal first.
    return (2, 3, 1, 0)[site] if site < 4 else site


HARD, RHS, TERM, MATCH = clause_rows()
ROWS = HARD + TERM + MATCH
BASE = gf2_solve(ROWS, RHS + [0] * 24)
EDITS = [gf2_solve(ROWS, [int(j == i) for j in range(42)]) for i in range(18, 42)]
TERMINALS = [printed(positions(mask)[0]) for mask in TERM]
INVERSE_ORDER = sorted(range(42), key=printed)


def cell_word(pins, flags):
    word = BASE
    for i in positions(pins | (flags << 3)):
        word ^= EDITS[i]
    return bytes(word >> source & 1 for source in INVERSE_ORDER)


@dataclass
class Cloud:
    edges: list
    bags: list
    terminals: list

    @property
    def size(self):
        return sum(map(len, self.bags))

    def cut(self, spins):
        return sum(spins[u] != spins[v] for u, v in self.edges)


def make_cloud(d):
    side = 1 + isqrt(d - 1)
    count = side * side
    bags = [list(range(8*i, 8*i+8)) for i in range(count)]
    terminals = list(range(8*count, 8*count+d))
    for i, terminal in enumerate(terminals):
        bags[i].insert(1, terminal)
    if d % 2:
        bags[0].append(8*count+d)
    edges = [(u, bag[(j+1) % len(bag)]) for bag in bags for j, u in enumerate(bag)]
    for port, perm in enumerate(generators(side)):
        for i, j in enumerate(perm):
            edges.append((8*i+port, 8*j+4+port))
    return Cloud(edges, bags, terminals)


def signed_table(sites, offsets):
    word = sum(bit << j for j, bit in enumerate(offsets))
    return tuple(sites), (word, word ^ ((1 << len(sites))-1))


class Encoder:
    """A table entry is an integer with its first listed parity in bit zero."""

    def __init__(self, clauses):
        self.clauses = clauses
        self.tables = []
        self.occurrences = defaultdict(list)
        self.clouds = {}
        self.start = {}
        self.length = 342 * len(clauses)
        for j, clause in enumerate(clauses):
            base = 42*j
            for group in range(7):
                sites = tuple(base+printed(6*group+i) for i in (0, 2, 4))
                self.tables.append((sites, (0, 7)))
            for mask in HARD[-4:]:
                sites = tuple(base+printed(i) for i in positions(mask))
                self.tables.append((sites, (1, 2, 4, 7)))
            for i, lit in enumerate(clause):
                self.occurrences[abs(lit)].append((base+TERMINALS[i], int(lit > 0)))
        cursor = 42*len(clauses)
        for var, occurrences in sorted(self.occurrences.items()):
            cloud = self.clouds[var] = make_cloud(len(occurrences))
            self.start[var] = cursor
            incidents = [[] for _ in range(cloud.size)]
            for i, (u, v) in enumerate(cloud.edges):
                offset = int(2*i >= len(cloud.edges))
                incidents[u].append((cursor, offset))
                incidents[v].append((cursor+1, offset))
                cursor += 2
            for node, occurrence in zip(cloud.terminals, occurrences):
                incidents[node].append(occurrence)
            for incident in incidents:
                sites, offsets = zip(*incident)
                self.tables.append(signed_table(sites, offsets))
        self.padding = cursor
        assert 0 <= self.length-cursor and (self.length-cursor) % 4 == 0
        for j in range(cursor, self.length, 4):
            self.tables.extend([((j, j+2), (1, 2)), ((j+1, j+3), (1, 2))])
        covered = {i for sites, _ in self.tables for i in sites}
        self.tables.extend(((i,), (0, 1)) for i in range(42*len(clauses)) if i not in covered)

    def word(self, spins, flags, padding):
        word = bytearray(self.length)
        for var, cloud in self.clouds.items():
            phase = spins[var]
            for i, (u, v) in enumerate(cloud.edges):
                site = self.start[var]+2*i
                offset = int(2*i >= len(cloud.edges))
                word[site] = phase[u] ^ offset
                word[site+1] = phase[v] ^ offset
            for node, (site, offset) in zip(cloud.terminals, self.occurrences[var]):
                word[site] = phase[node] ^ offset
        for j, local_flags in enumerate(flags):
            base = 42*j
            pins = sum(word[base+site] << i for i, site in enumerate(TERMINALS))
            word[base:base+42] = cell_word(pins, local_flags)
        for i, (a, b) in enumerate(padding):
            j = self.padding+4*i
            word[j:j+4] = bytes((a, b, 1-a, 1-b))
        return word

    def check_tables(self, word):
        for sites, allowed in self.tables:
            assert sum(word[i] << j for j, i in enumerate(sites)) in allowed


def breaks(word):
    return sum(a != b for a, b in zip(word[::2], word[1::2]))


def distance(a, b):
    return sum(x != y for x, y in zip(a, b))


def graph_checks(rng):
    tests = 0
    for d in (1, 2, 3, 4, 5, 9, 16, 17, 35, 96):
        cloud = make_cloud(d)
        n = cloud.size
        degrees = Counter(node for e in cloud.edges for node in e)
        degrees.update(cloud.terminals)
        assert set(degrees) == set(range(n)) and set(degrees.values()) <= {2, 3}
        assert len(cloud.edges) % 2 == 0 and len(cloud.edges) <= 50*d and n <= 34*d
        assert all(u != v for u, v in cloud.edges)
        nbag = len(cloud.bags)
        masks = range(1 << n) if d == 1 else [rng.getrandbits(n) for _ in range(100)]
        bag_words = range(1 << nbag) if nbag <= 9 else [rng.getrandbits(nbag) for _ in range(50)]
        masks = list(masks) + [sum(1 << u for i, bag in enumerate(cloud.bags)
                                  for u in bag if w >> i & 1) for w in bag_words]
        for mask in masks:
            spins = [mask >> u & 1 for u in range(n)]
            sizes = [sum(spins[u] for u in bag) for bag in cloud.bags]
            full = sum(s == len(bag) for s, bag in zip(sizes, cloud.bags))
            empty = sizes.count(0)
            partial = nbag-full-empty
            boundary = cloud.cut(spins)
            assert 2*partial <= boundary and 2*min(full, empty) <= 5*(boundary+8*partial)
            assert min(mask.bit_count(), n-mask.bit_count()) <= 130*boundary
            tests += 1
    return tests


def root_component(cloud, spins):
    root = cloud.terminals[0]
    neighbors = [[] for _ in spins]
    for u, v in cloud.edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    component, stack = {root}, [root]
    while stack:
        for u in neighbors[stack.pop()]:
            if u not in component and spins[u] == spins[root]:
                component.add(u)
                stack.append(u)
    return component


def compiled_checks(rng):
    totals = Counter()
    for no, groups in product((False, True), (4, 8)):
        old = sources(groups, no)
        clauses, switch = guard(old)
        enc = Encoder(clauses)
        nsites = enc.length
        scopes = [i for sites, _ in enc.tables for i in sites]
        assert sorted(scopes) == list(range(nsites))
        assert all(1 <= len(sites) <= 3 for sites, _ in enc.tables)
        assert enc.occurrences[switch][0] == (0, 1)
        assert nsites == 342*65*groups//4
        zeros = [0]*len(clauses)
        edge_count = sum(len(cloud.edges) for cloud in enc.clouds.values())
        for trial in range(12):
            assignment = {var: rng.randrange(2) for var in enc.clouds}
            if trial < 2:
                assignment = dict.fromkeys(assignment, 0)
                assignment[switch] = trial
                for j, (a, _, _) in enumerate(old):
                    assignment[switch+1+j] = int(trial and assignment[abs(a)] != (a > 0))
                assert direct_loss(clauses, assignment) == (groups//4 if not trial else groups*no)
            coherent = {v: [assignment[v]]*g.size for v, g in enc.clouds.items()}
            padding = [(rng.randrange(2), rng.randrange(2)) for _ in range((nsites-enc.padding)//4)]
            target = enc.word(coherent, zeros, padding)
            enc.check_tables(target)
            pad_breaks = sum(2*(a != b) for a, b in padding)
            assert breaks(target) == pad_breaks
            assert sum(target) == 18*len(clauses)+24*direct_loss(clauses, assignment)+edge_count+2*len(padding)
            assert target[0] == target[1] == 1-assignment[switch]
            spins = {v: [x ^ (rng.randrange(12) == 0) for x in phase] for v, phase in coherent.items()}
            root = enc.clouds[switch].terminals[0]
            spins[switch][root] = 1-assignment[switch]
            minority = 0
            for v, phase in spins.items():
                flip = sum(x != assignment[v] for x in phase)
                if 2*flip >= len(phase):
                    phase[:] = coherent[v]
                    flip = 0
                minority += flip
            flags = [0]*len(clauses)
            if trial % 3 == 1:
                flags[trial] = 1 << (trial % 21)
            elif trial % 3 == 2:
                flags = [rng.getrandbits(21) for _ in clauses]
            failures = sum(f.bit_count() for f in flags)
            damaged = enc.word(spins, flags, padding)
            enc.check_tables(damaged)
            cuts = sum(g.cut(spins[v]) for v, g in enc.clouds.items())
            assert breaks(damaged) == pad_breaks + cuts + failures
            assert 130*cuts >= minority and distance(target, damaged) <= 27*minority+23*failures
            component = root_component(enc.clouds[switch], spins[switch])
            assert spins[switch][root] != assignment[switch]
            healed = {**spins, switch: spins[switch].copy()}
            for u in component:
                healed[switch][u] ^= 1
            erased = enc.word(healed, flags, padding)
            enc.check_tables(erased)
            assert damaged[0] != erased[0] and erased[0] == 1-assignment[switch]
            assert distance(damaged, erased) <= 27*len(component)
            boundary = sum((u in component) != (v in component)
                           for u, v in enc.clouds[switch].edges)
            assert breaks(damaged)-breaks(erased) == boundary
            assert 130*boundary >= len(component)
            # Flip the three parities in the terminal's own table only.
            ports = next(sites for sites, _ in enc.tables if 0 in sites)
            assert len(ports) == 3 and 1 not in ports
            other = target.copy()
            for site in ports:
                other[site] ^= 1
            enc.check_tables(other)
            assert other[0] != other[1] and breaks(other) == pad_breaks+3
            totals['full comparisons'] += 1
            totals['table checks'] += 4*len(enc.tables)
            totals['component vertices'] += len(component)
        totals['printed parities'] += nsites
    return totals


def controls():
    rng = Random(50277)
    assert [v.bit_count() for v in EDITS[:3]] == [24]*3
    assert max(v.bit_count() for v in EDITS[3:]) == 23
    # ln(2) > 1/2 bounds all logarithms by twice their nonnegative increment.
    t_over_m = Fraction(65, 32)
    assert 2*123*t_over_m/2**20 < Fraction(1, 100)
    assert Fraction(1, 32)+4+342*t_over_m/200+Fraction(1, 100)-Fraction(89*24, 32) < -58
    root_error = Fraction(1, 2**20-9)
    assert root_error < Fraction(1, 2**19) and root_error+Fraction(1, 2**58) < Fraction(1, 4)
    print(f"{graph_checks(rng)} cloud cuts checked, including all subsets at one occurrence.")
    print(dict(compiled_checks(rng)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--print-example", choices=("yes", "no"))
    args = parser.parse_args()
    if args.print_example:
        encoder = Encoder(guard(sources(4, args.print_example == "no"))[0])
        print(json.dumps({"edges": encoder.length, "hard_tables": encoder.tables,
                          "matching": "consecutive pairs starting at zero", "read": 0}))
    else:
        controls()
