"""Verify a fifty-address search menu on mixed, complementary, and binary pairs."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import prod

from check_balanced_opposite_clause_menus_on_native_rows import (
    CLAUSES, LAW, false, numbered_block, price,
)
from check_sat_loss_at_five_row_junctions import literal_masks, print_native


def signed(row, site):
    return 1 if site in row else -1


@dataclass(frozen=True)
class Gadget:
    rows: tuple
    sites: tuple
    fixed: tuple
    mass: Fraction

    def ports(self):
        if self.fixed:
            i, j = self.fixed
            return ((i,), (j,), (i, j))
        return tuple(combinations(self.sites, 2))


def decompose(rows, probabilities):
    by_scope = defaultdict(lambda: [[], []])
    for i, row in enumerate(rows):
        scope = tuple(sorted(map(abs, row)))
        assert len(set(scope)) == len(scope) == 3
        parity = sum(lit < 0 for lit in row) % 2
        by_scope[scope][parity].append(i)
    remaining = list(probabilities)
    gadgets = []
    for scope, (even, odd) in by_scope.items():
        for left in even:
            for right in odd:
                part = min(remaining[left], remaining[right])
                if part:
                    fixed = tuple(v for v in scope if signed(rows[left], v) == signed(rows[right], v))
                    assert len(fixed) in (0, 2)
                    gadgets.append(Gadget((left, right), scope, fixed, 2 * part))
                    remaining[left] -= part
                    remaining[right] -= part
    assert not any(remaining)
    assert sum(g.mass for g in gadgets) == 1
    return gadgets


def port_law(rows, gadgets):
    ports = defaultdict(list)
    for gid, g in enumerate(gadgets):
        for port in g.ports():
            values = {prod(signed(rows[r], v) for v in port) for r in g.rows}
            sign, = values
            ports[port, sign].append(gid)
    for (port, sign), ids in ports.items():
        assert sum(gadgets[g].mass for g in ids) == sum(gadgets[g].mass for g in ports[port, -sign])
    return ports


def allocate(rows, center, partners):
    reference = rows[center.rows[0]]
    lists = [list(center.rows), list(center.rows)]
    if center.fixed:
        i, j = center.fixed
        for anchor, partner in enumerate(partners[:2]):
            assert partner.fixed and (i, j)[anchor] in partner.fixed
            lists[anchor].extend(partner.rows)
        for r in partners[2].rows:
            i_agrees = signed(reference, i) == signed(rows[r], i)
            j_agrees = signed(reference, j) == signed(rows[r], j)
            assert i_agrees != j_agrees
            lists[0 if i_agrees else 1].append(r)
    else:
        x, y, z = center.sites
        tails = {(x, y): x, (y, z): y, (x, z): z}
        for port, partner in zip(center.ports(), partners):
            tail = tails[port]
            for r in partner.rows:
                anchor = int(signed(reference, tail) != signed(rows[r], tail))
                lists[anchor].append(r)
    assert sum(map(len, lists)) == 10
    for selected in lists:
        assert len(selected) == len(set(selected))
        for r, s in combinations(selected, 2):
            assert any(-lit in rows[s] for lit in rows[r])
    return tuple(tuple(sorted(selected)) for selected in lists)


def allocate_law(rows, probabilities, gadgets):
    ports = port_law(rows, gadgets)
    allocations = Counter()
    slot_masses = [Counter() for _ in range(2)]
    partner_masses = Counter()
    outcomes = repeats = 0
    for center in gadgets:
        candidates = []
        for port in center.ports():
            sign = prod(signed(rows[center.rows[0]], v) for v in port)
            group = ports[port, -sign]
            total = sum(gadgets[g].mass for g in group)
            candidates.append([(g, gadgets[g].mass / total) for g in group])
        for triple in product(*candidates):
            indices, weights = zip(*triple)
            mass = center.mass * prod(weights)
            for g in indices:
                partner_masses[g] += mass
            outcomes += 1
            repeats += len(set(indices)) < 3
            pair = allocate(rows, center, [gadgets[g] for g in indices])
            for oriented in (pair, pair[::-1]):
                allocations[oriented] += mass / 2
                for anchor, selected in enumerate(oriented):
                    for i in selected:
                        slot_masses[anchor][i] += mass / 2
    assert sum(allocations.values()) == 1
    for anchor in (0, 1):
        assert [slot_masses[anchor][i] for i in range(len(rows))] == [5 * p for p in probabilities]
    assert [partner_masses[g] for g in range(len(gadgets))] == [3 * g.mass for g in gadgets]
    assert all(allocations[pair[::-1]] == p for pair, p in allocations.items())
    return allocations, outcomes, repeats


def verify_printer(rows, probabilities, allocations, decorated):
    anchor, last, blocks = print_native(rows, decorated)
    word_count = 1 << (anchor - 1)
    step = 7 if decorated else 5
    width = 3 * step + 4
    oriented = [(a, step + a, 2 * step + a, 3 * step + a, 3 * step + 2 + a) for a in (0, 1)]
    addresses = set(oriented[0]) | set(oriented[1])
    for pair in allocations:
        native = {r * width + i for a, selected in enumerate(pair) for r in selected for i in oriented[a]}
        assert len(native) == 50

    masks = literal_masks([row for block in blocks for row in block])
    scopes = [sum(1 << (abs(lit) - 1) for lit in row) for row in rows]
    fills = {}
    visits = 0
    for r, scope in enumerate(scopes):
        for raw in range(word_count):
            if raw & scope != raw:
                continue
            for a in (0, 1):
                options, scores = numbered_block(blocks[r], raw, anchor, a, oriented[a])
                assert len(options) == (5 if false(rows[r], raw) else 1)
                fills[r, raw, a] = options
                visits += scores

    actual_marginal = Counter()
    completed = budgets = 0
    for raw in range(word_count):
        failed_old = {r for r, row in enumerate(rows) if false(row, raw)}
        assert sum(probabilities[r] for r in failed_old) == Fraction(1, 8)
        for a in (0, 1):
            hit_mass = Counter()
            for pair, p in allocations.items():
                count = sum(r in failed_old for r in pair[a])
                hit_mass[count] += p
            assert hit_mass == {0: Fraction(3, 8), 1: Fraction(5, 8)}
            for k in range(1, 51):
                assert sum(p * price(50, count, k) for count, p in hit_mass.items()) == Fraction(k, 80)
                budgets += 1
            options = [fills[r, raw & scope, a] for r, scope in enumerate(scopes)]
            pword = Fraction(1, 2 * word_count * prod(map(len, options)))
            for completion in product(*options):
                actual = raw | (a << (anchor - 1))
                expected = set()
                for r, (i, private) in enumerate(completion):
                    actual |= private
                    if i is not None:
                        expected.add(width * r + i)
                assert actual.bit_length() <= last
                failed = {i for i, (p, n) in enumerate(masks) if not (p & actual) and n & actual == n}
                assert failed == expected
                # Only the active anchor can hit a selected row in this full word.
                assert all(i % width in oriented[a] for i in failed)
                for i in failed:
                    actual_marginal[i] += pword
                completed += 1
    assert all(actual_marginal[i] == (Fraction(1, 80) if i % width in addresses else 0)
               for i in range(len(masks)))
    return visits, completed, budgets


def main():
    faces = ((1, 2, 3), (1, -2, 4), (1, -3, 6), (1, -4, -6),
             (2, -3, 5), (2, 4, -5), (3, 5, 6), (4, 5, -6))
    octahedron = tuple(r for face in faces for r in (face, tuple(-v for v in face)))
    binary = tuple((i, j, sign * dummy) for dummy, (i, j) in
                   enumerate(product((-1, 1), (-2, 2)), 3) for sign in (-1, 1))
    mixture = Counter({r: p * Fraction(3, 4) for r, p in zip(CLAUSES, LAW)})
    for r in binary:
        mixture[r] += Fraction(1, 32)
    fixtures = (('fractional', CLAUSES, LAW), ('complementary', octahedron, [Fraction(1, 16)] * 16),
                ('binary', binary, [Fraction(1, 8)] * 8),
                ('unequal gadget masses', tuple(mixture), tuple(mixture.values())))
    total_repeats = 0
    for name, rows, probabilities in fixtures:
        gadgets = decompose(rows, probabilities)
        binary_count = sum(bool(g.fixed) for g in gadgets)
        if name == 'fractional':
            assert 0 < binary_count < len(gadgets)
            assert len(set(probabilities)) > 1
        elif name == 'unequal gadget masses':
            assert 0 < binary_count < len(gadgets) and len({g.mass for g in gadgets}) > 1
        elif name == 'binary':
            assert binary_count == len(gadgets)
        else:
            assert binary_count == 0
        allocations, draws, repeats = allocate_law(rows, probabilities, gadgets)
        total_repeats += repeats
        if name == 'fractional':
            assert repeats and any(len(left) != len(right) for left, right in allocations)
        print(name, 'gadgets, binary gadgets, ordered draws, draws with a repeated partner, allocations',
              len(gadgets), binary_count, draws, repeats, len(allocations))
        for decorated in (False, True):
            print('decorated', decorated, 'literal row scores, full words, budget tests',
                  *verify_printer(rows, probabilities, allocations, decorated))
    assert total_repeats > 0


if __name__ == '__main__':
    main()
