"""Build one forward DRAT file from the host size, independently of the permutation."""

from collections import Counter
from itertools import combinations
from pathlib import Path

from fixed_rup_proofs_on_numbered_triangle_free_residuals import OriginalRup
from pinned_gate_sign_cnf import zero_pad_rows
from width_three_consequences_of_numbered_clique_panels import (
    LiteralGateProof, NumberedCliqueInput, public_host,
)


class DratFile:
    def __init__(self, last):
        self.last = last
        self.ops = []
        self.gates = Counter()
        self.true = self.fresh()

    def fresh(self):
        self.last += 1
        return self.last

    def add(self, *items):
        row = tuple(dict.fromkeys(items))
        if any(-v in row for v in row):
            return
        self.ops.append((False, row))

    def remove(self, row):
        self.ops.append((True, tuple(row)))

    def either(self, a, b):
        v = self.fresh()
        self.gates["or"] += 1
        self.add(v, -a)
        self.add(v, -b)
        self.add(-v, a, b)
        return v

    def both(self, a, b):
        v = self.fresh()
        self.gates["and"] += 1
        self.add(-v, a)
        self.add(-v, b)
        self.add(v, -a, -b)
        return v

    def mux(self, select, yes, no):
        if yes == no:
            return yes
        v = self.fresh()
        self.gates["mux"] += 1
        self.add(-v, -select, yes)
        self.add(v, -select, -yes)
        self.add(-v, select, no)
        self.add(v, select, -no)
        return v

    def split(self, goal, cases):
        """Enumerate bounded hypotheses and resolve their printed conditional conclusions."""
        cases = tuple(dict.fromkeys(abs(v) for v in cases))

        def visit(depth, guard):
            if depth < len(cases):
                v = cases[depth]
                visit(depth + 1, (*guard, v))
                visit(depth + 1, (*guard, -v))
            self.add(*goal, *guard)

        visit(0, ())

    def equal(self, a, b, cases):
        if a != b:
            self.split((-a, b), cases)
            self.split((a, -b), cases)

    def dump(self, dest):
        with Path(dest).open('w', encoding='ascii', newline='\n') as out:
            for deleted, row in self.ops:
                prefix = 'd ' if deleted else ''
                out.write(prefix + ' '.join(map(str, (*row, 0))) + '\n')


class PrefixCounts:
    def __init__(self, file, values, h):
        self.file = file
        self.values = list(values)
        self.h = h
        self.count = [[file.true, *([-file.true] * h)]]
        for x in self.values:
            self.count.append(self.step(x, self.count[-1]))

    def step(self, x, prior):
        levels = [self.file.mux(x, prior[j - 1], prior[j]) for j in range(1, self.h + 1)]
        return [self.file.true, *levels]

    def change(self, j, left, right, extra=()):
        """The adjacent pair has the same sum on either side of the comparator or switch."""
        a, b = self.values[j:j + 2]
        self.values[j:j + 2] = left, right
        prior = self.count.copy()
        for k in range(j, len(self.values)):
            x = self.values[k]
            self.count[k + 1] = self.step(x, self.count[k])
            if k == j:
                continue
            cases = (a, b, *extra) if k == j + 1 else (x,)
            for h in range(1, self.h + 1):
                self.file.equal(prior[k + 1][h], self.count[k + 1][h], cases)


def physical(literal):
    assert abs(literal) > 1
    return literal - 1 if literal > 0 else literal + 1


def body_prefix(side):
    """Trace only the fixed sorter and the selected-vertices-to-product implications."""
    host = public_host(2 * side + 2)
    all_enabled = (1,) * len(host.permissions)
    rows = [*host.clauses, *host.printed_permissions(all_enabled)]
    native = LiteralGateProof(NumberedCliqueInput(rows), solver_factory=OriginalRup)
    solver = native.solver
    links = {}
    todo = [solver.facts[frozenset((native.success,))]]
    for j, (u, v) in enumerate(host.network.edges):
        a, b = native.vertex[u], native.vertex[v]
        low, _ = native.products[a, b]
        assert physical(low) == host.permissions[j]
        todo.append(solver.facts[frozenset((low, -a, -b))])
        links[u - 1, v - 1] = physical(low)
    for *_, conjunction, disjunction in native.comparators:
        todo.extend(conjunction | disjunction)
    used = set()
    while todo:
        line = todo.pop()
        if line in used:
            continue
        used.add(line)
        todo.extend(solver.proof.steps[line].parents)
    file = DratFile(len(host.fields) + 3 * len(host.permissions))
    for line in sorted(used):
        step = solver.proof.steps[line]
        row = tuple(sorted(map(physical, step.clause), key=abs))
        assert all(abs(l) <= len(host.fields) for l in row)
        if step.rule != 'A':
            assert step.rule in ('RUP', 'resolution')
            file.add(*row)
    comparators = [tuple(map(physical, r[:4])) for r in native.comparators]
    vertices = list(map(physical, native.vertex[1:]))
    return host, file, vertices, links, comparators, physical(native.success)


def expose(file, host, side, links):
    """Remove the enabled spelling, add row and column conflicts, then read the pads."""
    board = [[links[i, side + j] for j in range(side)] for i in range(side)]
    cross = {z for row in board for z in row}
    # Keep every occurrence when deleting clauses with a negative board product.
    derived = tuple(row for deleted, row in file.ops if not deleted)
    for collection in (host.clauses, derived):
        for row in collection:
            if any(-l in cross for l in row):
                file.remove(row)
    all_private = set()
    for j, z in enumerate(host.permissions):
        a = len(host.fields) + 3 * j + 1
        all_private.update(map(frozenset, zero_pad_rows((a, a + 1, a + 2))))
        if z in cross:
            file.remove((-z, -a, a + 1))
    for line in (*board, *zip(*board)):
        for e, f in combinations(line, 2):
            file.add(e, f)
    assert not any(frozenset(row) in all_private for deleted, row in file.ops if deleted)
    for j in range(len(host.permissions)):
        a = len(host.fields) + 3 * j + 1
        b = a + 1
        for clause in ((-a, -b), (-a, b), (-a,), (a, -b), (-b,)):
            file.add(*clause)
    for line in (*board, *zip(*board)):
        file.add(*(-e for e in line))
    return board


def original_selection_count(file, vertices, comparators, success, h):
    """Certify the original sorter and restore the counter on its input order."""
    n = len(vertices)
    file.add(file.true)
    counts = PrefixCounts(file, vertices, h)
    initial = counts.count.copy()
    # Certify the given insertion sorter, including the sorted output prefix.
    cursor = 0
    for end in range(1, n):
        for j in reversed(range(end)):
            a, b, low, high = comparators[cursor]
            cursor += 1
            assert counts.values[j:j + 2] == [a, b]
            counts.change(j, high, low)
            if j + 2 <= end:
                file.add(-counts.values[j + 2], low)
            if j == 0:
                file.add(-low, high)
    assert cursor == len(comparators) and counts.values[h - 1] == success
    # Propagate every known lower threshold through each remaining unknown input.
    for prefix in counts.count[h:-1]:
        for threshold in prefix[1:]:
            file.add(threshold)
    file.add(counts.count[-1][h])
    file.add(initial[-1][h])

    counts.values = list(vertices)
    counts.count = initial.copy()
    for isolated in vertices[-2:]:
        file.add(-isolated)
    return counts


def install_count(file, vertices, comparators, success, board):
    side = len(board)
    h = side + 1
    counts = original_selection_count(file, vertices, comparators, success, h)
    # Route the selected right bits by their now-known row labels.
    labels = [[-board[i][j] for i in range(side)] for j in range(side)]
    for end in range(1, side):
        for j in reversed(range(end)):
            a, b = labels[j:j + 2]
            inversion = [file.both(a[y], b[x]) for x, y in combinations(range(side), 2)]
            # One-hot labels are fixed after the private-pad deductions.
            control = inversion[0]
            for bit in inversion[1:]:
                control = file.either(control, bit)
            labels[j] = [file.mux(control, y, x) for x, y in zip(a, b)]
            labels[j + 1] = [file.mux(control, x, y) for x, y in zip(a, b)]
            k = side + j
            u, v = counts.values[k:k + 2]
            first, second = file.mux(control, v, u), file.mux(control, u, v)
            counts.change(k, first, second, (control,))
    for i in range(side):
        file.add(-vertices[i], -counts.values[side + i])
    for i in range(side):
        # Move right bit i left to the position directly after left bit i.
        for j in reversed(range(2 * i + 1, side + i)):
            u, v = counts.values[j:j + 2]
            counts.change(j, v, u)
    for i in range(side):
        pair = counts.values[2 * i:2 * i + 2]
        assert pair[0] == vertices[i]
        for level in range(i + 2, h + 1):
            file.split((-counts.count[2 * i + 2][level],), pair)
    file.add(-counts.count[-1][h])
    file.add()


def build(side):
    if side < 2:
        raise ValueError("two matched rows are needed for a nontrivial routing switch")
    host, file, vertices, links, comparators, success = body_prefix(side)
    checkpoint = len(file.ops)
    board = expose(file, host, side, links)
    install_count(file, vertices, comparators, success, board)
    return host, file, checkpoint
