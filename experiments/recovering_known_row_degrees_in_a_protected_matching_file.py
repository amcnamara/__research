"""Expose a bounded, known missing degree by alternate pivots in the original CNF."""

from dataclasses import dataclass
from itertools import combinations

from kleene_matching_on_partial_permissions import augmenting_matcher
from one_permissive_pivot_file_for_minimal_missing_matchings import body_prefix, install_count


@dataclass
class RowExposure:
    board: tuple
    conflicts: tuple
    body_deletions: int
    prefix_deletions: int


def expose_conflicts(file, host, board, conflicts):
    cross = {z for row in board for z in row}
    prefix = tuple(row for deleted, row in file.ops if not deleted)
    removals = []
    for collection in (host.clauses, prefix):
        start = len(file.ops)
        for row in collection:
            if any(-literal in cross for literal in row):
                file.remove(row)
        removals.append(len(file.ops)-start)

    for j, z in enumerate(host.permissions):
        if z in cross:
            a = len(host.fields)+3*j+1
            file.add(-a, a+1)
            # Under the negation of a conflict this makes every enabled
            # opponent immediately true, including on a later pivot trial.
            file.add(z, -a)
    conflicts = tuple(conflicts)
    for row in conflicts:
        file.add(*row)

    for j in range(len(host.permissions)):
        a = len(host.fields)+3*j+1
        b = a+1
        for row in ((-a, -b), (-a, b), (-a,), (a, -b), (-b,)):
            file.add(*row)
    return RowExposure(board, conflicts, *removals)


def expose(file, host, board, degrees):
    conflicts = (clause for row, k in zip(board, degrees, strict=True)
                 for clause in combinations(row, k+1))
    return expose_conflicts(file, host, board, conflicts)


def selected_matching(file, board):
    """Translate the existing named augmenting-path circuit into propagating gates."""
    side = len(board)
    circuit, outputs = augmenting_matcher(side, return_witness=True)
    values = [-z for row in board for z in row]
    file.add(file.true)
    for table, parents in circuit.gates:
        if not parents and table in (0, 1):
            value = file.true if table else -file.true
        elif len(parents) == 1 and table == 1:
            value = -values[parents[0]]
        elif len(parents) == 2 and table in (8, 14):
            operation = file.both if table == 8 else file.either
            value = operation(values[parents[0]], values[parents[1]])
        else:
            raise ValueError("unexpected gate in the named matching circuit")
        values.append(value)
    return tuple(tuple(values[index] for index in outputs[i:i+side])
                 for i in range(0, len(outputs), side))


def build_from_exposure(side, acquire):
    host, file, vertices, links, comparators, success = body_prefix(side)
    board = tuple(tuple(links[i, side+j] for j in range(side)) for i in range(side))
    receipt = acquire(file, host, board)
    matching = selected_matching(file, board)
    for row in matching:
        file.add(*row)
    # The count suffix takes negated one-hot labels. Its pair clauses still
    # depend on the original denied products in the received physical CNF.
    labels = tuple(tuple(-selected for selected in row) for row in matching)
    install_count(file, vertices, comparators, success, labels)
    return host, file, receipt


def build(degrees):
    degrees = tuple(degrees)
    side = len(degrees)
    if side < 2 or any(type(k) is not int or not 0 <= k <= side for k in degrees):
        raise ValueError("expected a missing degree in 0..n for each of at least two rows")
    return build_from_exposure(side, lambda file, host, board: expose(file, host, board, degrees))
