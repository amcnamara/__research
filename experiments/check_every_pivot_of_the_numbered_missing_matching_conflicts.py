"""Inspect the original remaining clauses on all cross-signs and both proposed pivots."""

from collections import Counter
from hashlib import sha256
from itertools import chain, combinations, permutations

from check_adaptive_rup_pools_on_numbered_matching_permissions import co_graph
from one_permissive_pivot_file_for_minimal_missing_matchings import body_prefix


def conflicts(side):
    board = tuple(tuple(side * i + j for j in range(side)) for i in range(side))
    return [pair for line in (*board, *zip(*board)) for pair in combinations(line, 2)]


def schedule_test(side, pairs):
    cells = range(side * side)
    minimal = [{side * i + j for i, j in enumerate(p)} for p in permutations(range(side))]
    patterns = []
    for missing in minimal:
        desired = sum((a in missing) << j for j, (a, b) in enumerate(pairs))
        forced = sum((a in missing or b in missing) << j for j, (a, b) in enumerate(pairs))
        assert desired.bit_count() == side * (side - 1)
        patterns.append((desired, forced))
    histogram = Counter(sum(schedule & forced == desired for desired, forced in patterns)
                        for schedule in range(1 << len(pairs)))
    assert histogram == {0: 261760, 1: 384}
    classifications = Counter()
    for mask in range(1 << len(cells)):
        active = {i for i in cells if (mask >> i) & 1}
        has_pair = any({a, b} <= active for a, b in pairs)
        has_matching = any(p <= active for p in minimal)
        classifications[has_pair, has_matching] += 1
        assert (has_matching and not has_pair) == (active in minimal)
    return dict(histogram), dict(classifications)


def verify():
    side = 3
    n = 2 * side + 2
    host, prefix, vertices, links, comparators, success = body_prefix(side)
    order = list(combinations(range(n), 2))
    physical = [order.index((i, side + j)) for i in range(side) for j in range(side)]
    board = [host.permissions[edge] for edge in physical]
    assert board == [links[i, side + j] for i in range(side) for j in range(side)]
    cross = set(board)
    retained = [row for row in chain(host.clauses, (row for deleted, row in prefix.ops))
                if all(-literal not in cross for literal in row)]
    pairs = conflicts(side)
    schedules, classifications = schedule_test(side, pairs)
    base = len(host.fields) + 1
    enabled = tuple(host.printed_permissions((1,) * len(order)))
    denied = tuple(host.printed_permissions((0,) * len(order)))
    packet_rows = 0
    frozen = sha256()
    for mask in range(1 << len(board)):
        graph = co_graph(side, mask)
        rows = tuple(host.printed_permissions(graph))
        assert all(rows[8*cell+7] == (enabled if graph[cell] else denied)[8*cell+7]
                   for cell in range(len(order)))
        frozen.update(bytes(graph))

    for position, (e, f) in enumerate(pairs):
        endpoints = [set(order[physical[cell]]) for cell in (e, f)]
        common, = endpoints[0] & endpoints[1]
        chosen = [v for v in range(2 * side) if v != common][:side + 1]
        word = host.lift({v + 1 for v in chosen})
        assert word[board[e]] == word[board[f]] == 0
        for cell, product in enumerate(board):
            word[product] = cell not in (e, f)
        assert all(any(word[abs(literal)] == (literal > 0) for literal in row) for row in retained)
        assert all(word[board[a]] or word[board[b]] for a, b in pairs[:position])

        # The two original switch spellings share the public assignment across all sign masks.
        for cell in range(len(order)):
            cross_cell = physical.index(cell) if cell in physical else None
            signs = (0, 1) if cross_cell is not None else (co_graph(side, 0)[cell],)
            for sign in signs:
                product = host.permissions[cell]
                private = base + 3 * cell
                bits = {product: word[product]}
                if sign or not bits[product]:
                    bits.update((private+offset, 0) for offset in range(3))
                packet = (enabled if sign else denied)[8*cell:8*cell+8]
                if sign and cross_cell is not None:
                    packet = packet[:-1]  # The sole private spelling named for deletion.
                for row in packet:
                    satisfied = any(abs(l) in bits and bits[abs(l)] == (l > 0) for l in row)
                    assert satisfied or sum(abs(l) not in bits for l in row) >= 2
                    packet_rows += 1
                if cross_cell in (e, f) and not sign:
                    assert bits[private] == bits[private+1] == 0
    print("full 512-sign bank, pair matrices, retained body/prefix evaluations, signed packet rows",
          frozen.hexdigest(), len(pairs), len(pairs)*len(retained), packet_rows)
    print("written pivot schedules by permutations accepted, masks by (double hit, contains matching)",
          schedules, classifications)


if __name__ == "__main__":
    verify()
