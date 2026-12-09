"""Try to replace the joint positive clauses with one ordinary counting circuit."""

import argparse
from collections import Counter, deque
from hashlib import sha256
from itertools import chain, combinations
from pathlib import Path
from tempfile import TemporaryDirectory

from check_matching_duality_on_two_cliques_and_isolates import ONE, clique_projection
from check_one_degree_file_on_original_matching_supergraphs import (
    STOCK_SOURCE, co_graph, dimacs_rows, score_repair, stock,
)
from naming_hall_cliques_on_positive_cross_permissions import hall_clique
from recovering_known_row_degrees_in_a_protected_matching_file import build_from_exposure, expose_conflicts


def threshold_file(n, doubles):
    gates = []
    threshold = n + doubles + 1

    def acquire(file, host, board):
        triples = (clause for row in board for clause in combinations(row, 3))
        receipt = expose_conflicts(file, host, board, triples)
        file.add(file.true)
        levels = [file.true] + [-file.true] * threshold
        for z in chain.from_iterable(board):
            updated = [file.true]
            for j in range(1, threshold + 1):
                both = file.both(-z, levels[j - 1])
                either = file.either(levels[j], both)
                gates.append((both, -z, levels[j - 1], all))
                gates.append((either, levels[j], both, any))
                updated.append(either)
            levels = updated
        # At this point all actual denials and all saturated row triples are known.
        file.add(-levels[-1])
        return receipt

    host, file, receipt = build_from_exposure(n, acquire)
    return host, file, receipt, gates


def evaluate_prefix_model(host, file, receipt, gates):
    missing = 0x3311
    completion = missing | (1 << 1)
    # Every left vertex and right vertex 2 stay mutually compatible on both signs.
    word = host.lift({1, 2, 3, 4, 7})
    word.extend(bytes(3 * len(host.permissions)))
    for e, z in enumerate(chain.from_iterable(receipt.board)):
        word[z] = not (completion >> e & 1)
    assert len(word) == file.true
    word.append(1)

    def value(lit):
        return word[abs(lit)] == (lit > 0)

    for out, a, b, operation in gates:
        assert len(word) == out
        word.append(operation((value(a), value(b))))
    terminal = gates[-1][0]
    assert value(terminal)
    last = file.ops.index((False, (-terminal,)))
    prefix = file.ops[:last]
    removals = Counter(row for deleted, row in prefix if deleted)
    kept = 0
    forced_output = False
    for clause in chain(host.clauses, host.printed_permissions(co_graph(4, missing)),
                        (row for deleted, row in prefix if not deleted)):
        if removals[clause]:
            removals[clause] -= 1
            continue
        holds = [lit for lit in clause if value(lit)]
        assert holds
        forced_output |= holds == [terminal]
        kept += 1
    assert not any(removals.values()) and forced_output
    return kept, terminal


def read_hall_word(path, host):
    n, labels = clique_projection(10, 5)
    assert n == 4
    with path.open("rb") as source:
        packets = list(deque(source, maxlen=8 * len(labels)))
    inputs = [None] * (n * n)
    for j, (site, label) in enumerate(zip(host.permissions, labels, strict=True)):
        a = len(host.fields) + 3 * j + 1
        product, sign, b, zero = map(int, packets[8 * j + 7].split())
        assert (product, abs(sign), b, zero) == (-site, a, a + 1, 0)
        if label >= 0:
            assert inputs[label] is None
            inputs[label] = int(sign < 0)
        else:
            assert (sign < 0) == (label == ONE)
    assert None not in inputs
    program = hall_clique(n)
    values = program.circuit.evaluate(inputs, 1)
    chosen = {i + 1 for i, (yes, _) in enumerate(program.vertices) if values[yes]}
    if not chosen:
        return chosen, None
    word = host.lift(chosen)
    word.extend(bytes(3 * len(host.permissions)))
    return chosen, word


def run(upstream, temp):
    assert sha256((upstream / "drat-trim.c").read_bytes()).hexdigest() == STOCK_SOURCE
    host, file, receipt, gates = threshold_file(4, 2)
    rows, terminal = evaluate_prefix_model(host, file, receipt, gates)
    frozen = temp / "counter.drat"
    file.dump(frozen)
    print("Live clauses in actual prefix model, forbidden output unit, operations, file SHA-256:",
          rows, -terminal, len(file.ops), sha256(frozen.read_bytes()).hexdigest(), flush=True)
    names = len(host.fields) + 3 * len(host.permissions)
    clauses = len(host.clauses) + 8 * len(host.permissions)
    body = f"p cnf {names} {clauses}\n".encode() + dimacs_rows(host.clauses)
    for mask in (17180, 50225, 0x3311, 49505):
        path = temp / "received.cnf"
        path.write_bytes(body + dimacs_rows(host.printed_permissions(co_graph(4, mask))))
        ok, log = stock(upstream / "drat-trim", path, frozen, ("-f", "-I"))
        assert not ok
        failed = [s for s in log if "RAT check on proof pivot failed" in s]
        assert failed and failed[-1].endswith(f" {-terminal} 0"), failed[-2:]
        chosen, word = read_hall_word(path, host)
        assert bool(chosen) == (mask in (0x3311, 49505))
        if word is not None:
            assert score_repair(path, word, expected_rows=clauses)[1] == clauses
        print("Mask, failed unit, named Hall set, original word SHA-256:", mask, -terminal,
              sorted(chosen), sha256(word[1:]).hexdigest() if word is not None else None, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="pnp-histogram-count-unit-") as directory:
        run(args.upstream.resolve(), Path(directory))
