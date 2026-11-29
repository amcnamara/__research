"""Reproduce the fixed-host projection, raw SAT control and one-failed-clause endpoints."""

import shutil
import subprocess
import tempfile
from collections import Counter
from itertools import chain, combinations, product
from math import comb
from random import Random

from clique_permissions_on_a_three_occurrence_cover import (
    CliqueNetwork, PermissionHost, best_inside, cubic_rows, truth,
)


def old_loss(clauses, bits):
    return sum(not any(truth(bits, literal) for literal in row) for row in clauses)


def local_controls():
    for comparator in (False, True):
        valid = []
        for word in product(range(2), repeat=6 + comparator):
            a, b, z, x, y, t = word[:6]
            if 1-a+z+x != 1 or 1-b+z+y != 1 or x+y+t != 1:
                continue
            if comparator and 1-word[6]+z+1-t != 1:
                continue
            assert z == a*b and (not comparator or word[6] == (a | b))
            valid.append((a, b))
        assert sorted(valid) == list(product(range(2), repeat=2))
    cyclic_words = 0
    for length in (6, 12, 18):
        stride = length // 3
        for j in range(stride):
            ends = {(i+offset) % length for i in (j, j+stride, j+2*stride) for offset in (0, 1)}
            assert len(ends) == 6
        for word in product(range(2), repeat=length):
            if all(word[i] <= word[(i+1) % length] for i in range(length)):
                assert len(set(word)) == 1
            cyclic_words += 1
    for ports in product(range(2), repeat=3):
        ring = [b for pair in zip(best_inside(ports), ports) for b in pair] * 2
        loss = sum(sum(ring[j:j+3]) != 1 for j in range(6))
        assert (loss == 0) == (sum(ports) == 1)
        if not any(ports):
            assert loss == 2
    return cyclic_words


def check_regular(rows):
    pairs = Counter(tuple(sorted(pair)) for row in rows for pair in combinations(map(abs, row), 2))
    assert all(a != b and count == 1 for (a, b), count in pairs.items())
    degree = Counter(abs(v) for row in rows for v in row)
    assert set(degree.values()) == {3} and len(degree) == len(rows)
    return len(pairs)


def network_checks():
    words = port_pairs = 0
    for n in range(2, 9):
        for k in range(1, n):
            network = CliqueNetwork(n, k)
            regular, _, _ = cubic_rows(network.rows)
            assert len(regular) == 24 * (7*comb(n, 2) + 1)
            port_pairs += check_regular(regular)
            for mask in range(1 << n):
                selected = {i+1 for i in range(n) if mask >> i & 1}
                bits = network.evaluate(selected)
                assert [bits[v] for v in network.sorted_bits] == sorted(bits[1:n+1], reverse=True)
                assert sum(sum(truth(bits, v) for v in row) != 1 for row in network.rows) == (len(selected) != k)
                assert [bits[v] for v in network.edge_bits] == [
                    int({a, b} <= selected) for a, b in network.edges]
                words += 1
    return words, port_pairs


def projection_checks():
    cases = 0
    for n in range(2, 6):
        base = tuple(combinations(range(n), 2))
        for k in range(2, n+1):
            universal = set(range(n, 2*n-k))
            subsets = list(combinations(range(2*n), n))
            required = []
            for selected in subsets:
                if any(v >= 2*n-k for v in selected):
                    continue
                required.append(sum(1 << i for i, (a, b) in enumerate(base)
                                    if {a, b} <= set(selected) - universal))
            old = [sum(1 << i for i, (a, b) in enumerate(base) if a in c and b in c)
                   for c in combinations(range(n), k)]
            for graph in range(1 << len(base)):
                assert any(mask & ~graph == 0 for mask in required) == any(
                    mask & ~graph == 0 for mask in old)
                cases += 1
    return cases


def literal_checks():
    rng = Random(3033)
    checked = proper = 0
    controls = []
    for n, k in ((3, 2), (4, 2), (6, 3)):
        host = PermissionHost(n, k)
        m = len(host.port_rows)
        assert len(host.clauses) == 154*m and len(host.fields) == 60*m
        degree = Counter(abs(v) for row in host.clauses for v in row)
        assert max(degree.values()) == 8 and all(degree[p] == 7 for p in host.permissions)
        assert len(set(host.permissions)) == comb(n, 2)
        selected = set(range(1, k+1))
        graph = [int({a, b} <= selected) for a, b in host.network.edges]
        pins = list(host.printed_permissions(graph))
        degree.update(abs(v) for row in pins for v in row)
        assert max(degree.values()) == 8
        assert all(len(set(map(abs, row))) == 3 for row in chain(host.clauses, pins))
        proper += len(host.clauses) + len(pins)
        bits = host.lift(selected)
        bits.extend([0] * (3*len(graph)))
        assert old_loss(host.clauses, bits) == old_loss(pins, bits) == 0
        checked += len(host.clauses) + len(pins)
        graph[0] = 0
        denied = list(host.printed_permissions(graph))
        assert len(pins) == len(denied) and sum(a != b for a,b in zip(pins, denied)) == 1
        assert old_loss(denied, bits) == 1
        checked += len(denied)
        empty = host.lift(())
        empty.extend([0] * (3*len(graph)))
        assert old_loss(host.clauses, empty) == 12 and old_loss(denied, empty) == 0
        checked += len(host.clauses) + len(denied)
        # Relabel all sites, reverse independent literal conventions, and permute printed rows.
        if n == 3:
            perm = list(range(1, len(bits)))
            rng.shuffle(perm)
            labels = [0, *(v if rng.randrange(2) else -v for v in perm)]
            shuffled_bits = bytearray(len(bits))
            for i, label in enumerate(labels[1:], 1):
                shuffled_bits[abs(label)] = bits[i] ^ (label < 0)
            scr = [tuple(labels[v] if v > 0 else -labels[-v] for v in row)
                   for row in chain(host.clauses, denied)]
            rng.shuffle(scr)
            assert old_loss(scr, shuffled_bits) == 1
            assert [truth(shuffled_bits, labels[p]) for p in host.permissions] == [
                bits[p] for p in host.permissions]
            checked += len(scr)
        controls.append((n, k, len(host.fields), len(host.clauses), len(pins)))
    return checked, proper, controls


def independent_sat():
    executable = shutil.which("z3")
    if executable is None:
        raise RuntimeError("the independent literal DIMACS control requires z3 on PATH")
    solved = accepted = model_rows = 0
    for n, k in ((3, 2), (6, 3)):
        host = PermissionHost(n, k)
        edges = host.network.edges
        masks = range(1 << len(edges)) if n == 3 else (
            0, sum(1 << i for i, (_, b) in enumerate(edges) if b <= k),
            sum(1 << i for i, (a, b) in enumerate(edges) if b <= k and (a, b) != (1, 2)),
            sum(1 << i for i, (a, b) in enumerate(edges) if (a <= k) != (b <= k)),
        )
        with tempfile.NamedTemporaryFile(mode="w", suffix=".cnf") as stream:
            sites = len(host.fields) + 3*len(edges)
            total = len(host.clauses) + 8*len(edges)
            stream.write(f"p cnf {sites} {total}\n")
            stream.writelines(f"{a} {b} {c} 0\n" for a,b,c in host.clauses)
            boundary = stream.tell()
            for mask in masks:
                graph = [mask >> i & 1 for i in range(len(edges))]
                expected = any(all(graph[i] for i, (u, v) in enumerate(edges) if u in c and v in c)
                               for c in combinations(range(1, n+1), k))
                pins = list(host.printed_permissions(graph))
                stream.seek(boundary)
                stream.truncate()
                stream.writelines(f"{a} {b} {c} 0\n" for a,b,c in pins)
                stream.flush()
                reply = subprocess.run([executable, "-dimacs", stream.name], capture_output=True,
                                       check=True, text=True).stdout.splitlines()
                assert reply[0] == ("s SATISFIABLE" if expected else "s UNSATISFIABLE")
                if expected:
                    signs = [int(v) for line in reply[1:] if line.startswith("v ") for v in line[2:].split()]
                    word = bytearray(sites+1)
                    assert {abs(v) for v in signs if v} == set(range(1, sites+1))
                    for v in signs:
                        if v:
                            word[abs(v)] = int(v > 0)
                    assert old_loss(chain(host.clauses, pins), word) == 0
                    assert sum(word[p] for p in host.permissions) == comb(k, 2)
                    model_rows += total
                accepted += expected
                solved += 1
    return solved, accepted, model_rows


if __name__ == "__main__":
    print("direct cycle words", local_controls(), flush=True)
    print("network assignments, linear port pairs", network_checks(), flush=True)
    print("constant-and-wire half-clique projections", projection_checks(), flush=True)
    print("scored rows, checked proper scopes, named hosts", literal_checks(), flush=True)
    print("independent DIMACS decisions, satisfiable cases, verified model rows", independent_sat())
