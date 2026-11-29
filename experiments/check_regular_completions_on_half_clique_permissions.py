"""Enumerate legal factors independently of cubic edge colorings and the raw verifier."""

import shutil
import subprocess
import tempfile
from itertools import chain, combinations, product
from random import Random

import networkx as nx

from check_clique_permissions_on_a_three_occurrence_cover import old_loss
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from regular_completions_on_half_clique_permissions import (
    color_from_half_set, cubic_instance, factor_cycles, half_set_from_color, normalized,
)


def perfect_matchings(graph, remaining):
    if not remaining:
        yield frozenset()
        return
    a = min(remaining)
    for b in set(graph[a]) & remaining:
        for rest in perfect_matchings(graph, remaining - {a, b}):
            yield rest | {tuple(sorted((a, b)))}


def literal_colorings(graph):
    edges = sorted(normalized(graph.edges))
    used = [set() for _ in graph]
    answer = {}

    def visit(j):
        if j == len(edges):
            yield dict(answer)
            return
        a, b = edges[j]
        for color in {0, 1, 2} - used[a] - used[b]:
            used[a].add(color)
            used[b].add(color)
            answer[a, b] = color
            yield from visit(j + 1)
            used[a].remove(color)
            used[b].remove(color)

    yield from visit(0)


def no_matching():
    graph = nx.Graph()
    for j in range(3):
        a, b, c, d, middle = range(1 + 5*j, 6 + 5*j)
        graph.add_edges_from(((a, c), (a, d), (b, c), (b, d), (c, d),
                              (a, middle), (b, middle), (0, middle)))
    return graph


def cubic_controls():
    rng = Random(63033)
    inputs = factors = checks = pairs = yes = no = mixed = replaced = 0
    all_edges = list(combinations(range(6), 2))
    graphs = [nx.complete_graph(4), nx.petersen_graph(), no_matching()]
    for subset in combinations(all_edges, 9):
        if [sum(v in edge for edge in subset) for v in range(6)] == [3]*6:
            g = nx.Graph()
            g.add_nodes_from(range(6))
            g.add_edges_from(subset)
            graphs.append(g)
    for n in (8, 10, 12):
        graphs.extend(nx.random_regular_graph(3, n, seed=rng.randrange(1 << 30)) for _ in range(8))
    for graph in graphs:
        g, supplied = cubic_instance(graph)
        assert all(len(cycle) >= 3 for cycle in factor_cycles(len(g), supplied))
        if len(g) != len(graph):
            assert not list(perfect_matchings(graph, set(graph)))
            assert not list(literal_colorings(graph))
            replaced += 1
        expected = {tuple(sorted(c.items())) for c in literal_colorings(g)}
        observed = set()
        existence = []
        edges = normalized(g.edges)
        for matching in perfect_matchings(g, set(g)):
            factor = edges - matching
            cycles = factor_cycles(len(g), factor)
            assert sum(map(len, cycles)) == len(g)
            legal = all(len(c) % 2 == 0 for c in cycles)
            if len(g) <= 10:
                for selection in combinations(g, len(g)//2):
                    chosen = set(selection)
                    half = all(not ({a, b} <= chosen) for a, b in factor)
                    checks += 1
                    if half:
                        assert legal and color_from_half_set(g, factor, chosen)
                direct = nx.Graph()
                direct.add_nodes_from(g)
                direct.add_edges_from(factor)
                assert legal == nx.is_bipartite(direct)
            if legal:
                for orientation in product((0, 1), repeat=len(cycles)):
                    chosen = {v for r, b in zip(cycles, orientation, strict=True) for v in r[b::2]}
                    colors = color_from_half_set(g, factor, chosen)
                    assert half_set_from_color(g, colors) == (factor, chosen)
                    observed.add(tuple(sorted(colors.items())))
                    pairs += 1
            factors += 1
            existence.append(legal)
        assert existence and observed == expected
        yes += any(existence)
        no += not any(existence)
        mixed += any(existence) and not all(existence)
        inputs += 1
    assert no and replaced and mixed
    return inputs, factors, checks, pairs, yes, no, mixed, replaced


def native_controls():
    total = full_words = physical_sat = physical_unsat = solver_rows = 0
    results = []
    for name, graph in (("K4", nx.complete_graph(4)), ("K33", nx.complete_bipartite_graph(3, 3)),
                        ("prism", nx.circular_ladder_graph(3)), ("Petersen", nx.petersen_graph())):
        graph, _ = cubic_instance(graph)
        n = len(graph)
        host = PermissionHost(n, n//2)
        edges = tuple((a - 1, b - 1) for a, b in host.network.edges)
        hist = {}
        tested = set()
        for matching in perfect_matchings(graph, set(graph)):
            factor = normalized(graph.edges) - matching
            rings = factor_cycles(n, factor)
            lengths = tuple(sorted(map(len, rings)))
            hist[lengths] = hist.get(lengths, 0) + 1
            if lengths in tested:
                continue
            tested.add(lengths)
            allowed = [int(e not in factor) for e in edges]
            pins = list(host.printed_permissions(allowed))
            rows = len(host.clauses) + len(pins)
            sites = len(host.fields) + 3*len(edges)
            want = all(d % 2 == 0 for d in lengths)
            if want:
                chosen = {v+1 for r in rings for v in r[::2]}
                word = host.lift(chosen)
                word.extend([0] * (3*len(edges)))
                assert old_loss(chain(host.clauses, pins), word) == 0
                full_words += 1
            with tempfile.NamedTemporaryFile(mode="w", suffix=".cnf") as stream:
                stream.write(f"p cnf {sites} {rows}\n")
                stream.writelines(f"{a} {b} {c} 0\n" for a, b, c in chain(host.clauses, pins))
                stream.flush()
                executable = shutil.which("z3")
                assert executable, "z3 required for the independent native decision"
                result = subprocess.run([executable, "-dimacs", stream.name], capture_output=True,
                                        check=True, text=True).stdout.splitlines()
            assert result[0] == ("s SATISFIABLE" if want else "s UNSATISFIABLE")
            physical_sat += want
            physical_unsat += not want
            if want:
                bits = bytearray(sites + 1)
                literal_count = 0
                for line in result[1:]:
                    if not line.startswith("v "):
                        continue
                    for value in map(int, line[2:].split()):
                        if value:
                            bits[abs(value)] = int(value > 0)
                            literal_count += 1
                assert literal_count == sites and old_loss(chain(host.clauses, pins), bits) == 0
                solver_rows += rows
            total += rows
        results.append((name, hist))
    assert results == [("K4", {(4,): 3}), ("K33", {(6,): 6}), ("prism", {(3, 3): 1, (6,): 3}),
                       ("Petersen", {(5, 5): 6})]
    return results, full_words, physical_sat, physical_unsat, total, solver_rows


if __name__ == "__main__":
    print("cubic inputs, legal factors, half-set tests, coloring pairs, YES/NO, mixed, fallback",
          cubic_controls(), flush=True)
    print("cycle profiles, named words, physical SAT/UNSAT, decision rows, model rows",
          native_controls())
