"""Count maximal completions, test physical sign localization, and replay the joined source."""

from itertools import combinations, product
from random import Random

from check_literal_gate_extraction_on_the_numbered_half_clique_host import check_native_proof
from coloring_certificates_on_numbered_half_clique_clauses import visible_plan
from triangle_refutations_on_joined_half_clique_permissions import joined_triangle_result
from width_three_consequences_of_numbered_clique_panels import NumberedCliqueInput, public_host


def matching_construction(r, patterns):
    s = len(patterns)
    edges = {(2*i, 2*i+1) for i in range(r)}
    edges.update((2*i+(word >> i & 1), 2*r+j) for i in range(r) for j, word in enumerate(patterns))
    return 2*r+s, edges


def creates_triangle(edge, edges, n):
    a, b = edge
    return any(tuple(sorted((a, v))) in edges and tuple(sorted((b, v))) in edges
               for v in range(n) if v != a and v != b)


def maximalize(edges, n):
    result = set(edges)
    for pair in combinations(range(n), 2):
        if pair not in result and not creates_triangle(pair, result, n):
            result.add(pair)
    assert all(not creates_triangle(e, result, n) if e in result else creates_triangle(e, result, n)
               for e in combinations(range(n), 2))
    return frozenset(result)


def audit_count():
    tested = 0
    for r, s in ((1, 4), (2, 3), (3, 3), (3, 4)):
        distinct = set()
        for patterns in product(range(1 << r), repeat=s):
            n, edges = matching_construction(r, patterns)
            result = maximalize(edges, n)
            assert result not in distinct
            distinct.add(result)
        assert len(distinct) == 2**(r*s)
        tested += len(distinct)
    return tested


def audit_signs():
    total = 0
    for n in (6, 8, 10):
        host = public_host(n)
        m = len(host.permissions)
        zero = tuple(host.printed_permissions([0]*m))
        sites = set()
        for j in range(m):
            bits = [int(i == j) for i in range(m)]
            diffs = [(i, a, b) for i, (a, b) in enumerate(zip(zero, host.printed_permissions(bits), strict=True))
                     if a != b]
            (address, first, second), = diffs
            assert address == 8*j+7
            v, = (abs(a) for a, b in zip(first, second, strict=True) if a != b)
            assert v == len(host.fields)+1+3*j and v not in sites
            sites.add(v)
        assert not any(abs(x) in sites for row in host.clauses for x in row)
        total += m
    # Removing the one-switch-per-variable premise: resolving two independently
    # signed units on the same name has the two-point XOR domain.
    assert {(a,b) for a,b in product((-1,1), repeat=2) if a == -b} == {(-1,1),(1,-1)}
    return total


def actual_join():
    v, source = matching_construction(3, (0, 3, 5, 6))
    assert maximalize(source, v) == source
    core = v-6
    n = v+core
    slots = tuple(combinations(range(n), 2))
    edges = {p for p in slots if p[0] < core}
    edges.update((a+core, b+core) for a, b in source)
    missing = sorted(set(slots)-edges)
    host = public_host(n)
    graph = [int(pair in edges) for pair in slots]
    assert not visible_plan(graph, n)
    printed = [*host.clauses, *host.printed_permissions(graph)]
    Random(4098).shuffle(printed)
    kind, certificate = joined_triangle_result(printed)
    assert kind == "proof" and len(certificate.plan) == v
    counts = check_native_proof(NumberedCliqueInput(printed), certificate.proof, (certificate.root,),
                                certificate.definitions, certificate.truth, lambda x: x)
    assert counts[0] == len(certificate.proof.steps)
    print("joined maximal graph: sites, native rows, conditional arms, proof lines, physical leaves",
          n, len(printed), v, counts[0], counts[1], flush=True)
    # Every addition creates a genuine clique. Materialize the full received positive
    # and its entire physical lift for a single representative addition.
    assert all(creates_triangle((a-core, b-core), source, v) for a, b in missing)
    graph[slots.index(missing[0])] = 1
    printed = [*host.clauses, *host.printed_permissions(graph)]
    kind, word = joined_triangle_result(printed)
    assert kind == "word"
    assert all(any(bool(word[abs(x)]) == (x>0) for x in row) for row in printed)
    print("single-edge repairs, actual clauses checked on one repair", len(missing), len(printed))


if __name__ == "__main__":
    print("different maximal completions, individual physical switches", audit_count(), audit_signs(), flush=True)
    actual_join()
