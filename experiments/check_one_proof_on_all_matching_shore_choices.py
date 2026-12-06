"""Audit physical clauses on several inputs under exactly one unaltered address program."""

from itertools import combinations, product

from check_literal_gate_extraction_on_the_numbered_half_clique_host import check_native_proof
from check_numbered_triangle_proofs_on_maximal_graphs import creates_triangle
from one_resolution_dag_for_matching_shore_clique_permissions import compile_shore_schema
from resolution_addresses_on_signed_half_clique_rows import replay, resolution_cubes
from triangle_refutations_on_joined_half_clique_permissions import joined_triangle_result
from width_three_consequences_of_numbered_clique_panels import NumberedCliqueInput, public_host


def unary_disagreements():
    """Evaluate all labeled tuples of up to four disagreement tests on three independent bits."""
    checks = 0
    for k in range(1, 4):
        size = 1 << k
        universe = (1 << size)-1
        tests = [0, universe]
        for i in range(k):
            table = sum(1 << x for x in range(size) if x >> i & 1)
            tests.extend((table, universe ^ table))
        for n in range(1, 5):
            for spec in product(tests, repeat=n):
                domains = []
                for j, table in enumerate(spec):
                    for i, other in enumerate(spec):
                        if i != j:
                            table &= universe ^ other
                    if table:
                        domains.append([x for x in range(size) if table >> x & 1])
                b = len(domains)
                for words in domains:
                    fixed = sum(all((x ^ words[0]) >> i & 1 == 0 for x in words) for i in range(k))
                    assert len(words) == 1 << (k-fixed)
                    assert fixed >= (b if b >= 3 else int(b == 2))
                checks += 1
    # Cubing the inductive bound avoids numerical logarithms. A branch into
    # b>=3 possible pivots costs at least b independent coordinates per child.
    best = {}
    for k in range(37):
        for c in range(13):
            choices = [1]
            if c:
                choices.append(best[k, c-1])
                if k:
                    choices.append(2*best[k-1, c-1])
                choices.extend(b*best[k-b, c-1] for b in range(3, k+1))
            best[k, c] = max(choices)
            assert best[k, c]**3 <= 1 << (k+2*c)
            assert best[k, c] == 1 << k if c >= k else best[k, c] < 1 << k
    return checks, len(best)


def accepted(graph, cube):
    return all(allowed & (1 << graph[j]) for j, allowed in cube.items())


def audit(n, pairs, choices):
    layout, schema, unknown = compile_shore_schema(n, pairs)
    host = public_host(n)
    k = layout.pairs*layout.sites
    assert k == len(unknown) == sum(ins[0] == "R" and ins[-1] == 0 for ins in schema.instructions)
    print("order, pairs, shore sites, inferred pivots, fixed gates, address lines",
          n, pairs, layout.sites, k, len(schema.definitions), len(schema.instructions), flush=True)
    totals = [0, 0]
    maximal = []
    first = len(host.fields)+1
    for mask in choices:
        graph = layout.graph(mask)
        printed = [*host.clauses, *host.printed_permissions(graph)]
        data = NumberedCliqueInput(printed)
        proof, failure = replay(schema, host, data.graph)
        assert failure is None
        stats = check_native_proof(data, proof, (len(proof.steps)-1,), schema.definitions,
                                   schema.truth, lambda x: x)
        assert stats[0] == len(schema.instructions)
        assert [abs(proof.steps[i].pivot) for i in unknown] == [
            first+3*(e if mask >> j & 1 else f) for j,(e,f,_) in enumerate(layout.incidences)]
        residual = n-layout.first
        edges = {(a-layout.first,b-layout.first) for (a,b), on in zip(layout.edges, graph)
                 if a >= layout.first and on}
        if all(creates_triangle(edge, edges, residual)
               for edge in combinations(range(residual), 2) if edge not in edges):
            maximal.append(mask)
        totals[0] += stats[0]
        totals[1] += stats[1]
        del proof, data, printed
    assert len(maximal) >= 2
    print("literal proof replays, maximal words among them, lines, original leaf occurrences",
          len(choices), maximal, *totals, flush=True)

    if n == 6:
        cubes = list(resolution_cubes(schema, host))
        assert len(cubes) == 1 << k
        # Enumerate the full physical two-edge slice, including both enabled or both denied.
        count = 0
        for pattern in product(range(4), repeat=k):
            graph = list(layout.fixed)
            for (e, f, _), state in zip(layout.incidences, pattern, strict=True):
                graph[e], graph[f] = state & 1, state >> 1
            hits = sum(accepted(graph, cube) for cube, _ in cubes)
            assert hits == int(all(state in (1, 2) for state in pattern))
            count += hits
        print("unrestricted incidence masks, valid masks, symbolic nonempty cells", 4**k, count, len(cubes))
        rotated_star = tuple(int(2 in edge) for edge in layout.edges)
        assert replay(schema, host, rotated_star)[0] is None
        raw = [*host.clauses, *host.printed_permissions(rotated_star)]
        kind, acquired = joined_triangle_result(raw)
        assert kind == "proof"
        assert check_native_proof(NumberedCliqueInput(raw), acquired.proof, (acquired.root,),
                                  acquired.definitions, acquired.truth, lambda x: x)[0] == len(acquired.proof.steps)
        print("permuted star, input-derived proof lines", len(acquired.proof.steps))

    # Give a true/false and an all-false alteration identical fixed parent addresses.
    graph = list(layout.graph(0))
    e, f, triple = layout.incidences[0]
    graph[e] = graph[f] = 0
    assert replay(schema, host, graph)[1] == unknown[0]
    graph[e] = graph[f] = 1
    assert replay(schema, host, graph)[1] == unknown[0]
    vertices = [*range(layout.first), *triple]
    lifted = host.lift({v+1 for v in vertices})
    lifted.extend(bytes(3*len(graph)))
    printed = [*host.clauses, *host.printed_permissions(graph)]
    assert all(any(bool(lifted[abs(x)]) == (x>0) for x in row) for row in printed)
    print("one-edge positive repair, complete native clauses", len(printed), flush=True)


if __name__ == "__main__":
    print("unary parent tuples, integer deletion bounds", *unary_disagreements(), flush=True)
    audit(6, 1, tuple(range(16)))
    even_rows = sum(bits << (3*j) for j, bits in enumerate((0, 3, 5, 6)))
    audit(14, 3, (even_rows, ((1 << 12)-1) ^ even_rows))
