"""Independent audit of signed physical leaves and one-edge repairs on the two public shores."""

from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, permutations, product
from random import Random
from struct import Struct

from check_matching_duality_on_two_cliques_and_isolates import dual_of, restricted_program
from coloring_certificates_on_numbered_half_clique_clauses import (
    numbered_coloring_refutation, numbered_two_clique_word,
)
from width_three_consequences_of_numbered_clique_panels import public_host


PAIR = tuple(combinations(range(8), 2))
CROSS = tuple(product(range(3), range(3, 6)))
PATH = ((0, 3), (1, 3), (1, 4), (2, 4), (2, 5))
PRIVATE = tuple(product(range(2), repeat=3))
ROW_BYTES = Struct("<iii")


def graph_edges(missing):
    return set(combinations(range(6), 2)) - set(missing)


def native_stream(host, missing, proof_order=False):
    allowed = graph_edges(missing)
    permissions = tuple(int(e in allowed) for e in PAIR)
    rows = [*host.clauses, *host.printed_permissions(permissions)]
    if proof_order:
        Random(8808 + len(allowed)).shuffle(rows)
        for i in range(0, len(rows), 1291):
            rows[i] = tuple(reversed(rows[i]))
    else:
        Random(90123).shuffle(rows)
    return rows


def digest(rows):
    h = sha256()
    for row in rows:
        h.update(ROW_BYTES.pack(*row))
    return h.hexdigest()


def read_packets(rows, host):
    """Locate packets by private indices and recover the edge signs from their actual triples."""
    body = len(host.fields)
    packets = defaultdict(list)
    for row in rows:
        top = max(map(abs, row))
        if top > body:
            packets[(top-body-1)//3].append(frozenset(row))
    assert len(packets) == len(PAIR)
    graph = set()
    required = {}
    for j, edge in enumerate(PAIR):
        a = body + 3*j + 1
        z = host.permissions[j]
        block = set(packets[j])
        assert len(block) == len(packets[j]) == 8
        signs = [line for line in block if -z in line]
        assert len(signs) == 1
        sign = signs[0]
        if -a in sign:
            assert sign == {-z, -a, a+1}
            graph.add(edge)
        else:
            assert sign == {-z, a, a+1}
        # Determine from the actual signs which rows can be uniquely false when z=1.
        singles = set()
        failure_sets = []
        extensions = 0
        for triple in PRIVATE:
            bits = {z: 1, **dict(zip(range(a, a+3), triple))}
            failed = [line for line in block if all(bits[abs(lit)] != (lit > 0) for lit in line)]
            failure_sets.append(set(failed))
            extensions += not failed
            if len(failed) == 1:
                singles.add(failed[0])
        assert bool(extensions) == (edge in graph)
        if edge not in graph:
            assert len(singles) == 7
            required[edge] = singles
            for size in range(9):
                for subset in combinations(block, size):
                    retained = set(subset)
                    assert all(retained & failed for failed in failure_sets) == (singles <= retained)
    return graph, required


def proof_leaves(certificate, rows):
    """Verify the reachable DAG directly, then look up its physical leaves in this stream."""
    steps = certificate.proof.steps
    assert not steps[certificate.root].clause
    fresh = certificate.truth
    assert fresh == certificate.variables+1
    definitions = {frozenset((fresh,))}
    for g, op, a, b in certificate.definitions:
        assert g == fresh+1 and 0 < abs(a) < g and 0 < abs(b) < g
        fresh = g
        if op == "and":
            lines = ((-g, a), (-g, b), (g, -a, -b))
        else:
            assert op == "or"
            lines = ((g, -a), (g, -b), (-g, a, b))
        definitions.update(map(frozenset, lines))
    used = {certificate.root}
    physical = set()
    for i in range(certificate.root, -1, -1):
        if i not in used:
            continue
        step = steps[i]
        clause = step.clause
        assert len(clause) <= 3 and all(x and -x not in clause for x in clause)
        if step.rule == "A":
            assert not step.parents
            if clause not in definitions:
                assert len(clause) == 3 and all(abs(x) < certificate.truth for x in clause)
                physical.add(clause)
        else:
            assert step.rule == "resolution" and len(step.parents) == 2
            assert all(0 <= j < i for j in step.parents)
            left, right = (steps[j].clause for j in step.parents)
            pivot = step.pivot
            assert pivot in left and -pivot in right
            assert clause == (left - {pivot}) | (right - {-pivot})
            used.update(step.parents)
    assert len(used) == len(steps)
    wanted = set(physical)
    for row in rows:
        wanted.discard(frozenset(row))
    assert not wanted
    return physical, len(used)


def matchings(edges):
    return [tuple(zip(range(3), cols)) for cols in permutations(range(3, 6))
            if all((a, b) in edges for a, b in enumerate(cols))]


def four_cliques(edges):
    return [q for q in combinations(range(8), 4) if set(combinations(q, 2)) <= edges]


def literal_failures(rows, word):
    return [frozenset((a, b, c)) for a, b, c in rows
            if word[abs(a)] != (a > 0) and word[abs(b)] != (b > 0) and word[abs(c)] != (c > 0)]


def check_cut_sets_and_dual():
    """Vary the actual denied edges, their certified subset, and the padding parity."""
    perms = tuple(sum(1 << CROSS.index(e) for e in matching) for matching in matchings(set(CROSS)))
    is_perfect = [any(mask & p == p for p in perms) for mask in range(512)]
    counts = Counter()
    all_patterns = [(1 << 512)-1] + [sum(1 << m for m in range(512) if m >> j & 1) for j in range(9)]
    for n in (7, 8):
        circuit, out = restricted_program(n, 4)
        dual, dout = dual_of((circuit, out))
        assert len(circuit.gates) == len(dual.gates)
        assert sum(g == 1 and len(parents) == 1 for g, parents in circuit.gates) == sum(
            g == 1 and len(parents) == 1 for g, parents in dual.gates)
        f = circuit.evaluate(all_patterns[1:], all_patterns[0])[out]
        g = dual.evaluate(all_patterns[1:], all_patterns[0])[dout]
        for m in range(512):
            allowed = graph_edges({e for j, e in enumerate(CROSS) if m >> j & 1})
            witnesses = [q for q in combinations(range(n), 4) if set(combinations(q, 2)) <= allowed]
            assert bool(f >> (511 ^ m) & 1) == bool(witnesses) != is_perfect[m]
            assert bool(g >> m & 1) == is_perfect[m]
            counts["padded matrices"] += 1
    for original in range(512):
        retained = original
        while True:
            enabled = graph_edges({e for j, e in enumerate(CROSS) if retained >> j & 1})
            assert bool(four_cliques(enabled)) != is_perfect[retained]
            counts["pairs of denied and fully certified sets"] += 1
            if not retained:
                break
            retained = (retained-1) & original
    return dict(counts)


def check_case(missing, edits):
    host = public_host(8)
    base = native_stream(host, missing, proof_order=True)
    received, required = read_packets(base, host)
    assert received == graph_edges(missing) and len(base) == 728336
    certificate = numbered_coloring_refutation(base)
    assert certificate is not None and len(certificate.plan) == 1
    leaves, lines = proof_leaves(certificate, base)
    certified = {e for e in missing if required[e] <= leaves}
    found = matchings(certified)
    assert found
    colors = certificate.plan[0].colors
    assert certificate.plan[0].guard == 0 and len(set(colors)) == 3
    assert all(colors[a] != colors[b] for a, b in received)
    same_color = {e for e in CROSS if colors[e[0]] == colors[e[1]]}
    assert tuple(sorted(same_color)) in found
    needed = {line for e in same_color for line in required[e]}
    assert len(needed) == 21
    print("Numbered negative", digest(base), "proof lines", lines, "physical leaves", len(leaves),
          "matching", sorted(same_color), "fully cited cross denials", sorted(certified), flush=True)
    assert not four_cliques(received)
    if not edits:
        assert len(matchings(set(missing))) == 2
        assert all(matchings(set(missing)-{e}) for e in missing)
        alternative = set(missing)-same_color
        other = numbered_coloring_refutation(native_stream(host, alternative))
        other_leaves, other_lines = proof_leaves(other, base)
        assert {e for e in missing if other_leaves & required[e]} == alternative
        assert {e for e in missing if required[e] <= other_leaves} == alternative
        assert all(not (leaves & required[e]) for e in alternative)
        blockers = [pair for pair in combinations(missing, 2) if not matchings(set(missing)-set(pair))]
        assert len(blockers) == 9
        removed = set(blockers[0])
        repaired = native_stream(host, set(missing)-removed)
        clique, word = numbered_two_clique_word(repaired)
        assert clique in four_cliques(received | removed) and not literal_failures(repaired, word)
        failed = literal_failures(base, word)
        assert len(failed) == 2 and all(len(set(failed) & required[e]) == 1 for e in removed)
        print("Same cycle, disjoint second proof", other_lines, "matching", sorted(alternative),
              "minimum physical row-deletion pairs", len(blockers)*7**2, "two-edge repair", clique,
              "complete-word clause evaluations", 2*len(base), flush=True)
        return
    assert same_color == set(PATH[::2]) and len(matchings(set(missing))) == 1
    checks = Counter()
    for edge in (None, *edits):
        holes = set(missing) if edge is None else set(missing)-{edge}
        rows = native_stream(host, holes)
        actual, _ = read_packets(rows, host)
        assert actual == (received if edge is None else received | {edge})
        qs = four_cliques(actual)
        out = numbered_two_clique_word(rows)
        assert bool(qs) == bool(out) and bool(qs) != bool(matchings(holes))
        if not qs:
            # The same negative trace also checks on both noncritical single-edge changes.
            absent = set(leaves)
            for row in rows:
                absent.discard(frozenset(row))
            assert not absent
            checks["same refutation on witness-ordered streams"] += 1
        else:
            clique, word = out
            assert qs == [clique] and len(word) == certificate.variables + 1
            assert set(word) <= {0, 1} and not literal_failures(rows, word)
            checks["repaired complete words"] += 1
            j = PAIR.index(edge)
            a = len(host.fields) + 1 + 3*j
            assert word[host.permissions[j]] and not any(word[a:a+3])
            observed = set()
            for triple in PRIVATE:
                if triple == (0, 0, 1):
                    continue
                word[a:a+3] = bytes(triple)
                losses = literal_failures(base, word)
                assert len(losses) == 1
                observed.update(losses)
                checks["single-failure complete words on the negative"] += 1
            assert observed == required[edge] <= leaves
            print("Single-edge repair", edge, "clique", clique, "SHA256", digest(rows), flush=True)
    assert checks["repaired complete words"] == 3 and checks["single-failure complete words on the negative"] == 21
    print("Path controls", dict(checks), "complete-word clause evaluations", 24*len(base), flush=True)


if __name__ == "__main__":
    print("Projection and leaf-set controls", check_cut_sets_and_dual(), flush=True)
    check_case(PATH, PATH)
    check_case((*PATH, (0, 5)), ())
