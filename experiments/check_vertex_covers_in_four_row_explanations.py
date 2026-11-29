"""Realize ordinary graph vertex covers by reference-site pins in a signed four-row lift."""

from collections import Counter
from itertools import combinations, product
from random import Random

from affine_evidence_on_four_lift_explanations import ExplanationCharts
from matching_errors_in_four_lift_quartets import ReceivedFourLift


def graph_lift(n, edges, seed=0):
    """Print the named ternary clauses, the marked ports, and ordinary evidence."""
    received, rows, evidence, address, _ = graph_lift_layout(n, edges, seed)
    return received, rows, evidence, address


def graph_lift_layout(n, edges, seed=0, *, copies=1):
    """Also expose the unused spine pairs and allow distinct port copies of each edge."""
    if not isinstance(copies, int) or copies < 1:
        raise ValueError("expected a positive edge multiplicity")
    if not edges or any(not 0 <= i < j < n for i, j in edges) or len(set(edges)) != len(edges):
        raise ValueError("expected a nonempty simple graph with ordered ends")
    edges = tuple(edges) * copies
    modules = [[] for _ in range(n + 1)]
    for number, (i, j) in enumerate(edges):
        for module, shore in ((i, 0), (j, 1), (n, 2)):
            modules[module].append((number, shore))
    if any(not sites for sites in modules):
        raise ValueError("the graph has an isolated vertex")

    shores = []
    def site(shore):
        shores.append(shore)
        return len(shores) - 1

    groups = []
    ports = [[] for _ in edges]
    spines = []
    for module, sites in enumerate(modules):
        link_shore = 0 if module == n else 2
        before = site(link_shore)
        spines.append([before])
        for number, shore in sites:
            port, after = site(shore), site(link_shore)
            spines[-1].append(after)
            for neighbor in (before, after):
                slack = site(3 - link_shore - shore)
                groups.append((port, neighbor, slack))
            ports[number].append(port)
            before = after
    groups.extend(map(tuple, ports))
    assert all({shores[v] for v in g} == {0, 1, 2} for g in groups)
    base_pairs = [p for g in groups for p in combinations(sorted(g), 2)]
    assert len(base_pairs) == len(set(base_pairs))

    rng = Random(seed)
    names = list(range(1, 2 * len(shores) + 1))
    rng.shuffle(names)
    rows = []
    printed_positions = {}
    clean_count = 6 * len(edges)
    for number, group in enumerate(groups):
        for p, q in product(range(2), repeat=2):
            labels = p, q, p ^ q
            literals = [-names[2*f + t] for f, t in zip(group, labels)]
            if number >= clean_count and labels == (0, 0, 0):
                literals[0] *= -1
            rng.shuffle(literals)
            row = tuple(literals)
            rows.append(row)
            if number >= clean_count:
                printed_positions[row] = (number - clean_count, labels)
    rng.shuffle(rows)
    address = {i: printed_positions[r] for i, r in enumerate(rows) if r in printed_positions}
    evidence = [((names[2*f],), (), value) for group in ports
                for f, value in zip(group, (0, 0, 1))]
    received = ReceivedFourLift(rows)
    assert {frozenset(pair) for pair in received.fibers} == {
        frozenset(names[i:i+2]) for i in range(0, len(names), 2)}
    assert max(Counter(abs(v) for row in rows for v in row).values()) == 6
    assert received.size == 28 * len(edges)
    named_spines = [[(names[2*f], names[2*f+1]) for f in spine] for spine in spines]
    return received, rows, evidence, address, named_spines


def _cover_mask(edges, address, errors):
    observed = {}
    seen = set()
    for row in errors:
        k, (p, q, s) = address[row]
        assert k not in seen and s == p ^ q
        seen.add(k)
        # At the i, j, root ports, the address equals (w_j,w_i,w_i+w_j).
        for v, bit in zip(edges[k], (q, p)):
            assert observed.setdefault(v, bit) == bit
    assert len(seen) == len(edges)
    return sum(bit << v for v, bit in observed.items())


def _check_graph(n, edges, seed, totals):
    received, rows, evidence, address = graph_lift(n, edges, seed)
    covers = [m for m in range(1 << n)
              if all((m >> i | m >> j) & 1 for i, j in edges)]
    minimum = min(m.bit_count() for m in covers)
    for pinned in (False, True):
        charts = ExplanationCharts(received, evidence if pinned else ())
        expected = set(covers) if pinned else set(range(1 << n))
        multiplicity = 1 << ((3 if pinned else 5) * len(edges) + n + 2)
        assert charts.split_rank == minimum
        assert charts.list_count == len(expected)
        assert charts.raw_count == multiplicity * len(expected)
        rng = Random(1009 * seed + pinned)
        ranks = range(charts.raw_count) if n == 2 else {
            0, charts.raw_count-1, *(rng.randrange(charts.raw_count) for _ in range(6))}
        counts = Counter()
        for rank in ranks:
            word, errors = charts.word_at(rank)
            literal = tuple(i for i, row in enumerate(rows)
                            if sum(word[abs(v)] ^ (v < 0) for v in row) % 2 == 0)
            assert errors == literal
            if pinned:
                assert all(word[names[0]] == value for names, _, value in evidence)
            mask = _cover_mask(edges, address, errors)
            assert mask in expected
            counts[mask] += 1
        if n == 2:
            assert counts == Counter({m: multiplicity for m in expected})
        totals["literal_atoms"] += sum(counts.values())
        totals["raw_score_comparisons"] += 1
        totals["list_score_comparisons"] += 1
        totals["bank_comparisons"] += 1
    totals["graphs"] += 1
    totals["signed_rows"] += len(rows)


def run():
    totals = Counter()
    for n in (2, 3, 4):
        pairs = tuple(combinations(range(n), 2))
        for choice in range(1 << len(pairs)):
            edges = [e for j, e in enumerate(pairs) if choice & (1 << j)]
            if len({v for edge in edges for v in edge}) == n:
                _check_graph(n, edges, 1921 * n + choice, totals)
    for edges in ([(0, j) for j in range(1, 10)],
                  [(j, (j+1) % 9) if j < 8 else (0, 8) for j in range(9)]):
        _check_graph(1 + max(max(e) for e in edges), edges, 691209, totals)
    return totals


if __name__ == "__main__":
    for key, value in run().items():
        print(key, value)
