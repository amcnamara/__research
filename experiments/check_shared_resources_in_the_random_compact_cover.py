"""Adaptive exposure, signed cover changes, and whole-word group concentration controls."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from random import Random

import networkx as nx

from check_uniform_component_transports import H0, PERMUTATION
from check_whole_component_pivot_laws import triangle_and_path
from spreading_whole_compact_components import WholeComponentCover, certified_layers


def encounter_count(scopes):
    return sum(map(len, scopes)) - len(set().union(*scopes))


def tree_transcript(layers, root, links, neighbors, reply):
    """Ask only fresh permutation entries. A rejected code stops at the repeated child."""
    selected = [root]
    forward, inverse = {}, {}
    seen_pivots = set()
    paid = forced = 0
    used = Counter()
    size = len(links) + 1

    def reveal(c, p, k, reverse):
        nonlocal paid, forced
        known = inverse if reverse else forward
        if (c, p, k) in known:
            return known[c, p, k]
        values = tuple(j for j in range(layers)
                       if (c, p, j) not in (forward if reverse else inverse))
        if not reverse:
            occupied = sum((p, j) in seen_pivots for j in values)
            assert used[c, p] <= size and occupied <= size
            if size < layers:
                assert occupied * (layers-size) <= len(values) * size
        answer = reply(c, p, k, reverse, values)
        assert answer in values
        i, j = (answer, k) if reverse else (k, answer)
        forward[c, p, i], inverse[c, p, j] = j, i
        used[c, p] += 1
        if reverse:
            assert (p, j) in seen_pivots
            forced += 1
        else:
            paid += (p, j) in seen_pivots
        seen_pivots.add((p, j))
        return answer

    for parent, p, c in links:
        old, layer = selected[parent]
        assert p in neighbors[old] and p in neighbors[c] and old != c
        j = reveal(old, p, layer, False)
        child = (c, reveal(c, p, j, True))
        if child in selected:
            return None
        selected.append(child)
    scopes = [{(p, reveal(c, p, i, False)) for p in neighbors[c]} for c, i in selected]
    assert forced == size-1 and paid+forced == encounter_count(scopes)
    assert len(forward) == sum(map(len, scopes))
    return paid, forced


class NeedReplies(Exception):
    def __init__(self, choices):
        self.choices = choices


def lazy_laws():
    tested = 0
    for layers, links in ((5, [(0, 0, 1)]), (7, [(0, 1, 1)]),
                          (4, [(0, 0, 1), (0, 1, 1)]),
                          (5, [(0, 0, 1), (1, 1, 0)])):
        neighbors = {0: (0, 1), 1: (0, 1)}
        totals = Counter()
        def visit(history, mass):
            nonlocal tested
            answers = iter(history)
            def next_reply(c, p, k, reverse, choices):
                ans = next(answers, None)
                if ans is None:
                    raise NeedReplies(choices)
                return ans
            try:
                out = tree_transcript(layers, (0, 0), links, neighbors, next_reply)
            except NeedReplies as request:
                for choice in request.choices:
                    visit(history+(choice,), mass / len(request.choices))
                return
            totals[out] += mass
            tested += 1
        visit((), Q(1))
        assert sum(totals.values()) == 1
        valid = sum(v for k, v in totals.items() if k is not None)
        size = 1 + len(links)
        mgf = sum(mass*2**out[0] for out, mass in totals.items() if out is not None)
        assert mgf <= (1+Q(size, layers-size))**(2*size)
        if size == 2:
            assert valid == 1 and totals[1, 1] == Q(1, layers)
        else:
            assert 0 < valid < 1
    # All labelled completions are equally likely. Compare a second, non-lazy enumeration.
    perms = tuple(permutations(range(3)))
    total = Counter()
    for four in product(perms, repeat=4):
        def literal(c, p, k, reverse, choices):
            perm = four[c*2+p]
            return perm.index(k) if reverse else perm[k]
        result = tree_transcript(3, (0, 0), [(0, 1, 1)], {0:(0, 1), 1:(0, 1)}, literal)
        total[result] += 1
    assert total == {(0, 1): 864, (1, 1): 432}
    return tested, sum(total.values())


def actual_lift():
    rng = Random(91443)
    model = triangle_and_path()
    cover = WholeComponentCover(model, 12, rng)
    core = [v for v in cover.graph if v[0] < 0 and cover.graph.degree(v) > 1]
    scopes = {v: set(cover.graph[v]) for v in core}
    overlaps = nx.Graph()
    overlaps.add_nodes_from(core)
    overlaps.add_edges_from((v, w) for v, w in combinations(core, 2) if scopes[v] & scopes[w])
    subsets = 0
    for size in range(1, 5):
        for group in combinations(core, size):
            j = encounter_count([scopes[v] for v in group])
            assert j == sum(encounter_count([scopes[v] for v in part])
                            for part in nx.connected_components(overlaps.subgraph(group)))
            subsets += 1
    charges = 0
    for _ in range(120):
        resources = [rng.sample(core, rng.randrange(1, 8)) for _ in range(12)]
        deleted = defaultdict(set)
        for resource in resources:
            reached = defaultdict(list)
            for v in resource:
                for p in scopes[v]:
                    reached[p].append(v)
            assert sum(len(v)-1 for v in reached.values()) == encounter_count([scopes[v] for v in resource])
            for p, v in reached.items():
                deleted[p].update(v[1:])
        for p in deleted:
            live = {v for v in core if p in scopes[v]} - deleted[p]
            assert all(len(live.intersection(source)) <= 1 for source in resources)
            charges += 1
    refs = [{(v, i): rng.randrange(2) for vs in model.sites.values() for v in vs for i in range(12)}
            for _ in range(48)]
    before = [cover.optimized_loss(raw) for raw in refs]
    switches, joins = cover.remove_squares(), cover.connect()
    assert nx.is_connected(cover.graph) and not list(cover.squares())
    rows = cover.print_rows()
    for raw, previous in zip(refs, before):
        word = {cover.lifted_name(v, i): b for (v, i), b in raw.items()}
        counts = defaultdict(lambda: [0, 0])
        for p, a, b in rows:
            counts[abs(p)][p < 0] += word[abs(a)] == (a < 0) and word[abs(b)] == (b < 0)
        after = sum(min(pair) for pair in counts.values())
        assert after == cover.optimized_loss(raw) and abs(after-previous) <= 2*(switches+joins)
    return subsets, charges, len(rows)*len(refs), switches, joins


def word_bounds():
    rng = Random(410961)
    scores = 0
    # Each pivot here retains one contact in this entire group. Its other bits are fixed.
    for members in (2, 3, 4):
        for _ in range(48):
            tables = []
            for j in range(members):
                field = [(rng.randrange(2), *rng.sample(range(3), 2), rng.randrange(4),
                          rng.randrange(6), rng.randrange(6)) for _ in range(9)]
                values = []
                for x in range(8):
                    score = 0
                    for neg, a, b, t, left, right in field:
                        active = (x >> a & 1) + 2*(x >> b & 1) == t
                        score += min(left + (not neg)*active, right + neg*active)
                    values.append(score)
                for x, a in product(range(8), range(3)):
                    degree = sum(a in row[1:3] for row in field)
                    assert abs(values[x]-values[x ^ (1 << a)]) <= degree
                    scores += 1
                tables.append(values)
            couplings = [rng.sample(range(8), 8) for _ in tables]
            couplings[0] = PERMUTATION
            # Integer Holder inequality for the exact exponential moment of the joint law.
            mgf = sum(2**sum(table[perm[x]] for table, perm in zip(tables, couplings))
                      for x in range(8))
            rhs = 1
            for table in tables:
                rhs *= sum(2**(members * y) for y in table)
            assert mgf**members <= rhs
    lists = 0
    for n in range(1, 13):
        for b in range(1, n+1):
            for _ in range(60):
                sizes = sorted((rng.randrange(1, 19) for i in range(n)), reverse=True)
                assert b*sum(sizes[::b]) <= b*sizes[0]+sum(sizes)
                lists += 1
    for b in range(1, 6):
        sizes = [3, 3, 2, 2, 1]
        witness = [rng.randrange(1 << d) for d in sizes]
        groups = [sizes[i:i+b] for i in range(0, len(sizes), b)]
        leaves = Counter()
        exact = 0
        for seeds in product(*(range(1 << max(group)) for group in groups)):
            word = [seed & ((1 << d)-1) for seed, group in zip(seeds, groups) for d in group]
            exact += [x ^ w for x, w in zip(word, witness)] == witness
            leaves.update((i, x) for i, x in enumerate(word))
        denominator = 1 << sum(map(max, groups))
        assert exact == 1
        assert all(leaves[i, x]*(1 << d) == denominator
                   for i, d in enumerate(sizes) for x in range(1 << d))
    return scores, lists


def numerical_scales():
    estimates = {}
    for power in (12, 16, 20, 24, 32, 64):
        s = 1 << power
        delta = (H0-Q(3, 32))/8
        d = 300 + power
        k = certified_layers(s, d, delta)
        t = 2*(s*k+2).bit_length()
        u = 120*d*Q(3*d*t, k)**2
        assert u < 1
        estimates[power] = s*k*u/(1-u)
    assert estimates[12] > 1 and estimates[16] < Q(1, 10)
    assert estimates[20] < Q(1, 1000)
    assert all(estimates[k] < Q(1, 10000) for k in (24, 32, 64))
    margin = H0 - Q(3, 32) - Q(20, 2**25) - Q(1, 16384)
    assert margin > Q(9, 100000)
    return margin


if __name__ == '__main__':
    print("lazy terminal histories, direct full covers", lazy_laws(), flush=True)
    print("native cover subsets, share checks, row scores, switches and joins", actual_lift(), flush=True)
    print("local word differences and common-seed size charges", word_bounds(), flush=True)
    print("surviving bulk margin", float(numerical_scales()), flush=True)
