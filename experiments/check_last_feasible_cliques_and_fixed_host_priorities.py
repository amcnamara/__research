"""Graph games, weak saturation and exact priority levels on the original edge bits."""

from collections import Counter
from itertools import combinations
from math import comb

from fair_coin_circuits_for_named_matching_witnesses import compile_by_rank


def subsets_of_mask(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            break
        sub = (sub - 1) & mask


def single_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask -= bit


def requirements(n, k):
    edges = tuple(combinations(range(n), 2))
    words = [sum(1 << v for v in vertices) for vertices in combinations(range(n), k)]
    needs = [sum(1 << j for j, (u, v) in enumerate(edges)
                 if w >> u & 1 and w >> v & 1) for w in words]
    return edges, words, needs


def games(n, k):
    edges, words, needs = requirements(n, k)
    internal = [tuple(single_bits(mask)) for mask in needs]
    size = 1 << len(edges)
    least = bytearray(size)
    greatest = bytearray(size)
    priority = bytearray(size)
    output = bytearray(size)
    next_edge = bytearray(size)
    options = comparisons = 0
    for g in range(1, size):
        live = [j for j, need in enumerate(needs) if g & need == need]
        if not live:
            continue
        output[g] = words[live[0]]
        least[g] = 1 + min(max(least[g ^ bit] for bit in internal[i]) for i in live)
        greatest[g] = 1 + max(greatest[g ^ bit] for i in live for bit in internal[i])
        options += len(live)
        for bit in single_bits(g):
            h = g ^ bit
            continuation = priority[h] + (output[g] != output[h])
            if continuation > priority[g]:
                priority[g] = continuation
                next_edge[g] = bit.bit_length() - 1
            comparisons += 1
        assert least[g] <= priority[g] <= greatest[g]
    g = size - 1
    pairs = []
    while g and output[g]:
        j = next_edge[g]
        following = g ^ (1 << j)
        if output[g] != output[following]:
            chosen = output[g]
            if not output[following]:
                # Charge a pair at the last positive observation before touching its last witness.
                j = next(i for i, (a, b) in enumerate(edges) if chosen >> a & 1 and chosen >> b & 1)
            edge_word = sum(1 << v for v in edges[j])
            complement = ((1 << n) - 1) ^ chosen
            assert complement.bit_count() == n - k and not edge_word & complement
            assert all(old_edge & complement for old_edge, _ in pairs)
            pairs.append((edge_word, complement))
        g = following
    m = comb(n - k + 2, 2)
    assert least[-1] == greatest[-1] == priority[-1] == len(pairs) == m
    return size, options, comparisons, len(pairs)


def fixed_host():
    edges, words, needs = requirements(6, 3)
    host = 6011
    free = tuple(single_bits(host))
    cliques = [i for i, need in enumerate(needs) if need & host == need]
    central = words.index(7)
    assert len(free) == 10 and len(cliques) == 5 and central in cliques
    leaves = [j for j in cliques if j != central]
    assert all(sum(bool(needs[j] & e) for j in cliques) >= 2 for e in single_bits(needs[central]))
    for j in leaves:
        assert any(all(a == j or not needs[a] & e for a in cliques) for e in single_bits(needs[j]))

    # Delete 05. The remaining four triangle indicators are independently programmable.
    literal = {e: 1 << j for j, e in enumerate(edges)}
    switches = [literal[e] for e in ((0, 1), (0, 4), (1, 3), (3, 4))]
    available = host & ~literal[0, 5] & ~sum(switches)
    menus = set()
    for mask in range(16):
        g = available | sum(e for i, e in enumerate(switches) if mask >> i & 1)
        menus.add(tuple(w for w, s in zip(words, needs) if s & g == s))
    assert len(menus) == 16
    counts = []
    for order in ([central, *leaves], [*leaves, central]):
        answers = []
        levels = []
        for mask in range(1 << len(free)):
            g = sum(bit for j, bit in enumerate(free) if mask >> j & 1)
            answer = next((words[j] for j in order if needs[j] & g == needs[j]), 0)
            answers.append(answer)
            h = max((levels[mask ^ e] + (answers[mask ^ e] != answer)
                     for e in single_bits(mask)), default=0)
            levels.append(h)
        ranks = [max(0, h - 1) for h in levels]
        circuit, outs, num_ranks, _ = compile_by_rank(len(free), 6, ranks, answers)
        paid = sum(table == 1 and len(parents) == 1 for table, parents in circuit.gates)
        assert paid == (num_ranks - 1).bit_length()
        # Evaluate all 1,024 restricted inputs at the emitted positive and negative gates.
        keys = range(len(answers))
        values = [sum((1 << x) for x in keys if x >> j & 1) for j in range(len(free))]
        universe = (1 << len(answers)) - 1
        for table, parents in circuit.gates:
            if not parents:
                assert table in (0, 1)
                values.append(universe if table else 0)
            elif len(parents) == 1:
                assert table == 1
                values.append(universe ^ values[parents[0]])
            else:
                assert table in (8, 14) and len(parents) == 2
                a, b = (values[i] for i in parents)
                values.append(a & b if table == 8 else a | b)
        assert [sum((values[o] >> x & 1) << j for j, o in enumerate(outs))
                for x in keys] == answers
        counts.append((max(levels), paid))
    assert counts == [(4, 2), (5, 3)]

    # Independently try every possible starting set for triangle closure in H.
    distribution = Counter()
    for seed in subsets_of_mask(host):
        g = seed
        while True:
            extra = 0
            for j in cliques:
                missing = needs[j] & ~g
                if missing.bit_count() == 1:
                    extra |= missing
            if not extra:
                break
            g |= extra
        if g == host:
            distribution[seed.bit_count()] += 1
    assert min(distribution) == 5
    print("programmable menus, central-first and leaves-first levels/NOTs, minimum seeds",
          len(menus), counts, min(distribution), distribution[5])


def padded_hosts():
    edges, local_words, needs = requirements(6, 3)
    triangles = [w for w, s in zip(local_words, needs) if s & 6011 == s]
    cases = 0
    for blocks in range(1, 8):
        for adjustment in (0, 1):
            anchors = 6 * blocks - 6 + adjustment
            n = 6 * blocks + anchors
            k = (n + 1) // 2
            assert anchors + 3 == k
            all_anchors = (1 << anchors) - 1
            clique_words = [all_anchors | (w << (anchors + 6*b))
                            for b in range(blocks) for w in triangles]
            assert all(w.bit_count() == k for w in clique_words)
            assert len(set(clique_words)) == 5 * blocks
            if n <= 7:
                valid_edges = {(u, v) for u, v in combinations(range(n), 2) if u < anchors}
                valid_edges.update((anchors+u, anchors+v) for j, (u, v) in enumerate(edges)
                                   if 6011 >> j & 1)
                literal_words = [sum(1 << v for v in group) for group in combinations(range(n), k)
                                 if set(combinations(group, 2)) <= valid_edges]
                assert set(literal_words) == set(clique_words)
            if blocks & (blocks - 1) == 0:
                assert (5*blocks - 1).bit_length() == (4*blocks - 1).bit_length() + 1
            cases += 1
    print("both half-threshold parities, copy and anchor checks", cases)


if __name__ == "__main__":
    totals = Counter()
    for n in range(2, 7):
        for k in range(2, n + 1):
            count, options, comparisons, length = games(n, k)
            totals.update(hosts=count, reports=options, next_edges=comparisons, terminal_pairs=length)
            print("vertices, target, forced and attainable levels", n, k, length)
    print("all graph-game and priority tests", dict(totals))
    fixed_host()
    padded_hosts()
