"""Small nonabelian gauges certified by exhaustive colorings and terminal cuts."""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from random import Random


# Three freely permuted bit positions, fixing the fourth Walsh index bit.
# A distinct signed test value at each of the sixteen rows determines a projective action.
MARKER = tuple(29+3*i for i in range(16))
ORDERS = tuple((*order, 3) for order in permutations(range(3)))


def index_action(order):
    return tuple(1+sum(((x >> i) & 1) << j for j, i in enumerate(order)) for x in range(16))


def evaluate(action, vector):
    return tuple(vector[abs(i)-1] * (1 if i > 0 else -1) for i in action)


def canonical(values):
    return tuple(-x for x in values) if values[0] < 0 else tuple(values)


ACTIONS = tuple(map(index_action, ORDERS))
MARKED = tuple(evaluate(action, MARKER) for action in ACTIONS)
G = range(len(ACTIONS))
MUL = tuple(tuple(MARKED.index(evaluate(a, b)) for b in MARKED) for a in ACTIONS)
INV = tuple(next(y for y in G if MUL[x][y] == MUL[y][x] == 0) for x in G)
CYCLE = next(x for x in G if x != INV[x])
SWAP = next(x for x in G if MUL[CYCLE][x] != MUL[x][CYCLE])


def neighbors(n, edges):
    adj = [set() for _ in range(n)]
    for u, v, _ in edges:
        adj[u].add(v)
        adj[v].add(u)
    return tuple(tuple(sorted(row)) for row in adj)


def directed_score(edges, word):
    return sum(MUL[word[u]][a] != word[v] for u, v, a in edges)


def brute_prefixes(n, edges, root=0):
    """Minimum scores of every prefix among all words, removing global left multiplication."""
    best = list(range(len(edges)+1))
    words = 0
    for rest in product(G, repeat=n-1):
        word = (*rest[:root], 0, *rest[root:])
        score = 0
        for i, (u, v, a) in enumerate(edges, 1):
            score += MUL[word[u]][a] != word[v]
            best[i] = min(best[i], score)
        words += 1
    return tuple(best), words


def transported(edges, site_frames):
    return tuple((u, v, MUL[MUL[INV[site_frames[u]]][a]][site_frames[v]]) for u, v, a in edges)


def external_action(edges, frame_actions=ACTIONS):
    return tuple((u, v, 1, 2, frame_actions[a]) for u, v, a in edges)


def returned_score(received, gauge, wrong):
    """Recover discrepancies by applying the signed maps to tagged real coordinates."""
    observed = tuple((u, v) for u, v, _, _, a in received
                     if canonical(evaluate(gauge[u], evaluate(a, MARKER)))
                     != canonical(evaluate(gauge[v], MARKER)))
    assert len(observed) == len(wrong) and set(observed) == set(wrong)
    return len(observed)


def components(n, edges, removed):
    parts = [{v} for v in range(n)]
    for u, v in edges:
        if (u, v) not in removed:
            merged = parts[u] | parts[v]
            for w in merged:
                parts[w] = merged
    return set(map(frozenset, parts))


def isolation_checks():
    """Audit a terminal guess against independent enumeration on its flat complement."""
    n = 6
    flat = ((0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 5), (3, 4), (4, 5))
    defects = ((0, 1, CYCLE), (1, 2, SWAP))
    old = (CYCLE, SWAP, INV[CYCLE], 0, CYCLE, SWAP)
    reduced = tuple((u, v, 0) for u, v in flat) + defects
    native = transported(reduced, old)
    assert directed_score(native, old) == len(defects)
    guesses = completions = 0
    for d1, d2 in product(G, repeat=2):
        terminals = (0, d1, d2)
        colors = set(terminals)
        fcost = directed_score(defects, terminals)
        opt_out = len(flat)
        for tail in product(G, repeat=3):
            differences = terminals + tail
            outside = sum(differences[u] != differences[v] for u, v in flat)
            fitted = tuple(MUL[d][h] for d, h in zip(differences, old))
            assert directed_score(native, fitted) == fcost+outside
            opt_out = min(opt_out, outside)
            completions += 1
        cuts = []
        for color in sorted(colors):
            candidates = []
            for bits in range(1 << (n-3)):
                shore = {v for v, d in enumerate(terminals) if d == color}
                shore.update(i+3 for i in range(n-3) if bits >> i & 1)
                candidates.append({(u, v) for u, v in flat if (u in shore) != (v in shore)})
            cuts.append(min(candidates, key=len))
        assert sum(map(len, cuts)) <= 2*opt_out
        # Isolating every color except one suffices even if their chosen shores overlap.
        retained = sorted(cuts, key=len)[:-1]
        removed = set().union(*retained)
        labels = [0]*n
        for part in components(n, flat, removed):
            prescribed = {terminals[v] for v in part if v < 3}
            assert len(prescribed) <= 1
            for v in part:
                labels[v] = next(iter(prescribed), 0)
        assert tuple(labels[:3]) == terminals
        fitted = tuple(MUL[d][h] for d, h in zip(labels, old))
        assert directed_score(native, fitted) <= fcost+len(removed) <= fcost+2*opt_out
        guesses += 1
    return guesses, completions


def orientation_fixture():
    # A consistent square whose first edge has order three. Reversing that edge
    # while retaining its literal action changes the optimum.
    square = ((0, 1, 0), (2, 1, 0), (2, 3, 0), (0, 3, 0))
    return transported(square, (0, CYCLE, SWAP, 0))


def signed_frames():
    # Conjugate the coordinate permutations by a signed Walsh character.
    # This is a genuine signed change of frame on 16 twin pairs.
    char = tuple((i+1)*(-1 if i & 1 else 1) for i in range(16))
    frames = tuple(canonical(evaluate(char, evaluate(a, char))) for a in ACTIONS)
    assert any(any(i < 0 for i in f) for f in frames)
    return frames


def table_checks(tables, actions):
    assert len(tables.elements) == len(G)
    index = [tables.index[x] for x in actions]
    for a in G:
        assert tables.inverse[index[a]] == index[INV[a]]
        for b in G:
            assert tables.multiply[index[a]][index[b]] == index[MUL[a][b]]
    return len(G)**2


def prefix_checks(n, edges, tables, budgeted, public, connected_after, gap):
    opt, assignments = brute_prefixes(n, edges)
    index = [tables.index[x] for x in ACTIONS]
    budgets = refs = 0
    for end in range(len(edges)+1):
        prefix = edges[:end]
        coded = tuple((u, v, index[c]) for u, v, c in prefix)
        adj = neighbors(n, prefix)
        received = external_action(prefix)
        for j in range(min(3, opt[end]+1)+1):
            gauge = budgeted(n, coded, tables, j)
            if gauge is None:
                assert opt[end] > j
            else:
                actual = sum(tables.multiply[gauge[u]][a] != gauge[v] for u, v, a in coded)
                assert opt[end] <= actual <= 2*j
            assert j < opt[end] or gauge is not None
            budgets += 1
        gauge, wrong = public(adj, received)
        assert opt[end] <= returned_score(received, gauge, wrong) <= 2*opt[end]
        if end >= connected_after:
            # All fixtures begin with a spanning tree. An incomplete prefix may have
            # a smaller Laplacian gap than the complete fixture.
            safe_gap = gap if end == len(edges) else F(1, n*n)
            gauge, wrong = public(adj, received, gap=safe_gap)
            assert returned_score(received, gauge, wrong) == opt[end]
            refs += 1
    return budgets, refs, assignments


def conjugacy_checks(public):
    original = ((0, 2, 0), (2, 1, 0), (1, 3, 0), (0, 4, 0), (3, 0, CYCLE), (1, 4, SWAP))
    n = 5
    best, _ = brute_prefixes(n, original)
    # Left multiplying all vertex gauges permits any index to serve as root.
    for root in range(n):
        assert brute_prefixes(n, original, root)[0] == best
    variants = (original, transported(original, (CYCLE, SWAP, INV[CYCLE], 0, SWAP)))
    checked = 0
    for edges in variants:
        for reverse in (set(), {0, 2, 4}, set(range(len(edges)))):
            oriented = tuple((v, u, INV[a]) if i in reverse else (u, v, a)
                             for i, (u, v, a) in enumerate(edges))
            assert brute_prefixes(n, oriented)[0] == best
            for actions in (ACTIONS, signed_frames()):
                received = external_action(oriented, actions)
                gauge, wrong = public(neighbors(n, oriented), received, gap=F(2))
                assert returned_score(received, gauge, wrong) == best[-1]
                # Pull back per-vertex frame changes and an ambient signed conjugation.
                decoded = [actions.index(canonical(g)) for g in gauge]
                if edges != original:
                    decoded = [MUL[g][INV[h]] for g, h in zip(decoded, (CYCLE, SWAP, INV[CYCLE], 0, SWAP))]
                assert directed_score(original, decoded) == best[-1]
                checked += 1
    square = orientation_fixture()
    u, v, a = square[0]
    assert a != INV[a]
    for reversed_action, expected in ((INV[a], 0), (a, 1)):
        edges = ((v, u, reversed_action), *square[1:])
        assert brute_prefixes(4, edges)[0][-1] == expected
        received = external_action(edges)
        gauge, wrong = public(neighbors(4, edges), received, gap=F(2))
        assert returned_score(received, gauge, wrong) == expected
        checked += 1
    return checked


def bridge_constraints(labels):
    """K2,r with identity spanning tree, one fundamental constraint per extra leaf."""
    r = len(labels)
    assert labels[0] == 0
    tree = tuple((0, j+2, 0) for j in range(r)) + ((1, 2, 0),)
    return tree + tuple((1, j+2, c) for j, c in enumerate(labels) if j)


def compression_steps(tables, compress):
    """One newly disputed edge takes the previous fit from two misses to three at budget one."""
    tested = assignments = 0
    for labels, optimum, expected in (
        ((CYCLE, CYCLE, SWAP), 1, 2),
        ((CYCLE, SWAP, INV[CYCLE]), 2, 2),
        ((0, CYCLE, SWAP, INV[CYCLE]), 3, None),
    ):
        n = 2+len(labels)
        edges = tuple((1, i+2, 0) for i in range(len(labels)))
        edges += tuple((0, i+2, p) for i, p in enumerate(labels))
        old = (0,)*n
        assert directed_score(edges[:-1], old) == 2 and directed_score(edges, old) == 3
        best, count = brute_prefixes(n, edges)
        assert best[-1] == optimum
        coded = [(u, v, tables.index[ACTIONS[p]]) for u, v, p in edges]
        new = compress(n, coded, old, tables, 1)
        actual = None if new is None else sum(tables.multiply[new[u]][p] != new[v] for u,v,p in coded)
        assert actual == expected
        tested += 1
        assignments += count
    return tested, assignments


def suboptimal_fit(public):
    # Each second-shore site can satisfy both incident constraints iff the common
    # relative hub gauge agrees with its label. This also gives a separate oracle.
    rng = Random(525994)
    for labels in ((0, CYCLE, CYCLE, SWAP), (0, CYCLE, CYCLE, SWAP, SWAP),
                   (0, SWAP, SWAP, CYCLE), (0, CYCLE, CYCLE, CYCLE, SWAP)):
        edges = bridge_constraints(labels)
        n = 2+len(labels)
        best = len(labels)-max(Counter(labels).values())
        for attempt in range(12):
            if attempt:
                changed = list(transported(edges, tuple(rng.choice(G) for _ in range(n))))
                rng.shuffle(changed)
            else:
                changed = edges
            adj, received = neighbors(n, changed), external_action(changed)
            gauge, wrong = public(adj, received)
            got = returned_score(received, gauge, wrong)
            assert best <= got <= 2*best
            if got > best:
                opt, compared = brute_prefixes(n, changed)
                assert opt[-1] == best
                exact, wrong = public(adj, received, gap=F(2))
                assert returned_score(received, exact, wrong) == best
                return got, best, compared, attempt
    raise AssertionError("expected a strictly suboptimal compression fit")


if __name__ == "__main__":
    from sparse_nonabelian_walsh_gauges import compress, finite_group_tables, fit_group_gauge, fit_with_budget

    tests = 0
    for maps in (ACTIONS, signed_frames()):
        tests += table_checks(finite_group_tables((maps[CYCLE], maps[SWAP])), maps)
    tables = finite_group_tables((ACTIONS[CYCLE], ACTIONS[SWAP]))
    print("Independent multiplication checks:", tests)
    print("Terminal guesses, enumerated flat continuations:", *isolation_checks(), flush=True)
    print("Direct compression steps, exhaustive reference gauges:", *compression_steps(tables, compress))
    cases = [(4, orientation_fixture(), 3, F(2))]
    for c, b in ((CYCLE, SWAP), (CYCLE, INV[CYCLE]), (SWAP, SWAP)):
        cases.append((5, bridge_constraints((0, c, b)), 4, F(2)))
    totals = [prefix_checks(n, edges, tables, fit_with_budget, fit_group_gauge, tree, gap)
              for n, edges, tree, gap in cases]
    print("Budgeted prefixes, exact connected prefixes, independent root-fixed words:",
          *(sum(col) for col in zip(*totals)), flush=True)
    print("Changed-frame, root, orientation controls:", conjugacy_checks(fit_group_gauge), flush=True)
    print("Strict comparison (approximate, exact, exhaustive words, trial):",
          *suboptimal_fit(fit_group_gauge))
