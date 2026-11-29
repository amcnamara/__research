"""Literal folded prefix constraints and consistency controls on a connected five-occurrence source."""

from collections import Counter, defaultdict
from itertools import product
from random import Random

from identifying_left_queries_from_opposite_folded_banks import selector_relations
from witness_consistency_on_repeated_folded_scopes import ProjectionGame


def guarded_cycle():
    rules = []
    for e, odd in enumerate((0, 0, 1)):
        pair = (e, 3+e, 3+(e+1) % 3)
        rules.append((pair, {1+2*x+4*y for x, y in product((0, 1), repeat=2) if x ^ y != odd}))
    rules.append(((0, 1, 2), {3, 5, 6}))
    for i in range(3):
        rules.append(((3+i, 6+2*i, 7+2*i), {6}))
    for i in (6, 9):
        rules.append(((i, i+1, i+2), {3, 5, 6, 7}))
    return rules


def restriction(word, ids):
    return sum((word >> v & 1) << k for k, v in enumerate(ids))


def guarded_test():
    rules = guarded_cycle()
    counts = Counter(v for scope, holes in rules for _ in holes for v in scope)
    assert set(counts.values()) == {5} and len(counts) == 12
    passing = [w for w in range(1 << 12) if all(restriction(w, s) not in z for s, z in rules)]
    assert len(passing) == 310 and all(w & 7 != 7 for w in passing)
    # No assignment of the three quadratic gauge bits makes every guarded pair Horn.
    assert not any(all((g >> e ^ g >> ((e+1) % 3)) & 1 == v for e, v in enumerate((0, 0, 1)))
                   for g in range(8))
    rng = Random(702312)
    dead = pins = 0
    for _ in range(24):
        gauge = [rng.randrange(2) for _ in counts]
        order = list(range(len(rules)))
        rng.shuffle(order)
        rows = []
        for i in order:
            ids, holes = rules[i]
            rows.append((ids, {tuple(gauge[v] ^ (y >> k & 1) for k, v in enumerate(ids)): y
                               for y in range(8) if y not in holes}))
        game = ProjectionGame(rows)
        core = order.index(3)
        all_guards = tuple(1 ^ gauge[v] for v in rows[core][0])
        domains = game.full.copy()
        domains[core] = 1 << game.labels[core].index(all_guards)
        assert game.arc(domains, range(len(rules))) is not None
        p = game.path(domains)
        assert all(not any(p[i, i]) for i in range(len(rules)))
        dead += game.arc_word() is None
        choice = game.path_word()
        returned = game.labels_for(choice)
        assert any(all(restriction(w, ids) == vals[label] for (ids, vals), label in zip(rows, returned))
                   for w in passing)
        pins += 1
    assert dead > 0
    return len(rules), sum(map(len, (holes for _, holes in rules))), len(passing), pins, dead


def overlap_test():
    rng = Random(164231)
    tested = joined = 0
    for k, ell in product(range(4), repeat=2):
        a = (tuple(range(3)), tuple(range(10, 13)))
        b = (tuple(range(k))+tuple(range(3, 6-k)), tuple(range(10, 10+ell))+tuple(range(13, 16-ell)))
        shared = list(product(*(set(x) & set(y) for x, y in zip(a, b))))
        common = {v for q in shared for v in q}
        tests = [(q, f, rng.randrange(2)) for q in shared for f in range(2, 16, 2)]
        def tables(scopes):
            for values in product(range(1, 8), repeat=2):
                w = {x: s >> j & 1 for scope, s in zip(scopes, values) for j, x in enumerate(scope)}
                yield w, tuple(h ^ (f >> (w[q[0]]+2*w[q[1]]) & 1) for q, f, h in tests)
        for x, v in tables(a):
            for y, t in tables(b):
                assert (v == t) == all(x[z] == y[z] for z in common)
                tested += 1
                joined += v == t
    return tested, joined


def literal_prefixes():
    # Follow the 49 successive mask toggles in each of two actual two-round domains.
    # Each marked edge has unfolded signed difference D minus that one optional entry.
    scopes = (tuple(range(3)), tuple(range(3, 6)))
    domains = [[w for w in range(64) if w & 7 != h and w >> 3 != 6] for h in (0, 5)]
    queries = [(q, f) for q in product(*scopes) for f in range(2, 16, 2)]
    gauges = [Random(k+3217).randrange(2) for k in range(len(queries))]
    names = {}
    arms = [[set(), set()] for _ in queries]
    def value(i, w):
        q, f = queries[i]
        return gauges[i] ^ (f >> restriction(w, q) & 1)
    for labels in domains:
        domain = sum(1 << w for w in labels)
        before = 0
        for z in labels:
            after = before ^ (1 << z)
            pair = []
            h = 1
            for g in (before, after):
                canonical = min(g, g ^ domain)
                h ^= g != canonical
                pair.append(names.setdefault(canonical, len(names)+1))
            edge = (*sorted(pair), h)
            for i in range(len(queries)):
                arms[i][1 ^ value(i, z)].add(edge)
            before = after
    supplied = [tuple(frozenset(bank) for bank in x) for x in arms]
    banks, relations = selector_relations(supplied, len(queries))
    # On this single right scope the nine tuples share their six local dictator cuts.
    assert len(relations) == 1 and len(banks) == 6+9*5
    reverse = {tuple(sorted(arm)): (i, bit) for i, pair in enumerate(supplied) for bit, arm in enumerate(pair)}
    ordered = [reverse[bank[0]] for bank in banks]
    actual = {tuple(value(i, w) ^ s for i, s in ordered) for w in set.intersection(*map(set, domains))}
    assert set(relations[0][1]) == actual
    return len(queries), len(names), sum(sum(map(len, pair)) for pair in supplied), len(actual)


if __name__ == "__main__":
    print("All two-round signed overlap tests and compatible pairs", overlap_test())
    print("Genuine unit-toggle prefix banks, named masks, records and evaluations", literal_prefixes())
    print("Mixed guarded cycle, old rows, passing words, rejected arc pins and greedy dead ends", guarded_test())
