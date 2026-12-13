"""Blind projection and literal score of the paired public constructor.

No source decomposition is passed to the constructor. The scorer can undo the
permutation, evaluate every original row and count possible sites independently.
"""
from itertools import product
from math import comb, prod
from random import Random

from a_first_public_pair_by_completing_an_unmarked_demand_sum import public as old
from check_complete_ranked_public_words_from_shuffled_demand_clauses import lead
from check_the_conflicts_of_paired_demand_rows import Paired
from compressed_public_address_on_a_verified_sat_assignment import Selector
from public_addresses_from_disconnected_demands_with_paired_exclusions import (
    PairedPublic, addresses, insert, public,
)


def source(sign=0, m=3, reverse=2, seed=92783, pin=None):
    p = Paired(sign, m, reverse=reverse)
    rng = Random(seed)
    names = list(range(1, p.n+1))
    rng.shuffle(names)
    names = [0]+[u if rng.randrange(2) else -u for u in names]

    def row(c):
        words = [names[i] if i > 0 else -names[-i] for i in c]
        rng.shuffle(words)
        return tuple(words)

    rows = [row(r) for r in p.rows]
    if pin is not None:
        rows.append(row((2 if pin else -2, 3, 4)))
    rng.shuffle(rows)
    return tuple(rows), names, p


def reference(p, b):
    counts = []
    for j, g in enumerate(p.sites):
        delta = (b+p.k)*(j == 0)
        counts.append([t for t in range(len(g)+1) if (t+delta) % 15 == 0])
    # Small controls only. The public producer never enumerates this product.
    return sum(prod(comb(len(g), t) for g, t in zip(p.sites, w, strict=True))
               for w in product(*counts) if p.size <= sum(w) <= p.size+13)


def faults(rows, word):
    return [j for j, r in enumerate(rows, 1)
            if not any(word[abs(x)] == int(x > 0) for x in r)]


def score(word, rows, names, p):
    assert set(word) == set(map(abs, names[1:])) and not faults(rows, word)
    orig = {i: word[abs(x)] ^ int(x < 0) for i, x in enumerate(names) if i}
    assert not faults(p.rows, orig)
    x = [orig[i] ^ int(i in p.reversed_sites) for i in range(6, p.last)]
    assert orig[1] == orig[2] == orig[p.last] == p.k
    assert sum(x) == p.size+13*p.k
    assert all((sum(orig[i+6] for i in g)+2*p.k*(j == 0)) % 15 == 0
               for j, g in enumerate(p.sites))
    pos = {}
    for t, leaf in p.leaves.items():
        i, = [i for i, h in leaf.items() if orig[h]]
        pos[t] = i
    assert len(set(pos.values())) == len(pos)
    assert all(p.shift[i] != pos[a, 0, j] for (a, s, j), i in pos.items() if s)
    assert all(orig[v] == b for v, b in p.decorate(p.k, x, pos).items())
    return tuple(x)


def independent_control(u, p, names, rows, word):
    """Keep the chosen demands and all the fields. Match both sides separately."""
    dest = u.place(u.projection(0), ignore_pairs=True)
    pos = {}
    for t, leaf in p.leaves.items():
        i, = [i for i, h in leaf.items()
              for token, site, _ in [u.leaf[abs(names[h])]] if dest[token] == site]
        pos[t] = i
    x = score(word, rows, names, p)
    original = {i: word[abs(v)] ^ int(v < 0) for i, v in enumerate(names) if i}
    original.update(p.decorate(p.k, x, pos))
    failed = faults(p.rows, original)
    j, = failed
    assert j-1 in p.remote.values()
    bad = {abs(v): original[i] ^ int(v < 0) for i, v in enumerate(names) if i}
    f, = faults(rows, bad)
    assert set(rows[f-1]) == {names[v] if v > 0 else -names[-v] for v in p.rows[j-1]}
    print('Separate matches fail only', f, rows[f-1], 'original row', j, flush=True)


def verify(sign, m, reverse, pin=None, seed=92783, lines=False):
    rows, names, p = source(sign, m, reverse, seed, pin)
    u = PairedPublic(rows)
    assert u.marker == abs(names[1]) and u.offset == abs(names[p.last])
    assert set(u.sites) == set(map(abs, names[6:p.last]))
    assert len(u.ban) == 2*len(p.remote)
    for (a, sign_, j), leaf in p.leaves.items():
        if sign_ == 0:
            continue
        for i, h in leaf.items():
            x, y = u.leaf[abs(names[h])], u.leaf[abs(names[p.leaves[a, 0, j][p.shift[i]]])]
            assert u.ban[x[:2]] == y[:2]
    expected = {b ^ int(names[1] < 0): reference(p, b)
                for b in (0, 1) if pin is None or pin == b}
    assert {b: t[0][0] for b, (_, t) in u.tails.items()} == expected
    assert u.count == sum(expected.values()) and bool(u.count) == (pin in (None, sign))
    assert u.unrank(-1) is None and u.unrank(u.count) is None
    print('Projection', sign, m, reverse, pin, 'names, clauses, exclusions, marker, counts',
          p.n, len(rows), len(p.remote), names[1], expected, flush=True)
    if not u.count:
        assert addresses(rows) is None
        return
    ranks = [0, 1, u.count//2, u.count-1] if m == 3 else [0, u.count-1]
    seen = set()
    for i in ranks:
        word = u.unrank(i)
        seen.add(score(word, rows, names, p))
        if i == 0 and m == 3 and sign == 0 and pin is None:
            assert old(rows) is None
            independent_control(u, p, names, rows, word)
        if lines and i in (0, u.count-1):
            models = addresses(rows, i) if i == 0 else tuple(Selector(word, rows, s) for s in (0, 1))
            for s, model in enumerate(models):
                assert all(model.variables[2*(x-1)+b] for x, b in word.items())
                assert model.variables[2*p.n+s] == 1
                print('Lead', sign, i, s, model.labels, lead(model), flush=True)
            Selector.evaluate.cache_clear()
    assert len(seen) == len(ranks)


if __name__ == '__main__':
    # Insertion must move one earlier token to the last unused site.
    assert insert([0, 1, 2, 3], {0: {0}, 1: {1}, 2: {2, 3}, 3: {0, 1, 2}},
                  [0, 1, 2, 3]) == {0: 0, 1: 1, 2: 3, 3: 2}
    assert public(()) is None
    verify(0, 3, 2, lines=True)
    verify(1, 3, 1, seed=5976, lines=True)
    verify(0, 3, 3, pin=1)
    verify(1, 3, 3, pin=0)
    verify(1, 4, 5, pin=1)
    verify(0, 5, 10)
