"""Run both readers on the indicated tuple and check the interval obstruction."""
from itertools import product

from cluster_counts_before_a_common_signed_row import blocks, combine
from one_weighted_integer_on_numbered_demand_clusters import acquire
from shared_integer_from_numbered_cubic_tables import Space
from split_order_five_clusters_for_one_weighted_count import Split, Layout, complete_graph


def rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


def square(p):
    return sum(1 << (2*i) for i in range(p.bit_length()) if p >> i & 1)


def irreducible(d):
    for g in range((1 << d)+1, 1 << (d+1), 2):
        u = 2
        for _ in range(d//2):
            u = rem(square(u), g)
            a, b = g, u ^ 2
            while b:
                a, b = b, rem(a, b)
            if a != 1:
                break
        else:
            return g
    raise AssertionError('irreducible')


def span(layout):
    d = layout.degree
    g = irreducible(d)
    pivots = {}
    for i in range(d):
        p = layout.start(i)
        assert p == 2+8*i
        word = rem(255 << p, g)
        while word and word.bit_length() in pivots:
            word ^= pivots[word.bit_length()]
        assert word
        pivots[word.bit_length()] = word
    return d, g, len(pivots)


def strides():
    tests = 0
    for size in (2, 4, 8, 14):
        layout = Layout(size)
        u = list(layout.sequence())
        assert [layout.place(i*2)//2 for i in range(size//2)] == [
            j for j, (key, _) in enumerate(u) if key == 'old']
        assert [layout.start(i)//2 for i in range(layout.new)] == [
            j for j, (key, a) in enumerate(u) if key == 'quartet' and u[j-1] != (key, a)]
        for i in range(len(u)):
            mains = quartets = 0
            for j in range(i, len(u)):
                mains += u[j][0] == 'old'
                quartets += j >= i+3 and u[j][0] == 'quartet' and u[j] == u[j-3]
                if mains >= 2:
                    assert quartets >= 6*(mains-1)
                    assert j-i+2 < 2**quartets
                    tests += 1
                    if j+1 == len(u):
                        assert layout.q//64+1 < 2**quartets
    # All copies on a stride have one polarity. A pair alone would
    # have opposite columns and constant signed total one.
    for count in (2, 3, 4):
        ids = tuple(range(count))
        eq = {q: [{(0,): 1, (i,): -1} for i in ids[1:]] for q in (3, 5)}
        groups = blocks(eq, ids)
        assert len(groups) == (1 if count == 2 else count)
        if count == 2:
            assert all(sum(v == b for _, b in groups[0]) == 1 for v in (0, 1))
    calls = 0
    for count, tail in product(range(6, 20), range(7)):
        active = 4*count
        ids = tuple(range(active+tail+2))
        eq = {q: [{(4*i,): 1, (4*i+j,): -1}
                  for i in range(count) for j in range(1, 4)] for q in (3, 5)}
        log = {}
        assert combine(eq, ids, lambda g: (0, 1) if g[0][0] < active else (0,), log)
        assert log['over cap'] and log['cost'] == 2**active
        calls += 1
    print('intervals and actual product cutoffs', tests, calls)


def replay(size, sign):
    p = Split(complete_graph(size), sign, 752+sign)
    physical = p.score(sign, p.honest())
    layout = Layout(physical[-1])
    print('base word, padded counts, degree, modulus, span', physical,
          layout.total_cost(*physical), span(layout), flush=True)
    # Select the lower numbered, negative literal from every real pair.
    ids = tuple(layout.place(i-1) for i in p.ids)
    for trial in (sign, 1-sign):
        for q in (3, 5):
            x = p.common(q, trial)
            assert all(60 <= sum(x[i] for i in pool) <= len(pool)-60 for pool in p.pools)
        systems = {}
        for q, rows in p.numbered(trial, {}).items():
            s = Space(q)
            for row in rows:
                moved = {(): sum(row.values())}
                for i in p.ids:
                    if (i,) in row:
                        moved[layout.place(i-1),] = -row[i,]
                s.add(moved)
            systems[q] = s.on(ids)
        # Actual list product. A count of each half is individually
        # possible in the real test, demonstrated by its two placement sizes.
        groups = blocks(systems, ids)
        expected = {frozenset(ids[j] for j in half) for half in p.halves}
        assert {frozenset(i for i, b in group) for group in groups} == expected
        by = {i: int(old < 0) for i, old in zip(ids, p.mask, strict=True)}
        for group in groups:
            assert len({by[i] ^ b for i, b in group}) == 1
            other = 60  # A lower bound for the partner half.
            for w in range(len(group)+1):
                assert 0 <= max(0, 60-w) <= other
                assert 60 <= w+max(0, 60-w) <= max(60, len(group))
        log = {}
        assert combine(systems, ids, lambda g: range(len(g)+1), log)
        assert log['cost'] == 74*61**(len(groups)-1) and log['over cap']
        for full in (False, True):
            c, residues = acquire(systems, ids, full=full, log={})
            atoms = []
            for pool in p.pools:
                a, = {c[i]*(2*by[ids[i]]-1) for i in pool}
                atoms.append(a)
            assert abs(atoms[0]) == 1 and max(map(abs, atoms)) <= (3 if full else 1)
            base = sum(map(abs, atoms))*60
            survivors = [w for w in range(base, base+14)
                         if all(w % q == r for q, r in residues.items())]
            assert bool(survivors) == (sign == trial)
            print('vertices, sign, trial, product, cap, full, integer, residues, retained',
                  size, sign, trial, log['cost'], len(ids)+1, full, base, residues, survivors)


if __name__ == '__main__':
    strides()
    for n, k in product((3, 4), range(2)):
        replay(n, k)
