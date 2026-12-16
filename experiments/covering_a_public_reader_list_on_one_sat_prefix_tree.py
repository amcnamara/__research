"""Simultaneous forced collisions on one fully exposed SAT prefix tree.

Every leaf candidate is verified. The first failure location is used only by
the checking harness, never for choosing which majority searches to run.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
from types import SimpleNamespace

from reading_a_forced_mask_by_searching_the_public_hash_bucket import (
    parse, relaxation, solve,
)
from two_public_switches_on_one_moved_matching import (
    HashBody, public_rows, read_source, solutions, verify,
)


def layers(g):
    """Block size and vote size while G/2^(j+1) < remaining <= G/2^j."""
    for j in range(g):
        size = 1 << ((g//(j+1)).bit_length()-1)
        yield size << (j+1), size


def groups(g):
    for block, size in layers(g):
        for start in range(0, 1 << g, block):
            yield from combinations(range(start, start+block), size)


def pick(g, left):
    if len(left) == 1:
        return tuple(left)
    j = g-len(left).bit_length() + int(len(left).bit_count() == 1)
    block, size = tuple(layers(g))[j]
    for start in range(0, 1 << g, block):
        selected = sorted(i for i in left if start <= i < start+block)
        if len(selected) >= size:
            return tuple(selected[:size])
    raise AssertionError


def potential(g, number):
    return sum(min(number, 1 << k) for k in range(1, g+1))


def check_combinatorics():
    for g in range(1, 81):
        G = 1 << g
        for j, (block, size) in enumerate(layers(g)):
            assert G % block == 0 and 2*size*(j+1) > g
            assert comb(block, size) <= G**3
            for before in {G >> j, (G >> (j+1))+1}:
                after = before-(size+1)//2
                assert 4*(potential(g, before)-potential(g, after)) > g
    checked = 0
    for g in range(1, 5):
        menu = set(groups(g))
        for mask in range(1, 1 << (1 << g)):
            left = {i for i in range(1 << g) if mask >> i & 1}
            sample = pick(g, left)
            assert sample in menu
            r = len(left)
            assert 4*(potential(g, r)-potential(g, r-(len(sample)+1)//2)) > g
            checked += 1
    print('committee bounds through exponent 80, all small residual sets', checked)


def propagate(rows):
    """All voters use these same unit steps, including the signed pins."""
    while rows:
        row = min(rows, key=len)
        if len(row) != 1:
            return rows if row else None
        lit, = row
        rows = tuple(c if -lit not in c else tuple(v for v in c if v != -lit)
                     for c in rows if lit not in c)
    return ()


def bounded_search(rows, order, preferred, budget, stats):
    """Bounded DPLL, returning proved infeasible, unknown, or witnessed."""
    stats['nodes'] += 1
    if not rows:
        return -1 if rows is None else 1
    if not budget:
        return 0
    live = set(abs(v) for c in rows for v in c)
    k = next(i for i in order if i in live)
    bit = preferred >> (k-1) & 1
    return max(bounded_search(propagate(((k if b else -k,),)+rows),
                              order, preferred, budget-1, stats)
               for b in (bit, 1-bit))


def responses(n, source, equations, marker, flip, g, stats):
    """Read all clauses of both signed trials after the public projection."""
    assert marker.bit_count() == 1 and marker != 1
    units = tuple((t.bit_length()-1 if t & 1 else 1-t.bit_length(),)
                  for t in equations)
    k = marker.bit_length()-1
    assert all((x >> 1).bit_count() == 1 for x in equations)
    trials = tuple(propagate(((k if b ^ flip else -k,),) + units + source)
                   for b in (0, 1))
    for voter in range(1 << g):
        order = tuple(1+(j+voter) % n for j in range(n))
        field = 0x9E37*(1+voter)
        costs = tuple(bounded_search(t, order, field, 1+(voter % 3), stats)
                      for t in trials)
        stats['both queries'] += 1
        if costs[0] == costs[1]:
            stats['unresolved' if not costs[0] else 'equal resolved'] += 1
            yield (field >> (k-1) & 1) ^ flip
        else:
            yield int(costs[1] > costs[0])


def planted(n, x, delayed=False):
    """Proper XOR triples with one flexible pair."""
    assert n in (15, 29) and not x & 1
    main = [1]+list(range(4, n+1))
    if delayed:
        assert n == 29
        # All early coordinates occur, but the vote orders reach no tail
        # coordinate within three decisions at any of the first eleven pins.
        # The last ten equations already have rank ten on the tail.
        tail = list(range(20, 30))
        triples = [sorted(tail[(i+j) % 10] for j in (0, 1, 3)) for i in range(10)]
        triples.extend([k, u, v] for k, (u, v) in zip(main[:-10], combinations(tail, 2)))
    else:
        step = (0, 2, 5) if n == 15 else (0, 4, 13)
        triples = [sorted(main[(i+j) % len(main)] for j in step) for i in range(n-2)]
    cnf = []
    for triad in triples:
        truth = sum(x >> (k-1) & 1 for k in triad) % 2
        for signs in product(range(2), repeat=3):
            if sum(signs) % 2 != truth:
                cnf.append(tuple(-k if b else k for k, b in zip(triad, signs)))
    for signs in product(range(2), repeat=3):
        if sum(signs) % 2:
            cnf.append(tuple(-k if b else k for k, b in enumerate(signs, 1)))
    return sorted(cnf)


def prefix_rows(prefix):
    return tuple((2 << j) | b for j, b in enumerate(prefix))


def inspect(n, cnf, g, flip, *, literal):
    stats = Counter()
    truth = tuple(solutions(sorted(cnf, key=lambda c: -abs(c[0])), n))
    assert len(truth) == 2 and not any(w & 1 for w in truth)
    if literal:
        body = HashBody(n, cnf)
        template = SimpleNamespace(**{k: getattr(body, k) for k in
                                   ('mark', 'n', 'names', 'old', 'prefix', 'D',
                                    'start', 'width_bits')}, source=())
        initial = body.history(0, 4, [0]*(body.q-1), 2, flip)
        first = public_rows(body, None, initial)
        common = first[0][body.mark:]
        assert common == first[1][body.mark:]
        printed = sorted(read_source(template, first[1]))
        assert printed == cnf
        cnf = printed
        print('direct source names, clauses, trial names, active clauses',
              n, len(cnf), body.n, len(body.base))

        def header(prefix):
            j = len(prefix)
            return body.history(j, 4, list(prefix_rows(prefix))+[0]*(body.q-1-j),
                                2 << j, flip)

        def receive(prefix):
            history = header(prefix)
            # All prefix questions on this source share the very same body.
            arms = tuple(tuple((i, v+1, v+1) for i, v in enumerate((*history, b)))
                         + common for b in (0, 1))
            return arms, history

    @lru_cache(None)
    def replies(prefix):
        equations, marker = prefix_rows(prefix), 2 << len(prefix)
        if literal:
            # The common body and its public projection were acquired once.
            h = header(prefix)

            def bits(start, width):
                return sum(v << j for j, v in enumerate(h[start:start+width]))

            u = body.width_bits
            active = tuple(bits(2*u+(n+1)*i, n+1) for i in range(bits(0, u)))
            assert bits(u, u) == 4 and active == equations and h[-1] == flip
            assert bits(body.start, body.D) == marker
            equations = active
        return tuple(responses(n, tuple(cnf), equations, marker, flip, g, stats))

    # Both orientations are tried. Neither needs to know the first true bit.
    start = replies(())
    hits = {}
    menu = sorted(set(groups(g)))
    for committee, orient in product(menu, range(2)):
        y = ()
        trail = []
        for j in range(n):
            votes = replies(y)
            b = int(2*sum(votes[i] ^ start[i] ^ orient for i in committee)
                    > len(committee))
            trail.append(y)
            y += (b ^ flip,)
        if all(any(bool(y[abs(v)-1]) == (v > 0) for v in c) for c in cnf):
            if literal:
                print('witness from committee', committee, 'orientation', orient,
                      'verified source word', sum(v << i for i, v in enumerate(y)))
            return None
        # Only the independent checker sees the actual live prefixes.
        if orient != flip:
            continue
        live = list(truth)
        for j, prefix in enumerate(trail):
            same = [w for w in live if (w >> j & 1) == y[j]]
            if not same:
                assert j > 0
                # If this wrong choice was 1, the truth is the anchor.
                # Pair it instead with a second fixed opposite anchor below.
                bad = {i for i in committee
                       if replies(prefix)[i] ^ start[i] == y[j]}
                assert len(bad)*2 >= len(committee)
                hits[committee] = prefix, 1-y[j], bad
                break
            live = same
        else:
            raise AssertionError

    left = set(range(1 << g))
    adverse = {(): 0}
    used = []
    while left:
        committee = pick(g, left)
        prefix, b, bad = hits[committee]
        adverse[prefix] = b
        used.append((len(committee), len(bad), prefix, b))
        left -= bad
    assert g*len(used) < 8*(1 << g)
    # A forced 1 anchor is required to complete the dichotomy. For this
    # fixture take the first forced 1 after the flexible pair on a true word.
    w = truth[0]
    j = next(j for j in range(3, n) if w >> j & 1)
    adverse[tuple(w >> i & 1 for i in range(j))] = 1
    for i in range(1 << g):
        values = [{replies(p)[i] for p, b in adverse.items() if b == c}
                  for c in range(2)]
        assert values[0] & values[1]

    if literal:
        for prefix, forced in adverse.items():
            arms, h = receive(prefix)
            assert arms == public_rows(body, None, h)
            groups0, rows, history, mask = parse(template, arms)
            assert history == h and rows == prefix_rows(prefix)
            # A second direct solver beats the bounded voters on this source.
            w, rank = solve(n, (*rows, *relaxation(groups0)))
            assert rank >= n-1 and w in truth
            assert (w >> len(prefix) & 1) == forced
            for b in (0, 1):
                assert verify(body, h, b, arms[b], body.complete(h, b, [w])) == (
                    b == (forced ^ flip))
        print('sign', flip, 'failed full runs', 2*len(menu),
              'unique prefixes', replies.cache_info().currsize, stats)
        print('removals', used, 'same-size checks', len(adverse))
        assert (len(menu), replies.cache_info().currsize, len(adverse)) == (212, 6496, 7)
        assert stats['nodes'] == (464912, 470096)[flip]
    return used


if __name__ == '__main__':
    check_combinatorics()
    # Keep the initial successful controls before the changed ordering.
    for polarity in (0, 1):
        assert inspect(15, planted(15, 0x2498), 4, polarity, literal=True) is None
        assert inspect(29, planted(29, 0x12902498), 4, polarity, literal=False) is None
        assert inspect(29, planted(29, 0x12902498, True), 4, polarity, literal=True)
