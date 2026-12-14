"""Physical hidden maps with identical polar lists and no affine pruning."""
from itertools import combinations

from check_mixing_the_affine_information_in_a_fixed_polar_map import (
    hidden, truth,
)
from ordering_old_bits_of_the_affinely_mixed_cubic_relation import (
    change, interval, interval_word, ordered, orders, trace, windows,
)
from recovering_the_activated_cubic_system_from_one_hidden_map import (
    Span, bounded_word, derived, multiply, on_cubics, point, recover, values,
)


def growth(n, yes):
    # Bit zero is first, 11 is the integer with bits 1,1,0,1.
    masks = [17 if yes else 21, 7, 24, 13, 22, 20, 18, 11, 26, 2]
    short = list(combinations(range(4), 3))
    full = list(combinations(range(n), 3))
    active = {8*full.index(short[i//8])+i%8 for i in masks}
    word = 11
    for j in range(4, n):
        bit = (j ^ (j >> 1)) & 1
        mask = ((word >> (j-2)) & 3) | ((1-bit) << 2)
        active.add(8*full.index((j-2, j-1, j))+mask)
        word |= bit << j
    return active, word


def reading(chart, names, basis):
    true = Span([f >> 1 for f in names[3:3+chart.n]]+[chart.center])
    return [true.solve(v) % (1 << chart.n) for v in basis]


def signed(n, yes, seed):
    active, goal = growth(n, yes)
    N, rows, names = hidden(n, active, seed)
    c = recover(N, rows)
    a = ordered(c)
    ids = reading(c, names, a)
    assert ids[2:] == [1 << j for j in range(2, n)]
    assert len(set(ids[:2])) == 2 and all(v in (1, 2, 3) for v in ids[:2])
    relation = c.cubics()
    masks, tests = relation
    assert len(tests) == n+6 and not derived(tests, [v >> (n+1) for v in tests])
    assert bounded_word(c, 8) == ("OPEN", None, 1 << n)
    raw = windows(n, masks, tests, 4)
    for trial in orders(a):
        inverse, changed = change(c, relation, trial)
        for u in range(1 << n):
            assert values(changed, on_cubics(masks, u)) == values(
                tests, on_cubics(masks, inverse.solve(u)))
        small = windows(n, masks, changed, 3)
        assert small is None
    result = interval(c, 4)
    assert result.answer == ("YES" if yes else "NO")
    enabled = sum(1 << i for i in active)
    expected = [i for i in range(1 << n) if not truth(n, i) & enabled]
    assert expected == ([goal] if yes else [])
    if yes:
        w = result.word
        assert not values(rows, point(N, w))
        assert values(names[3:3+n], 1 | (w << 1)) == goal
    else:
        assert result.word is None
    print("growing", n, N, len(rows), "old", reading(c, names, c.variables),
          "order", ids, "affine", 1 << n, "raw width four", raw is not None,
          result.answer, result.word)
    return tuple(r >> (N+1) for r in rows), raw is not None


def masks_control():
    domains = []
    for seed in (473, 91, 161, 104):
        n = 5
        slots = list(combinations(range(n), 3))
        N, rows, _ = hidden(n, {8*slots.index((1, 2, 3))+4}, seed)
        c = recover(N, rows)
        relation = c.cubics()
        passes = []
        for order in orders(ordered(c)):
            inverse, tests = change(c, relation, order)
            blocks = windows(n, relation[0], tests, 3)
            passes.append(blocks is not None)
            if blocks is not None:
                t = trace(relation[0], blocks, 3)
                assert t is not None and c.verify(c.lift(inverse.solve(t)))
        result = interval_word(N, rows, 3)
        assert passes.count(True) == 2 and result.answer == "YES"
        assert passes.index(True)+1 == result.orientations
        domains.append(result.orientations)
    assert max(domains) > 1
    N, rows, _ = hidden(5, {8*slots.index((0, 2, 4))}, 481)
    assert interval_word(N, rows, 3).answer == "OPEN"
    print("first plane", domains, "width-three nonlocal OPEN")


def ambiguity(n):
    # Two full charts for the identical public relation, including one
    # activation at (0,0,0) on the first triple. Recovering its first
    # coordinate literally would be ambiguous.
    N, rows, names = hidden(n, {0}, 131)
    s = Span(rows)
    a, b, r = names[:3]
    x = names[3:3+n]
    rest = iter(names[3+n:])
    pairs, triples = (list(combinations(range(n), e)) for e in (2, 3))
    y = {ij: next(rest) for ij in pairs}
    z = {ijk: next(rest) for ijk in triples}
    x[0] ^= x[1]
    y[0, 1] ^= x[1]
    for k in range(2, n):
        y[0, k] ^= y[1, k]
        z[0, 1, k] ^= y[1, k]
        for j in range(2, k):
            z[0, j, k] ^= z[1, j, k]
    w = list(rest)
    chart = [a, b, r]+x+list(y.values())+list(z.values())+w
    assert len(Span(c >> 1 for c in chart).basis) == N
    alt = [multiply(N, a, b)^1, multiply(N, r, a)]
    alt.extend(multiply(N, x[i], x[j]) ^ y[i, j] for i, j in pairs)
    alt.extend(multiply(N, y[i, j], x[k]) ^ z[i, j, k] for i, j, k in triples)
    alt.extend(multiply(N, r, v) for v in chart[3:])
    alt[-len(w)] ^= a ^ x[0] ^ x[1] ^ x[2] ^ y[0, 1] ^ y[0, 2] ^ y[1, 2] ^ z[0, 1, 2]
    assert len(alt) == len(rows) == len(Span(alt).basis)
    assert all(not s.residue(f) for f in alt)
    print("same span shear", n, len(alt))


if __name__ == "__main__":
    masks_control()
    for n in range(4, 8):
        A, raw_a = signed(n, False, 473)
        B, raw_b = signed(n, True, 473)
        assert A == B
        if n >= 6:
            assert not raw_a and not raw_b
        ambiguity(n)
