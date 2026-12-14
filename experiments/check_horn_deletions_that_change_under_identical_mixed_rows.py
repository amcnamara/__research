"""Adversarial generator pairs and measured Horn deletion comparisons."""
from itertools import combinations
from random import Random

from check_hidden_interval_activations_without_linear_pruning import growth
from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden
from horn_deletions_on_the_measured_cubic_span import (
    corner_list, decide, deletions, horn_word, numbered_horn,
)
from horn_private_agreement import phase_exists
from listing_the_active_triples_on_an_affinely_mixed_binary_map import indicator, presentations
from ordering_old_bits_of_the_affinely_mixed_cubic_relation import interval
from origins_of_a_mixed_activation_map import certifies
from recovering_the_activated_cubic_system_from_one_hidden_map import (
    Span, bits, bounded_word, combine, point, recover, values,
)


def minimum(n, rows):
    for k in range(n+1):
        split = deletions(n, rows, k)
        if split is not None:
            return k, split, horn_word(rows, *split)
    raise AssertionError("all-deleted should suffice")


def clause(m, v):
    return [-(i+1) if v >> i & 1 else i+1 for i in bits(m)]


def old_test(rows, deleted):
    return phase_exists([clause(m & ~deleted, v) for m, v in rows])


def matches():
    for n in range(3, 8):
        rng = Random(n)
        atoms = [(sum(1 << i for i in I), sum(((s >> j) & 1) << i for j, i in enumerate(I)))
                 for I in combinations(range(n), 3) for s in range(8)]
        for _ in range(200):
            rows = rng.sample(atoms, rng.randrange(min(len(atoms), 5*n)+1))
            k, (drop, _), w = minimum(n, rows)
            assert old_test(rows, 0) == (k == 0) and old_test(rows, drop)
            if k:
                assert not any(old_test(rows, b) for b in range(1 << n) if b.bit_count() == k-1)
            sol = {x for x in range(1 << n) if all(x & m != v for m, v in rows)}
            assert (w in sol) if sol else w is None
    print("matched prior and truth", 1000)


def slot(n, m, v):
    I = tuple(bits(m))
    return (8*list(combinations(range(n), 3)).index(I)
            + sum(((v >> i) & 1) << j for j, i in enumerate(I)))


def masks(n, rows):
    return {slot(n, *r) for r in rows}


def close(n, rows):
    small = [sum(1 << i for i in a) for k in range(4) for a in combinations(range(n), k)]
    space = Span(indicator(small, m, v) for m, v in rows)
    result = set()
    for m in {s for s, _ in rows}:
        v = m
        while True:
            if not space.residue(indicator(small, m, v)):
                result.add((m, v))
            if not v:
                break
            v = (v-1) & m
    return result, len(space.basis)


def groups(t):
    # The first plane consists of the first two private lock positions.
    e = 1 << (4*t)
    for j in range(t):
        a = 1 << j
        x, y, z = [1 << (t+3*j+i) for i in range(3)]
        yield [(x|y|z, x), (x|y|z, x|y|z), (x|y|e, x), (x|y|e, x|y|e),
               (x|z|e, x|z), (x|z|e, x|e), (y|z|a, y|a), (y|z|a, z|a)]


def prime_pair(t):
    n = 4*t+1
    F, G, H = [[row for block in groups(t) for j, row in enumerate(block) if j != omit]
               for omit in (0, 2, -1)]
    assert close(n, F) == close(n, G) == (set(H), 7*t)
    Z = [x for x in range(1 << n) if all(x & m != v for m, v in H)]
    assert len(Z) == 2*7**t
    for m, v in H:
        assert all(any((x ^ v) & (m ^ (1 << i)) == 0 for x in Z) for i in bits(m))
        assert len({x & m for x in Z}) == 6
    K = [minimum(n, rows)[0] for rows in (F, G, H)]
    assert K == [1, t, t] and all(not old_test(rows, 0) for rows in (F, G, H))
    assert old_test(F, 1 << (n-1))
    print("prime", t, len(Z), len(F), len(H), K)
    return F, G, H


def same_physical():
    t, n = 2, 9
    F, G, H = prime_pair(t)
    N, rows, names = hidden(n, masks(n, F), 9171)
    # A missing corner can be inserted by adding the five other slack
    # rows. Swapping it with the third one gives a second minimal basis.
    add, swap = names[:], names[:]
    for block in groups(t):
        j = [slot(n, *r)-8*84 for r in block[:6]]
        alt = combine([names[i] for i in j[1:]], 31)
        add[j[0]] ^= alt
        swap[j[0]], swap[j[2]] = alt, names[j[0]]
    for alt, rules in ((names, F), (swap, G), (add, H)):
        assert certifies(N, rows, alt, masks(n, rules))
    print("full row equality", N, len(rows))
    c = recover(N, rows)
    assert interval(c, 4).answer == "OPEN"
    systems = list(presentations(c))
    assert len(systems) == 2
    for z in systems:
        assert len(corner_list(z)) == 16
        assert decide(z, 1).answer == "OPEN"
        answer = decide(z, 2)
        assert answer.answer == "YES" and not values(rows, point(N, answer.word))
        old = values(names[3:3+n], (answer.word << 1) | 1)
        assert all(old & m != v for m, v in H)
        print("physical", n, answer.deletion, answer.orientation, old)


def spread(n, yes):
    active, _ = growth(n, yes)
    sigma = [2, 3, 4, n-1]+[i for i in range(n-1) if i not in (2, 3, 4)]
    moved = set()
    slots = list(combinations(range(n), 3))
    for j in active:
        triple = [sigma[i] for i in slots[j//8]]
        moved.add(slot(n, sum(1 << i for i in triple),
                       sum(((j >> h) & 1) << i for h, i in enumerate(triple))))
    N, rows, _ = hidden(n, moved, 3107)
    c = recover(N, rows)
    assert interval(c, 4).answer == "OPEN"
    assert bounded_word(c, 8)[0] == "OPEN"
    minima = [minimum(n, corner_list(z))[0] for z in presentations(c)]
    out = numbered_horn(N, rows, min(minima))
    assert out.answer == ("YES" if yes else "NO")
    if yes:
        assert c.verify(out.word)
    print("spread", n, len(rows), minima, out.answer, out.deletion)


if __name__ == "__main__":
    matches()
    prime_pair(1)
    prime_pair(3)
    for yes in (False, True):
        spread(7, yes)
    same_physical()
