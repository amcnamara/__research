"""Contradictory and satisfiable parity branches on the same mixed source."""
from itertools import combinations
from random import Random

from check_horn_deletions_that_change_under_identical_mixed_rows import close, minimum, masks
from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden
from horn_deletions_on_the_measured_cubic_span import corner_list
from listing_the_active_triples_on_an_affinely_mixed_binary_map import presentations
from opposite_parity_triggers_on_activated_cubic_lists import (
    alignment, decide, links, transversal, words,
)
from ordering_old_bits_of_the_affinely_mixed_cubic_relation import interval
from recovering_the_activated_cubic_system_from_one_hidden_map import (
    bits, Span, point, recover, values, bounded_word,
)
from reducing_aliased_coordinates_of_hidden_horn_constraints import (
    checks, decide as previous, shared_pairs, vertex_cover,
)
from trying_unit_propagation_before_computing_a_hidden_horn_orientation import attempt


def pair(t, bit, a, b, flip):
    m = t|a|b
    p = t*bit
    choices = (0, a|b) if flip else (a, b)
    return [(m, p|v) for v in choices]


def example(s, yes, tight=False):
    u, v = 1, 2
    F, H = [], []
    center = 0
    for i in range(s):
        x, a = 4 << (2*i), 8 << (2*i)
        y = 4 << (2*s+(0 if tight else 3*i))
        z, b = 2*y, 4*y
        center |= z
        lock = int(i % 2 and not yes)
        block = (pair(x, 0, u, v, lock)+pair(a, 0, u, v, lock)+pair(a, 1, y, z, 1)
                 +pair(x, 1, y, u, 0)+pair(x, 1, y, b, 0)+pair(x, 1, z, u, 0)+pair(x, 1, z, b, 0))
        H += block
        F += block[:-2]+block[-1:]
    assert all((m & ~3 & ~(v ^ center)).bit_count() <= 1 for m, v in F)
    return b.bit_length(), F, H


def cancelled(s):
    h, y = 1, 2
    F, H = [], []
    for j in range(s):
        z = 4 << (5*j)
        u, v, t, w = 2*z, 4*z, 8*z, 16*z
        P = [(y, u), (u, v), (v, z)]
        Q = [(u, z), (z, y), (y, v)]
        block = []
        for flag, tree in enumerate((P, Q)):
            for a, b in tree:
                block += pair(h, flag, a, b, 0)
        block += pair(t, 1, y, w, 0)+pair(t, 1, w, z, 0)+pair(t, 0, y, z, 0)
        assert block[-2][1] == y
        H += block
        F += block[:-2]+block[-1:]
    assert all((m & ~3 & ~v).bit_count() <= 1 for m, v in F)
    return w.bit_length(), F, H


def sizes():
    for s in (1, 2, 3, 7):
        n, F, H = cancelled(s)
        assert close(n, F)[0] == set(H)
        system = links(n, H)
        assert transversal(system, Span([]), s) is None
        assert transversal(system, Span([]), s+1) is not None
        log = {}
        assert decide(n, H, 0, log)[0] == "YES"
        assert log["unconditional"] == 3*s
        print("unconditional", s, n, len(H), s+1, log)
    for yes in (False, True):
        for s in (2, 3, 4, 7, 13):
            n, F, H = example(s, yes)
            assert close(n, F) == (set(H), len(F))
            assert checks(n, H)[1] == s
            if s <= 4:
                assert minimum(n, H)[0] == s+2
                assert minimum(n, F)[0] == 2
            assert vertex_cover(shared_pairs(n, H), s-1) is None
            assert previous(n, H, 2)[0] == "OPEN"
            ans, word = decide(n, H, 1)
            assert ans == ("YES" if yes else "NO")
            assert decide(n, H, 0)[0] == "OPEN"
            if yes:
                assert all(word & m != v for m, v in F)
            print("growth", s, n, len(H), ans)


def scramble(rows, off):
    def p(v):
        # Put x0 and a1 first, with different private cubic supports.
        pi = [2, 3, 0, 4, 5, 1, 6, 7, 8]
        return sum(1 << pi[i] for i in bits(v))
    return [(p(m), p(v) ^ (p(m) & off)) for m, v in rows]


def public(yes, shift, offset):
    n, F, H = example(2, yes, True)
    assert close(n, F)[0] == set(H)
    assert minimum(n, F)[0] == 2 and minimum(n, H)[0] == 3
    if shift:
        F = scramble(F, offset)
    N, rows, names = hidden(n, masks(n, F), 7123)
    c = recover(N, rows)
    systems = list(presentations(c))
    old = [previous(n, corner_list(t), 2)[0] for t in systems]
    plain = [attempt(n, corner_list(t), 0)[0] for t in systems]
    log = []
    ans, w = words(systems, 2, log)
    print("public", yes, shift, offset, N, len(rows), old, plain, ans, log)
    assert bounded_word(c, 8)[0] == interval(c, 4).answer == "OPEN"
    assert ans == ("YES" if yes else "NO")
    if shift and offset == 1:
        assert old == plain == ["OPEN", "OPEN"]
    if w is not None:
        assert not values(rows, point(N, w))
        read = values(names[3:3+n], 2*w+1)
        assert all(read & m != v for m, v in F)
        print("old word", read)


def shared():
    # Two shared sites, identified at the source. The split control
    # copies 0 and 3 to 5 and 8 on their selector occurrences only.
    specs = [(1, 0, 0, 4, 1), (1, 0, 0, 2, 1), (0, 0, 2, 4, 1),
             (1, 1, 3, 4, 0), (1, 1, 2, 4, 0), (3, 1, 2, 4, 1), (3, 0, 0, 4, 0)]
    for split in ((), (0,), (3,), (0, 3)):
        n = 5 if not split else 6+max(split)
        H = [r for t, f, a, b, p in specs
             for r in pair(1 << (t+5 if t in split else t), f, 1 << a, 1 << b, p)]
        assert close(n, H)[0] == set(H)
        sol = [w for w in range(1 << n) if all(w & m != v for m, v in H)]
        ans, w = decide(n, H, n)
        print("shared", split, n, ans, w, len(sol))
        if not split:
            assert not sol and ans == "OPEN"
        else:
            assert ans == "YES" and w in sol


def random_cases():
    rng = Random(324912)
    attempts = yes = no = overlap = 0
    for n in range(5, 9):
        for _ in range(160):
            # At most the last selector can also be an endpoint.
            t = rng.randrange(1, n-2)
            choices = {}
            for i in range(t):
                for a, b in combinations(range(t-rng.randrange(2), n), 2):
                    if i in (a, b) or rng.random() < .34:
                        continue
                    group = pair(1 << i, rng.randrange(2), 1 << a, 1 << b, rng.randrange(2))
                    choices[group[0][0]] = group
            H = [r for g in choices.values() for r in g]
            assert close(n, H)[0] == set(H)
            shared = alignment(links(n, H))
            assert shared is not None
            overlap += bool(shared)
            F = list(H)
            rng.shuffle(F)
            for j in range(len(F)-1, -1, -1):
                G = F[:j]+F[j+1:]
                if close(n, G)[0] == set(H):
                    F = G
            k = minimum(n, F)[0]
            sol = [w for w in range(1 << n) if all(w & m != v for m, v in F)]
            ans, w = decide(n, H, k)
            assert (ans == "YES" and w in sol) if sol else ans == "NO"
            attempts += 1
            yes += bool(sol)
            no += not sol
    print("random", attempts, yes, no, overlap)


if __name__ == "__main__":
    shared()
    sizes()
    random_cases()
    public(True, False, 0)
    public(True, True, 3)
    public(True, True, 1)
    public(False, True, 1)
