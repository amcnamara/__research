"""Seeded old readings and two fully mixed public row controls."""
from itertools import combinations
from random import Random

from check_horn_deletions_that_change_under_identical_mixed_rows import (
    close, groups, masks, minimum,
)
from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden
from horn_deletions_on_the_measured_cubic_span import corner_list, decide as previous
from listing_the_active_triples_on_an_affinely_mixed_binary_map import presentations
from ordering_old_bits_of_the_affinely_mixed_cubic_relation import interval
from recovering_the_activated_cubic_system_from_one_hidden_map import (
    bits, bounded_word, point, recover, values,
)
from reducing_aliased_coordinates_of_hidden_horn_constraints import (
    checks, decide, quotient, shared_pairs, vertex_cover, words,
)
from trying_unit_propagation_before_computing_a_hidden_horn_orientation import attempt


def core(yes):
    lines = (25, 97, 42, 82, 76, 52)
    rows = [(m, v ^ (m & 1)) for m in lines for v in (0, m)]
    if not yes:
        rows.extend([(42, 40), (42, 8), (52, 20), (52, 48), (25, 8), (25, 0)])
    return rows


def fan(yes, d):
    rows = core(yes)
    for j in range(d):
        x, b = 128 << (4*j), 256 << (4*j)
        u, v = (2, 4) if not j else (x >> 2, x >> 1)
        rows += [(x|1|b, x|h) for h in (0, 1, b, b|1)]
        rows += [(x|u|v, x|h) for h in (u, v, u|v)]
    return rows


def physical(yes):
    n = 9
    F = fan(yes, 1)
    N, rows, names = hidden(n, masks(n, F), 7102)
    c = recover(N, rows)
    lists = list(presentations(c))
    assert interval(c, 4).answer == "OPEN"
    assert bounded_word(c, 8)[0] == "OPEN"
    assert all(previous(z, 4).answer == "OPEN" for z in lists)
    cheap = [attempt(n, corner_list(z), 0)[0] for z in lists]
    out = []
    ans, full = words(lists, 4, log=out)
    assert ans == ("YES" if yes else "NO")
    old = None
    if yes:
        assert not values(rows, point(N, full))
        old = values(names[3:3+n], 2*full+1)
        assert all(old & m != v for m, v in F)
    print("physical", yes, N, len(rows), cheap, out, old)


def controls():
    for yes in (False, True):
        for d in (1, 2, 3, 4, 12):
            F = fan(yes, d)
            n = 5+4*d
            assert max(shared_pairs(n, F)) == 0
            H, _ = close(n, F)
            assert len(H) == len(F)+d
            assert attempt(n, list(H), 0)[0] == "OPEN"
            trace = {}
            ans, w = decide(n, H, 4, trace=trace)
            assert ans == ("YES" if yes else "NO")
            if w is not None:
                assert all(w & m != v for m, v in F)
            if d <= 3:
                assert minimum(n, F)[0] == 4
                assert minimum(n, list(H))[0] == 4+d
            assert trace["defect"] == 0 and trace["pins"] == d
            print("fan", n, len(F), len(H), d, ans)

def tower(k):
    assert k >= 3
    rows = []
    n = k
    # All pair XORs of k deleted inputs are free consequences in the
    # affine quotient. Make one complementary alias of each XOR.
    for i, j in combinations(range(k), 2):
        a, b, x = 1 << i, 1 << j, 1 << n
        c = 1 << next(t for t in range(k) if t != i and t != j)
        y = 2 << n
        n += 2
        rows.extend((a|b|x, v) for v in (a, b, x, a|b|x))
        rows.extend((x|y|c, h) for h in (0, c, x|y, x|y|c))
    assert not any(shared_pairs(n, rows))
    assert all((m & ~((1 << k)-1) & ~(v ^ sum(1 << i for i in range(k+1, n, 2)))).bit_count() <= 1
               for m, v in rows)
    A, r = checks(n, rows)
    q = quotient(n, A)
    assert r == 0 and len(q.directions) == k
    assert q.count == q.support.bit_count() == k*(k+1)//2
    ans, word = decide(n, rows, k)
    assert ans == "YES" and all(word & m != v for m, v in rows)
    assert decide(n, rows, k-1)[0] == "OPEN"
    print("tower", k, n, r, len(A.basis), q.support.bit_count(), len(q.directions))


def nonlinear():
    for t in (1, 2, 3, 4):
        n = 4*t+1
        H = [r for g in groups(t) for r in g]
        F = [r for g in groups(t) for r in g[1:]]
        a, r = checks(n, H)
        assert r == t and not a.basis and minimum(n, F)[0] == 1
        assert (decide(n, H, 1)[0] == "OPEN") == (t > 1)
        assert attempt(n, H, 0)[0] == "YES"
        graph = shared_pairs(n, H)
        assert vertex_cover(graph, 2*t-1) is None
        assert decide(n, H, 1, 2*t)[0] == "YES"
        print("prime", t, "shared defect", r, "cover", 2*t)
    # Every pair of variables occurs with an arbitrary
    # third, but one corner per triple guarantees projected independence.
    for n in (5, 8, 11):
        complete = [(sum(1 << i for i in t), 0) for t in combinations(range(n), 3)]
        _, r = checks(n, complete)
        assert r == 0 and vertex_cover(shared_pairs(n, complete), n-2) is None
        assert decide(n, complete, 0)[0] == "YES"


def random_test():
    rng = Random(55327)
    cases = yes = no = 0
    for n in range(3, 9):
        scopes = [sum(1 << i for i in t) for t in combinations(range(n), 3)]
        for rep in range(150):
            rng.shuffle(scopes)
            D = rng.randrange(1 << n)
            z = rng.randrange(1 << n)
            F = set()
            for m in scopes[:rng.randint(1, min(len(scopes), n+1))]:
                for _ in range(rng.randint(1, 9)):
                    v = rng.getrandbits(n) & m
                    if (m & ~D & ~(v ^ z)).bit_count() <= 1:
                        F.add((m, v))
            H = list(close(n, F)[0])
            _, r = checks(n, H)
            k = minimum(n, list(F))[0]
            sol = {w for w in range(1 << n) if all(w & m != v for m, v in F)}
            graph = shared_pairs(n, H)
            tau = next(j for j in range(n+1) if vertex_cover(graph, j) is not None)
            for cap, t in ((k+2*r, 0), (k, tau)):
                ans, w = decide(n, H, cap, t)
                assert (ans == "YES" and w in sol) if sol else ans == "NO"
            cases += 1
            yes += bool(sol)
            no += not sol
    print("random", cases, yes, no)


if __name__ == "__main__":
    controls()
    for k in (3, 4, 7, 11):
        tower(k)
    nonlinear()
    random_test()
    physical(False)
    physical(True)
