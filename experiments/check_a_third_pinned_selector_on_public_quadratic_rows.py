"""Exercise the third-selector split on anonymous rows and its proof on old bits."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from random import Random

import affine_projections_before_selecting_hidden_parity_defaults as raw
from check_hidden_parity_defaults_without_the_rank_loss import (
    earlier, eight, elim, gate_polys, reorder, split,
)
from check_horn_deletions_that_change_under_identical_mixed_rows import (
    close, masks, minimum,
)
from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden
from check_signed_selector_search_at_the_hidden_horn_budget import pair
from ordering_old_bits_of_the_affinely_mixed_cubic_relation import interval
from recovering_the_activated_cubic_system_from_one_hidden_map import (
    Span, bits, bounded_word, point, values,
)
from trying_unit_propagation_before_computing_a_hidden_horn_orientation import attempt


def corners(items):
    return [r for i, s, u, v, b in items for r in pair(1 << i, s, 1 << u, 1 << v, b)]


def valid(n, H):
    return [w for w in range(1 << n) if all(w & m != v for m, v in H)]


def first():
    F = corners([(0, 1, 3, 5, 0), (1, 1, 3, 5, 1), (2, 0, 3, 4, 0), (2, 0, 3, 5, 0),
                 (2, 0, 4, 5, 1), (3, 0, 0, 2, 0), (3, 1, 1, 2, 0), (5, 1, 0, 1, 0)])
    assert close(6, F)[0] == set(F) and valid(6, F) == [5, 14, 21, 30]
    assert all((m & ~56 & ~v).bit_count() <= 1 for m, v in F)
    sys = raw.links(6, F)
    E = raw.unsplit(6, sys)
    W, prices = raw.propagate(sys, labels(sys), E)
    assert not E.residue(9) and not E.residue(7)
    assert prices[1][0] == prices[2][0] == 0 and all(prices[8])
    assert raw.include(W, [2]) and raw.include(W, [4]) and not raw.include(W, [2, 4])
    print("first obstruction, other site has two failing arms", E.basis, W.basis, prices)


def repeated(m, reverse=None):
    # a,b,c,p,q,r,h,y,z, then m-1 additional (a,b,c,y,z) groups.
    p, q, r, h = range(3, 7)
    items = []
    for j in range(m):
        a, b, c, y, z = (0, 1, 2, 7, 8) if j == 0 else range(5*j+4, 5*j+9)
        items += [(a, 1, y, z, 0), (b, 1, y, z, 0), (a, 1, p, r, 1), (b, 1, q, r, 1),
                  (c, 0, p, q, 0), (p, 1, a, c, 0), (q, 1, b, c, 0), (r, 1, a, b, 0)]
    items += [(h, 1, p, q, 1), (h, 0, p, r, 0), (h, 0, r, q, 1)]
    if reverse is not None:
        items += [(p, 1, 7, 8, int(reverse)), (q, 1, 7, 8, int(reverse))]
    return 5*m+4, corners(items)


def labels(sys):
    return {i: b for b in raw.parts(sys) for i in sys if b & i}


def hidden_space(sys, A, deleted):
    forms = [1]+A.basis
    for b in raw.parts(sys):
        mask = b & deleted
        if mask:
            forms += [2 << i for i in bits(b & sum(sys))]
            forms += [(2 << i) ^ ((mask & -mask) << 1) for i in bits(mask)]
    return Span(forms)


def remaining(E, R):
    return len(Span(E.basis+R.basis).basis)-len(E.basis)-1


def root(m, reverse=None):
    n, F = repeated(m, reverse)
    deleted = 24 | (128 if reverse is not None else 0)
    k = deleted.bit_count()
    assert all((s & ~deleted & ~(64 ^ v)).bit_count() <= 1 for s, v in F)
    if m <= 5:
        assert close(n, F)[0] == set(F)
    if m <= 2:
        assert len(valid(n, F)) == (0 if reverse else 3*(2**m))
    sys = raw.links(n, F)
    A = raw.unsplit(n, sys)
    R = hidden_space(sys, A, deleted)
    E, prices = raw.propagate(sys, labels(sys), A)
    assert all(not all(p) for p in prices.values())
    assert all(not E.residue(v) for v in (7, 9, 49, 64))
    S, _ = raw.obstruction(E, prices, raw.parts(sys))
    assert S == (2, 4, 768, 768) and all(R.residue(f) for f in S)
    assert remaining(E, R) == 1
    for t in (0, 1):
        L, _ = raw.propagate(sys, labels(sys), raw.include(E, [2 | t]))
        if reverse:
            assert L is None
        else:
            assert L and not L.residue(16 | t) and remaining(L, R) == 0
    T = {}
    ans, w = raw.decide(n, F, k, T, max_selectors=3)
    assert ans == ("NO" if reverse else "YES")
    assert raw.decide(n, F, k)[0] == "OPEN"
    assert T["probes"] == 2 and T["nodes"] == (1 if reverse else 2)
    if w is not None:
        assert all(w & s != v for s, v in F)
    print("conflicting defaults", n, m, reverse, ans, len(F), T)


DIGESTS = {
    (8, False): "978c07281677c76e784d734047935395a420c0a6186a834bf01fcf1e172e0905",
    (8, True): "5d2eaf7285bfc58a873d82cd706788a5b4f4258e3e193ad8a2a12e9ff27cda5d",
    (9, False): "95f83a8570d43cfac36363e846546a05e21c257ead4a4eac43fcedbf116def88",
    (9, True): "19ccb8b74026f46d41d686fbb6a5064d795ba1fb6dcb57fef3d0f8824c183723",
}


def public(n, yes):
    if n == 8:
        # The first two-selector stage implies a unique word. The
        # added link on selector 6 accepts or kills that very word.
        _, F, H = eight(-1)
        F, H = [[r for r in rows if r[0] != 97] for rows in (F, H)]
        assert valid(n, F) == [224]
        ext = pair(64, 1, 1, 128, int(yes))
        F, H = F+ext, H+ext
        assert (minimum(n, F)[0], minimum(n, H)[0]) == (2, 4)
        k, seed, first_pair, shift = 2, 35902, (2, 6), 1
    else:
        _, F = repeated(1, not yes)
        H = F
        k, seed, first_pair, shift = 3, 35901, (7, 8), 0
    assert close(n, F)[0] == set(H)
    F = [(m, v ^ (m & shift)) for m, v in reorder(n, F, first_pair)]
    solutions = valid(n, F)
    assert len(solutions) == ((1 if n == 8 else 6) if yes else 0)
    N, rows, names = hidden(n, masks(n, F), seed)
    digest = sha256()
    for r in rows:
        digest.update(r.to_bytes((N*N+N+8)//8, "little"))
    print("physical", n, yes, N, len(rows), len(F), digest.hexdigest())
    assert digest.hexdigest() == DIGESTS[n, yes]
    log = []
    ans, word = raw.public_word(N, rows, k, log, max_selectors=3)
    assert ans == ("YES" if yes else "NO")
    old = None
    if yes:
        assert not values(rows, point(N, word))
        old = values(names[3:3+n], 2*word+1)
        assert old in solutions and old == (195 if n == 8 else 88)
    else:
        assert word is None
    print("literal receiver", n, yes, log, "truth", solutions, "lift", old)
    chart = raw.recover(N, rows)
    assert bounded_word(chart, 8)[0] == interval(chart, 4).answer == "OPEN"
    assert elim(N, rows) == ("OPEN", [], len(rows))
    rivals = []
    for z in raw.presentations(chart):
        L = raw.corner_list(z)
        sys = raw.links(n, L)
        if n == 9 and not rivals:
            deleted = 97  # y and both dirty selector positions p,q after reordering
            assert any(all((s & ~deleted & ~(z0 ^ v)).bit_count() <= 1
                           for s, v in L) for z0 in range(512))
            A = raw.unsplit(n, sys)
            R = hidden_space(sys, A, deleted)
            E, pending = raw.propagate(sys, labels(sys), A)
            S, _ = raw.obstruction(E, pending, raw.parts(sys))
            assert S == (8, 16, 6, 6) and all(R.residue(f) for f in S)
            for t in (0, 1):
                child, _ = raw.propagate(sys, labels(sys), raw.include(E, [8 | t]))
                if yes:
                    assert child and remaining(child, R) == 0 < remaining(E, R)
                else:
                    assert child is None
        residual = elim(n, gate_polys(n, L)) if sys else ("SKIP",)
        rivals.append((raw.decide(n, L, k)[0], split(n, L, k)[0], earlier(n, L, k)[0],
                       attempt(n, L, 0)[0], attempt(n, L, k)[0], residual))
    print("rivals", n, yes, rivals)
    assert all(r[:2] == ("OPEN", "OPEN") and r[4] == ans for r in rivals)
    if n == 8:
        assert len(rivals) == 2
        assert all(r[2:4] == ("OPEN", "OPEN") and r[5] == ("OPEN", [2, 1], 8)
                   for r in rivals)
    else:
        assert log[-1][1]["probes"] == 2
        assert all(r[2] == ans for r in rivals)


def physical():
    for n in (8, 9):
        for yes in (False, True):
            public(n, yes)


def audit(n, F, H, k, deleted, z, stats):
    """Use the orientation only to follow both children guaranteed by the proof."""
    assert all((m & ~deleted & ~(v ^ z)).bit_count() <= 1 for m, v in F)
    sys = raw.links(n, H)
    B, lab = raw.parts(sys), labels(sys)
    assert all((c & sum(sys)).bit_count() <= 3 for c in B)
    A = raw.unsplit(n, sys)
    R = hidden_space(sys, A, deleted)
    if not A.residue(1):
        stats["affine_NO"] += 1
        return
    assert remaining(A, R) <= 3*k

    def follow(E, limit):
        E, S, solution = raw.stabilize(sys, lab, B, E, stats)
        if E is None:
            stats["dead"] += 1
            return
        if solution:
            stats["complete"] += 1
            return
        cost = remaining(E, R)
        assert cost > 0 and limit > 0
        choice = next((f for f in S if not R.residue(f)), None)
        if choice is None:
            choice = S[0]
            a = choice >> 1
            block = lab[a]
            assert len(S) == 4 and not (block & deleted)
            i = [v for v in sys if v & block]
            assert len(i) == 3
            b = S[1] >> 1
            assert b in i and b != a
            c, = [v for v in i if v not in (a, b)]
            assert not E.residue(2*c | int(not z & c))
            assert not E.residue(2*(a+b) | int((z & (a+b)).bit_count() != 1))
            stats["indirect"] += 1
        else:
            stats["direct"] += 1
        for s in (0, 1):
            child, _ = raw.propagate(sys, lab, raw.include(E, [choice ^ s]))
            if child:
                assert remaining(child, R) < cost
            else:
                assert not R.residue(choice)
            follow(child, limit-1)

    follow(A, 3*k)


def explicit_qhorn():
    from itertools import product
    from check_two_shared_selector_sites_at_a_hidden_horn_budget import obstruction

    n, F, H = obstruction(3)
    assert close(n, F)[0] == set(H)
    assert all((scope & ~3 & ~v).bit_count() <= 1 for scope, v in F)
    for j in range(3):
        group = [2+4*j+r for r in range(4)]
        sites = sum(1 << i for i in group)
        rows = [(m, v) for m, v in H if not m & ~sites]
        assert len(rows) == 8
        for weights in product(range(3), repeat=4):
            cost = dict(zip(group, weights))
            assert any(sum(2-cost[i] if v >> i & 1 else cost[i]
                           for i in bits(m)) > 2 for m, v in rows)
    print("explicit q-Horn certificates all excluded", 3*81)


def stress():
    rng = Random(94029)
    t = Counter()
    for n in range(4, 10):
        for _ in range(350):
            width = rng.randrange(1, n+1)
            b = [i//3 if i < width else rng.randrange((width+2)//3) for i in range(n)]
            groups = {}
            for i in range(width):
                for u, v in combinations(range(n), 2):
                    if b[u] != b[v] or i in (u, v) or rng.random() < .32:
                        continue
                    p = pair(1<<i, rng.randrange(2), 1<<u, 1<<v, rng.randrange(2))
                    groups[p[0][0]] = p
            H = [x for P in groups.values() for x in P]
            if close(n, H)[0] != set(H):
                continue
            F = H.copy()
            rng.shuffle(F)
            for i in reversed(range(len(F))):
                g = F[:i]+F[i+1:]
                if close(n, g)[0] == set(H):
                    F = g
            k, (deleted, z), _ = minimum(n, F)
            audit(n, F, H, k, deleted, z, t)
            ans, w = raw.decide(n, H, k, max_selectors=3)
            solutions = valid(n, H)
            assert (ans == "YES" and w in solutions) if solutions else ans == "NO"
            t[ans] += 1
            sys = raw.links(n, H)
            if any((c & sum(sys)).bit_count() == 3 for c in raw.parts(sys)):
                t["three"] += 1
    print("small truth and rank audit", t)
    # On one-sided conflicts exactly one simulated child fails.
    n, F = repeated(1)
    for i in (3, 4):
        G = F+pair(1<<i, 1, 128, 256, 1)
        assert close(n, G)[0] == set(G)
        T = {}
        ans, w = raw.decide(n, G, 3, T, max_selectors=3)
        assert T["forced"] == 1 and T["depth"] == 0
        assert ans == "YES" and w in valid(n, G)
    # An arbitrary complement shift must not affect the secret-directed path.
    T = Counter()
    for z in range(1<<n):
        G = [(u, v ^ (z & u)) for u, v in F]
        audit(n, G, G, 2, 24, z ^ 64, T)
    assert T["indirect"] == 1 << n and T["complete"] == 2 << n
    print("all shifts of the clean conflict", T)


if __name__ == "__main__":
    first()
    for m in (1, 2, 4, 12, 32):
        for reverse in (None, True):
            root(m, reverse)
    explicit_qhorn()
    stress()
    physical()
