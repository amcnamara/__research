"""Small exhaustive rank attacks, mixed public choices and clean false positives."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from random import Random
from unittest.mock import patch

import affine_projections_before_selecting_hidden_parity_defaults as raw
import charged_components_from_public_cross_dependencies as branch
from check_a_third_pinned_selector_on_public_quadratic_rows import (
    DIGESTS, corners, hidden_space, remaining, repeated, valid,
)
from check_hidden_parity_defaults_without_the_rank_loss import (
    earlier, elim, family, gate_polys, reorder,
)
from check_horn_deletions_that_change_under_identical_mixed_rows import close, masks, minimum
from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden
from check_signed_selector_search_at_the_hidden_horn_budget import pair
from ordering_old_bits_of_the_affinely_mixed_cubic_relation import interval
from recovering_the_activated_cubic_system_from_one_hidden_map import (
    bits, bounded_word, point, values,
)
from trying_unit_propagation_before_computing_a_hidden_horn_orientation import attempt


def four(reverse):
    a, b, c, d, p, q, r, h, y = range(9)
    F = [(a, 1, p, q, 1), (b, 1, p, q, 1), (c, 1, p, q, 1), (d, 0, p, q, 0),
         (p, 1, a, d, 0), (p, 1, b, c, 0), (q, 1, b, d, 0), (q, 1, a, c, 0),
         (h, 1, p, q, 1), (h, 0, p, r, 0), (h, 0, q, r, 1)]
    F += [(i, 1, r, y, 0) for i in (a, b, c)]
    F += [(i, 1, r, y, int(reverse)) for i in (p, q)]
    return corners(F)


def double(m, yes):
    n, F, H = family(m)
    a, b, x, u, w, t = 1, 2, 4, 16, 1<<n, 2<<n
    less = (pair(a, 0, b, w, 1)+pair(u, 1, a, t, 0)+pair(x, 1, a, w, 1)+pair(b, 0, w, t, 0))
    add = pair(w, 1, a, t, int(yes))+pair(t, 0, a, b, 0)
    for i in range(m):
        for j in range(m):
            if i != j:
                add += pair(u<<(4*i), 1, x<<(4*j), (2*x)<<(4*j), 0)
    return n+2, F+less+add, H+less+add


HASH = {
    ("pin", True): "0e5f62fa69a07abf9e5c0b2cd596cc64b9ad31ec0289d92e28420c549501644c",
    ("pin", False): "4628a37c2a68673b585e3f4589197c8ac6e244fb5ce5addd26b76ee7be2264f9",
    ("switch", True): "19369ef75f9d470b4c25002817cf5e2c425c269e835a08ad4acad598ae0dd06b",
    ("switch", False): "4e32bb76c4584f135be70efcb1b020227cec9a405910a05e2d23dd6c6eda26fc",
    ("easy", True): "b6ef51457b5787f30568c8b3cd059cb78de69597f8e03de9964e4ffc071f01db",
    ("alternate", True): "47944538d5bd82fcfe6d69bd44bceff36842c3a370df312ee0440d4ec37006c9",
    ("old", True): DIGESTS[9, True],
    ("old", False): DIGESTS[9, False],
}


def physical(kind, yes):
    if kind in ("switch", "easy", "alternate"):
        n, F, H = double(1, yes)
        k, indices, toggle, seed = 2, (2, 6), 1, {"switch": 35903, "easy": 35901, "alternate": 35902}[kind]
        assert (minimum(n, F)[0], minimum(n, H)[0]) == (2, 4)
    elif kind == "pin":
        n = 9
        F = H = four(not yes)
        k, indices, toggle, seed = 3, (6, 8), 0, 35901
    else:
        n, F = repeated(1, not yes)
        H = F
        k, indices, toggle, seed = 3, (7, 8), 0, 35901
    assert close(n, F)[0] == set(H)
    F = [(m, v ^ (m & toggle)) for m, v in reorder(n, F, indices)]
    solutions = valid(n, F)
    assert len(solutions) == ({"pin": 12, "old": 6}.get(kind, 1) if yes else 0)
    N, rows, names = hidden(n, masks(n, F), seed)
    digest = sha256()
    for r in rows:
        digest.update(r.to_bytes((N*N+N+8)//8, "little"))
    assert digest.hexdigest() == HASH[kind, yes]
    print("test", kind, yes, N, len(rows), len(F), digest.hexdigest())
    seen = []

    def record(N, rows):
        # Capture this actual recovery for the comparators without regenerating the map.
        chart = raw.recover(N, rows)
        seen.append(chart)
        return chart

    log = []
    with patch.object(branch, "recover", record):
        ans, word = branch.public_word(N, rows, k, log)
    assert ans == ("YES" if yes else "NO")
    oldw = None
    if yes:
        assert not values(rows, point(N, word))
        oldw = values(names[3:3+n], 2*word+1)
        assert oldw in solutions and oldw == {"pin": 444, "old": 308}.get(kind, 195)
    else:
        assert word is None
    print("chosen", kind, yes, oldw, log)
    chart, = seen
    (_, tr), = log
    if kind == "pin":
        assert tr["first"][0] == (60, [(195, 28)]) and tr["first"][1][0] == 128
    if kind == "old":
        assert tr["first"][0] == (28, [(224, 12)]) and tr["first"][1][0] == 64
    out = []
    for reading in raw.presentations(chart):
        L = raw.corner_list(reading)
        score = elim(n, gate_polys(n, L)) if raw.links(n, L) else ("skip",)
        out.append((raw.decide(n, L, k, max_selectors=3)[0], earlier(n, L, k)[0],
                    attempt(n, L, 0)[0], attempt(n, L, k)[0], score))
    assert elim(N, rows) == ("OPEN", [], len(rows))
    assert bounded_word(chart, 8)[0] == interval(chart, 4).answer == "OPEN"
    assert all(r[3] == ans for r in out)
    if kind in ("switch", "easy", "alternate"):
        assert len(out) == 2
        assert all(r[:2] == ("OPEN", "OPEN") and r[-1] == ("OPEN", [2, 1], 8) for r in out)
        assert all(r[2] == ("YES" if kind == "easy" else "OPEN") for r in out)
    else:
        assert all(r[1] == ans for r in out)
        if kind == "pin":
            assert all(r[0] == "OPEN" for r in out)
    print("rivals", out)



def directed(n, F, H, k, deleted, z, stat):
    """Audit the guaranteed path with a hidden certificate, after building the public rows."""
    assert all((m & ~deleted & ~(z ^ v)).bit_count() <= 1 for m, v in F)
    sys = raw.links(n, H)
    blocks = raw.parts(sys)
    lab = {1 << j: c for c in blocks for j in bits(c)}
    cross = branch.crossings(sys, lab)
    A = raw.unsplit(n, sys)
    R = hidden_space(sys, A, deleted)
    width = branch.width(sys, blocks)
    if not A.residue(1):
        return
    assert remaining(A, R) <= k*width

    def visit(E):
        E, P = raw.propagate(sys, lab, E)
        if not E:
            return
        S, w, issue = branch.propose(sys, blocks, cross, E, P)
        if not any(all(x) for x in P.values()):
            # Audit every pair independently even at nodes without a conflict.
            default = branch.default_word(sys, E, P)
            clean = {c for c in blocks if not c & deleted and
                     all(not p[int(bool(z & i))] for i, p in P.items() if i & c)}
            for c in clean:
                for d, row in branch.projected_rows(c, cross, P, default):
                    if d in clean:
                        assert not E.residue(2*row | ((row & z).bit_count() & 1))
                        stat["clean scores"] += 1
        if w is not None:
            return
        if issue is not None:
            stat["conflicts"] += 1
            if issue[1]:
                stat["external"] += 1
        else:
            stat["both"] += 1
        f = next((f for f in S if not R.residue(f)), None)
        assert f is not None, (n, H, F, k, deleted, z, S, E.basis, P, issue)
        assert len(S) <= (width+1)**2
        for t in (0, 1):
            child = raw.include(E, [f ^ t])
            assert remaining(child, R) < remaining(E, R)
            visit(child)

    visit(A)


def stress(cases=180):
    rng = Random(8081)
    stat = Counter()
    for n in range(4, 10):
        for _ in range(cases):
            width = rng.randrange(1, n+1)
            b = [rng.randrange(1+rng.randrange(4)) for _ in range(n)]
            groups = {}
            for i in range(width):
                for u, v in combinations(range(n), 2):
                    if b[u] != b[v] or i in (u, v) or rng.random() < .45:
                        continue
                    p = pair(1 << i, rng.randrange(2), 1 << u, 1 << v, rng.randrange(2))
                    groups[p[0][0]] = p
            H = [r for group in groups.values() for r in group]
            if close(n, H)[0] != set(H):
                continue
            rng.shuffle(H)
            F = H.copy()
            for i in reversed(range(len(F))):
                g = F[:i]+F[i+1:]
                if close(n, g)[0] == set(H):
                    F = g
            k, (delta, z), _ = minimum(n, F)
            directed(n, F, H, k, delta, z, stat)
            ans, w = branch.decide(n, H, k)
            vals = valid(n, F)
            assert (ans == "YES" and w in vals) if vals else ans == "NO"
            stat[ans] += 1
            sys = raw.links(n, H)
            stat["width4+"] += int(branch.width(sys, raw.parts(sys)) > 3)
    print(stat)


def charged_rank():
    H = four(False)
    sys = raw.links(9, H)
    B = raw.parts(sys)
    lab = {1 << j: c for c in B for j in bits(c)}
    A = raw.unsplit(9, sys)
    R = hidden_space(sys, A, 48)
    E, prices = raw.propagate(sys, lab, A)
    assert len(valid(9, H)) == 12 and remaining(E, R) == 1
    assert not E.residue(15) and not E.residue(17)
    old = raw.obstruction(E, prices, B)[0]
    assert old == (2, 640, 640, 640)
    rounds = []
    for f in (2, 4, 8, 640, 32):
        costs = []
        for t in (0, 1):
            W, _ = raw.propagate(sys, lab, raw.include(E, [f ^ t]))
            costs.append(None if W is None else remaining(W, R))
        rounds.append(costs)
    assert rounds == [[0, 1], [0, 1], [1, 1], [1, None], [0, 0]]
    print("local, failing equation, proposed external", rounds)
    count = Counter()
    for sign in range(1 << 9):
        G = [(m, v ^ (m & sign)) for m, v in H]
        directed(9, G, G, 2, 48, sign ^ 128, count)
        tr = {}
        ans, w = branch.decide(9, G, 2, tr, cap=1)
        assert ans == "YES" and all(w & m != v for m, v in G)
        assert tr["first"][0] == (15, [(368, 7)]) and tr["first"][1][0] == 32
    print("all sign shifts", count)


def aliases(t, reverse):
    x, y, p, q, r = 9, 10, 4, 5, 6
    F, tails = [], []
    for j in range(t):
        d, e, f, v, u = range(11+5*j, 16+5*j)
        F += corners([(x, 1, d, e, 0), (y, 1, d, e, 0), (d, 1, x, y, 0), (e, 1, x, y, 0),
                      (d, 0, p, q, 0), (v, 1, e, f, 0), (f, 1, x, u, 0), (f, 1, y, u, 0),
                      (f, 1, p, q, 0), (f, 1, p, r, 0), (f, 1, r, q, 1), (v, 1, 0, x, 0)])
        miss, keep = corners([(f, 1, x, y, 1)])
        F.append(keep)
        tails.append(miss)
    F += four(reverse)
    return 11+5*t, F, F+tails


def false_positives():
    for t in (1, 2, 4, 8, 17):
        for reverse in (False, True):
            n, F, H = aliases(t, reverse)
            if t <= 4:
                assert close(n, F)[0] == set(H)
            stat = Counter()
            directed(n, F, H, 2+reverse, 48 | (256 if reverse else 0), 128, stat)
            sys = raw.links(n, H)
            B = raw.parts(sys)
            lab = {1 << j: c for c in B for j in bits(c)}
            A = raw.unsplit(n, sys)
            E, P = raw.propagate(sys, lab, A)
            X = branch.crossings(sys, lab)
            f = branch.default_word(sys, E, P)
            rows = list(branch.projected_rows(lab[1], X, P, f))
            assert [r for d, r in rows] == [1536]*t+[7]
            assert branch.locate(lab[1], X, P, f) == [rows[0], rows[-1]]
            R = hidden_space(sys, A, 48 | (256 if reverse else 0))
            first = 2 << 12
            assert R.residue(first) and not R.residue(32)
            for s in (0, 1):
                L, _ = raw.propagate(sys, lab, raw.include(E, [first | s]))
                assert L and remaining(L, R) == remaining(E, R)
            tr = {}
            ans, w = branch.decide(n, H, 2+reverse, tr, cap=1)
            assert ans == ("NO" if reverse else "YES")
            assert tr["first"][1][:2] == (first, 32)
            assert tr["nodes"] == 4+reverse
            if w is not None:
                assert all(w & m != v for m, v in F)
            print("replicated", t, n, len(F), len(H), ans, tr["nodes"], stat["clean scores"])


def switches():
    for m in (1, 2, 3, 7, 12):
        for yes in (True, False):
            n, F, H = double(m, yes)
            assert all((mask & ~3 & ~v).bit_count() <= 1 for mask, v in F)
            if m == 1:
                assert valid(n, F[:-4]) == [13, 224]
                if not yes:
                    assert valid(n, F[:-2]) == [13]
                    assert valid(n, F[:-4]+F[-2:]) == [224]
            if m <= 7:
                assert close(n, F)[0] == set(H)
            tr = {}
            ans, w = branch.decide(n, H, 2, tr)
            assert ans == ("YES" if yes else "NO") and tr["width"] == 4
            assert earlier(n, H, 2)[0] == raw.decide(n, H, 2, max_selectors=3)[0] == "OPEN"
            assert elim(n, gate_polys(n, H))[0] == "OPEN"
            if w is not None:
                assert all(w & m != v for m, v in F)
            print("double switch", m, n, len(F), len(H), ans, tr["nodes"], tr["depth"])


if __name__ == "__main__":
    charged_rank()
    false_positives()
    switches()
    stress()
    for mode, bit in HASH:
        physical(mode, bit)
