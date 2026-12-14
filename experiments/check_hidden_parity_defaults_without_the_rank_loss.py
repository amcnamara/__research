"""Stress the rank argument, its component hypothesis and the physical exits."""
from itertools import combinations
from hashlib import sha256
from random import Random

from affine_projections_before_selecting_hidden_parity_defaults import (
    decide, include, obstruction, parts, projections, propagate, public_word, unsplit,
)
from check_horn_deletions_that_change_under_identical_mixed_rows import close, masks, minimum
from check_mixing_the_affine_information_in_a_fixed_polar_map import hidden
from check_signed_selector_search_at_the_hidden_horn_budget import example, pair
from check_two_shared_selector_sites_at_a_hidden_horn_budget import obstruction as family, two_trees
from coupled_parity_selectors_on_an_activated_cubic_list import (
    decide as split, groups, lift_loss,
)
from horn_deletions_on_the_measured_cubic_span import corner_list
from listing_the_active_triples_on_an_affinely_mixed_binary_map import presentations
from opposite_parity_triggers_on_activated_cubic_lists import links, unconditional
from ordering_old_bits_of_the_affinely_mixed_cubic_relation import interval
from recovering_the_activated_cubic_system_from_one_hidden_map import (
    Span, bits, bounded_word, derived, multiply, point, recover, restrict, values,
)
from reducing_aliased_coordinates_of_hidden_horn_constraints import decide as earlier
from trying_unit_propagation_before_computing_a_hidden_horn_orientation import attempt


def elim(n, polys):
    rows = Span(polys).basis
    stages = []
    while True:
        forms = Span(derived(rows, [f >> (n+1) for f in rows]))
        if not forms.residue(1):
            return "NO", stages, len(rows)
        if not forms.basis:
            return ("OPEN" if rows else "YES"), stages, len(rows)
        stages.append(len(forms.basis))
        for f in sorted(forms.basis, key=int.bit_length, reverse=True):
            j = f.bit_length()-2
            rows = [restrict(n, x, f >> 1, j, f&1) for x in rows]
        rows = Span(rows).basis


def gate_polys(n, H):
    return [multiply(n, (i << 1) | (1-s), f)
            for i, arms in links(n, H).items() for s, arm in enumerate(arms) for f in arm]


def small(yes):
    n, F, H = family(1)
    a, b, x, y, u, v, w = (1<<j for j in range(7))
    G = (pair(a, 0, b, w, 0)+pair(v, 1, b, w, 1)
         + pair(x, 1, b, w, 1)+pair(y, 1, b, w, int(yes)))
    return 7, F+G, H+G


def eight(reverse):
    n, F, H = family(1)
    specs = [(0, 0, 1, 6, 1), (4, 1, 0, 7, 0), (5, 1, 0, 6, 0),
             (2, 1, 0, 6, 1), (1, 0, 6, 7, 0), (2, 1, 0, 7, 0)]
    G = [row for j, (i, t, a, b, p) in enumerate(specs)
         for row in pair(1<<i, t, 1<<a, 1<<b, p ^ (j == reverse))]
    return 8, F+G, H+G

def reorder(n, F, first=(2, 6)):
    order = list(first)+[i for i in range(n) if i not in first]

    def p(w):
        return sum(((w >> i) & 1) << j for j, i in enumerate(order))
    return [(p(s), p(v)) for s, v in F]


def joined(m, yes):
    n, F, H = family(m)
    r, G, L = example(2, yes)
    def move(w):
        return (w&3) | ((w>>2)<<n)
    def lift(rows):
        return [(move(s), move(v)) for s, v in rows]
    return n+r-2, F+lift(G), H+lift(L)


def reciprocal_blocks(m):
    H = []
    nb = 2*m
    for i, j in combinations(range(m), 2):
        for f, g in ((i, j), (j, i)):
            a, b = 1 << (2*f), 2 << (2*f)
            u, v = 1 << (2*g), 2 << (2*g)
            w = 1 << nb
            nb += 1
            H += pair(a, 1, u, w, 0)+pair(a, 0, w, v, 0)+pair(b, 1, u, v, 0)
    return nb, H


def conditional():
    a, b = 1, 2
    H=[]
    for j in range(2):
        x, y, u, v = [4 << (4*j+i) for i in range(4)]
        H += (pair(x, 1, a, b, 1) + pair(y, 0, a, b, 0)
              + pair(a, 1, x, y, 0) + pair(b, 1, x, y, 0)
              + pair(x, j, u, v, 0))
    return 10, H


def internal():
    # A retained singleton at a clean internal default is affordable
    # conditionally, even though its conclusion is not true in general.
    a, b, x, y, z, r, h, c, d, w, t = [1 << j for j in range(11)]
    G = (pair(x, 1, a, b, 1)+pair(y, 0, a, b, 0)+pair(a, 1, x, y, 0)+pair(b, 1, x, y, 0)
         +two_trees(h, a, b, c, d, b)+two_trees(h, y, z, w, t, 0)
         +pair(x, 1, y, r, 0)+pair(x, 1, r, z, 0))
    tail = pair(x, 0, y, z, 1)
    return 11, G+tail[1:], G+tail


DIGESTS = {
    (7, False): "b055f123583d1ef3eb0c9f15f54f7e42740c8f53a94c0e2adf9db24196036248",
    (7, True): "a345fd003a98e7a74aba9db0871c13e1abbd5493c5e74c09438bf7ad29609bb7",
    (8, False): "7e13153470a67f6ea3b8559c1011c27e84abde9e2ef9d6c745f2743bffbe1b31",
    (8, True): "e55766238efb4fe659e5bae29870f6332b642f4af58a1bb925884a829b2f3e66",
}


def physical(yes, n, toggle=False, original=False):
    if n == 7:
        _, F, H = small(yes)
    else:
        _, F, H = eight(3 if yes else -1)
    assert close(n, F)[0] == set(H) and minimum(n, F)[0] == 2
    if not original:
        F = reorder(n, F)
    if toggle:
        F = [(m, v ^ (m&1)) for m, v in F]
    N, rows, names = hidden(n, masks(n, F), 35901)
    record = sha256()
    for f in rows:
        record.update(f.to_bytes((N*N+N+8)//8, 'little'))
    log = []
    ans, w = public_word(N, rows, 2, log)
    valid = [u for u in range(1 << n) if all(u&m != v for m, v in F)]
    assert ans == ('YES' if yes else 'NO') and bool(valid) == yes
    recovered = None
    if w is not None:
        assert not values(rows, point(N, w))
        recovered = values(names[3:3+n], 2*w+1)
        assert recovered in valid
    chart = recover(N, rows)
    readings = list(presentations(chart))
    old = []
    for reading in readings:
        L = corner_list(reading)
        comparison = elim(n, gate_polys(n, L)) if links(n, L) is not None else ("SKIP",)
        old.append((earlier(n, L, 2)[0], split(n, L, 2)[0], attempt(n, L, 0)[0],
                    attempt(n, L, 2)[0], comparison))
    print("public", yes, n, N, len(rows), len(F), len(valid), old, log,
          "raw ElimLin", elim(N, rows), "old", recovered, "sha256", record.hexdigest())
    assert elim(N, rows) == ("OPEN", [], len(rows))
    assert bounded_word(chart, 8)[0] == interval(chart, 4).answer == "OPEN"
    if (n == 7 and not original) or (n == 8 and toggle):
        assert record.hexdigest() == DIGESTS[n, yes]
        assert len(readings) == 2
        assert all(r[:3] == ("OPEN",)*3 and r[3] == ans for r in old)
        assert all(r[-1][0] == ("NO" if n == 7 and not yes else "OPEN") for r in old)
        assert log[-1][1]["depth"] == 1 and log[-1][1]["nodes"] == 3
        assert recovered == ((23 if n == 7 else 24) if yes else None)


def comparisons():
    for n in (7, 8):
        for yes in (False, True):
            physical(yes, n, toggle=(n==8))
    physical(True, 7, original=True)
    physical(True, 8)


def inspect_node(n, system, blocks, labels, paid, E, depth, counts, clean, z):
    """Verify a complete binary progress tree on either answer."""
    E, choices = propagate(system, labels, E)
    if E is None:
        counts["contradictions"] += 1
        return
    splits, solution = obstruction(E, choices, blocks)
    if solution is not None:
        counts["solves"] += 1
        return
    assert depth > 0
    counts["pairs" if len(splits) == 4 else "double"] += 1
    if len(splits) == 4:
        # When z already gives both defaults in a clean component, the
        # replacement argument says these two local pins are compatible.
        a, b = splits[0] >> 1, splits[1] >> 1
        if labels[a] in clean:
            assert any(choices[i][int(bool(z & i))] for i in (a, b))
    f = next(v for v in splits if not paid.residue(v))
    assert E.residue(f) and E.residue(f ^ 1)
    for bit in (0, 1):
        inspect_node(n, system, blocks, labels, paid, include(E, [f ^ bit]),
                     depth-1, counts, clean, z)


def inspect_basis(n, F, H, k, deleted, z, counts):
    """Use the secret deletion *only* to audit the charge proof."""
    assert all((m & ~deleted & ~(v ^ z)).bit_count() <= 1 for m, v in F)
    system = links(n, H)
    blocks = parts(system)
    labels = {i: c for c in blocks for i in system if c & i}
    A = unsplit(n, system)
    dirty = []
    clean = []
    for c in blocks:
        assert (c & sum(system)).bit_count() <= 2
        if not c & deleted:
            clean.append(c)
            continue
        inside = c & deleted
        dirty += [1 << (j+1) for j in bits(c & sum(system))]
        dirty += [(inside & -inside) << 1 ^ (1 << (j+1)) for j in bits(inside)]
    base = Span(A.basis+[1])
    paid = Span(base.basis+dirty)
    assert len(paid.basis)-len(base.basis) <= 2*k
    for C in clean:
        assert all(not paid.residue(v & (C<<1)) for v in A.basis)
    for i, arms in system.items():
        C = labels[i]
        if C not in clean:
            continue
        sign = int(bool(i & z))
        conditional = Span(A.basis+[(i<<1)|sign])
        for f in arms[sign]:
            if (f>>1) & C:
                assert not conditional.residue(f)
                counts["internal"] += 1
            else:
                assert not paid.residue(f)
                counts["external"] += 1
    if A.residue(1):
        inspect_node(n, system, blocks, labels, paid, A, 2*k, counts, clean, z)


def trials():
    rng = Random(735199)
    counts = dict.fromkeys(("cases", "yes", "no", "loss", "pairs", "double",
                            "contradictions", "solves", "internal", "external"), 0)
    for n in range(4, 9):
        for _ in range(240):
            t = rng.randrange(1, n+1)
            # Endpoint components only refine this partition.
            block = {i: i//2 if i < t else rng.randrange((t+1)//2) for i in range(n)}
            sets = {}
            for i in range(t):
                for a, b in combinations(range(n), 2):
                    if i in (a, b) or block[a] != block[b] or rng.random() < .22:
                        continue
                    E = pair(1 << i, rng.randrange(2), 1 << a, 1 << b, rng.randrange(2))
                    sets[E[0][0]] = E
            H = [r for v in sets.values() for r in v]
            if close(n, H)[0] != set(H):
                continue
            F = H.copy()
            rng.shuffle(F)
            for j in reversed(range(len(F))):
                G = F[:j]+F[j+1:]
                if close(n, G)[0] == set(H):
                    F = G
            k, (deleted, z), _ = minimum(n, F)
            inspect_basis(n, F, H, k, deleted, z, counts)
            ans, w = decide(n, H, k)
            valid = [u for u in range(1 << n) if all(u&m != v for m, v in H)]
            assert (ans == "YES" and w in valid) if valid else ans == "NO"
            counts[ans.lower()] += 1
            counts["cases"] += 1
            counts["loss"] += lift_loss(n, links(n, H)) > 0
    print("independent secret-directed progress trees", counts)


def compare_arms():
    n, H = conditional()
    system = links(n, H)
    A = unsplit(n, system)
    assert close(n, H)[0] == set(H) and len(A.basis) == 2
    # A conditional test using the selector itself, even on remote
    # equations, gives real choices per group that cannot coexist.
    E, prices = propagate(system,{i: (1<<n)-1 for i in system}, A)
    pins = [(i<<1) | int(bool(p[0])) for i, p in prices.items() if any(p)]
    assert all(not all(v) for v in prices.values())
    assert all(include(E, [f for f in pins if (f>>1) & C]) is not None
               for C in parts(system))
    assert include(E, pins) is None
    t = {}
    assert decide(n, H, 2, t)[0] == "YES"
    print("incompatible block-local choices with cross-component pin", A.basis, pins, t)
    n, F, H = internal()
    assert close(n, F)[0] == set(H)
    assert all((m & ~67 & ~v).bit_count() <= 1 for m, v in F)
    t = dict.fromkeys(("contradictions", "solves", "double", "pairs", "internal", "external"), 0)
    inspect_basis(n, F, H, 3, 67, 0, t)
    assert t["internal"] > 0 and decide(n, H, 3)[0] == "YES"
    print("clean internal low link", n, len(F), len(H), t)


def growing():
    for m in (1, 2, 3, 7, 16):
        n, F, H = family(m)
        system = links(n, H)
        _, nodes = groups(n, system, unconditional(system))
        A = unsplit(n, system)
        M = Span(A.basis+[1])
        rank = len(Span(M.residue(s<<1) for _, s, p in nodes if p is None).basis)
        all_rank = len(Span(M.residue(s<<1) for _, s, p in nodes).basis)
        assert len(A.basis) == 2*m and rank == 1 and all_rank == m+1
        assert len(projections(A, parts(system))) == 1
        assert lift_loss(n, system) == m
        tr = {}
        assert decide(n, H, 2, tr)[0] == "YES"
        assert tr["depth"] == 1 and tr["nodes"] == 2
        print("one relation", m, n, rank, all_rank, tr)
        for yes in (False, True):
            n, F, H = joined(m, yes)
            center = (1<<(n-5)) | (1<<(n-2))
            assert all((s & ~3 & ~(v^center)).bit_count() <= 1 for s, v in F)
            if m <= 7:
                assert close(n, F)[0] == set(H)
            tr = {}
            ans, word = decide(n, H, 2, tr)
            assert ans == ("YES" if yes else "NO") and tr["depth"] == 1
            assert tr["nodes"] == (2 if yes else 3)
            if word is not None:
                assert all(word&s != v for s, v in F)
            rival = elim(n, gate_polys(n, H))
            assert rival[0] == earlier(n, H, 2)[0] == split(n, H, 2)[0] == "OPEN"
            print("joined", m, yes, n, len(H), len(F), tr, rival, attempt(n, H, 0)[0])
    for m in (2, 3, 4, 7, 10):
        n, H = reciprocal_blocks(m)
        sys = links(n, H)
        A = unsplit(n, sys)
        deleted = sum(1 << (2*j) for j in range(m))
        assert all((s & ~deleted & ~v).bit_count() <= 1 for s, v in H)
        if m <= 4:
            assert close(n, H)[0] == set(H)
        assert len(projections(A, parts(sys))) == len(A.basis) == m*(m-1)//2
        tr = {}
        assert decide(n, H, m, tr) == ("YES", 0)
        assert tr["depth"] < m
        print("prepayment", m, n, len(A.basis), tr)


if __name__ == "__main__":
    comparisons()
    compare_arms()
    growing()
    trials()
