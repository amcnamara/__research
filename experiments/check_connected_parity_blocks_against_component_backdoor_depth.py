"""Make every two untouched q-Horn obstructions lie in one component."""
from itertools import combinations, product

from check_two_shared_selector_sites_at_a_hidden_horn_budget import obstruction, pair
from check_horn_deletions_that_change_under_identical_mixed_rows import close
from affine_projections_before_selecting_hidden_parity_defaults import decide, parts, links
from check_hidden_parity_defaults_without_the_rank_loss import earlier, attempt, eight, elim, gate_polys


def crossing(m, yes):
    n, F, H = obstruction(m)
    a, b, x, u, w, t = 1, 2, 4, 16, 1<<n, 2<<n
    extra = (pair(a, 0, b, w, 1)+pair(u, 1, a, t, 0)+pair(x, 1, a, w, 1)
             +pair(x, 1, a, t, 0)+pair(b, 0, w, t, 0)+pair(w, 1, a, t, int(yes)))
    for i in range(m):
        for j in range(m):
            if i != j:
                extra += pair(u<<(4*i), 1, x<<(4*j), (2*x)<<(4*j), 0)
    return n+2, F+extra, H+extra


def four(j):
    return 60 << (4*j)


def private_obstruction(H, j):
    group = four(j)
    private = [(s, v) for s, v in H if s & group == s]
    assert len(private) == 8
    sites = [2+4*j+t for t in range(4)]
    for vector in product(range(3), repeat=4):
        weights = dict(zip(sites, vector))
        assert any(sum((2-weights[i] if v & (1 << i) else weights[i])
                       for i in sites if s & (1 << i)) > 2 for s, v in private)


def compare(m, yes):
    n, F, H = crossing(m, yes)
    assert all((s & ~3 & ~v).bit_count() <= 1 for s, v in F)
    assert len(H)-len(F) == m
    sys = links(n, H)
    assert max((p & sum(sys)).bit_count() for p in parts(sys)) == 3
    for j in range(m):
        private_obstruction(H, j)
    # Each connector stays literally present if neither quadruple is touched.
    for i, j in combinations(range(m), 2):
        assert any(s & four(i) and s & four(j) and not s & ~(four(i) | four(j))
                   for s, v in H)
    if m <= 7:
        assert close(n, F)[0] == set(H)
    if m == 1:
        _, base, _ = eight(-1)
        assert set(F) == ({r for r in base if r[0] != 97} | set(pair(64, 1, 1, 128, int(yes))))
        assert [x for x in range(256) if all(x & s != v for s, v in F)] == ([224] if yes else [])
    # The affirmative assignment extends simultaneously to all parts.
    explicit = (3 << (n-2)) | sum(32 << (4*j) for j in range(m))
    assert all(explicit & s != v for s, v in F) == yes
    assert earlier(n, H, 2)[0] == decide(n, H, 2)[0] == "OPEN"
    rest = elim(n, gate_polys(n, H))
    assert rest[0] == "OPEN"
    baseline = attempt(n, H, 0)[0]
    assert baseline == ("YES" if yes else "OPEN")
    log = {}
    answer, word = decide(n, H, 2, log, max_selectors=3)
    assert answer == ("YES" if yes else "NO")
    assert word == (explicit if yes else None)
    assert log["depth"] == 1 and log["nodes"] == (2 if yes else 3)
    print("connected", m, n, len(F), len(H), answer, baseline, rest, log["nodes"])


if __name__ == "__main__":
    n, F, _ = obstruction(1)
    assert {(w & 3) for w in range(1 << n) if all(w & s != v for s, v in F)} == {0, 1, 2}
    for count in (1, 2, 3, 7, 12):
        for sign in (False, True):
            compare(count, sign)
