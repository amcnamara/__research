"""Two bases with prime clauses and a quadratic gap in Horn deletion cost."""
from check_horn_deletions_that_change_under_identical_mixed_rows import close, minimum, old_test
from pricing_the_number_of_extra_horn_deletions_by_degree import neighbourhood


def test(d, s):
    n = 1+d*(3+3*s)
    stream = iter(1 << i for i in range(n))
    e = next(stream)
    F, G, H = [], [], []
    drop, center = 0, 0

    def pair(x, u, v, a, b, omit=""):
        for j, mask in enumerate((a, b)):
            row = x|u|v, sum(t for i, t in enumerate((x, u, v)) if mask >> i & 1)
            H.append(row)
            if j or omit != "F":
                F.append(row)
            if j or omit != "G":
                G.append(row)

    for _ in range(d):
        x, p, q = next(stream), next(stream), next(stream)
        pair(x, p, e, 1, 7)
        pair(x, q, e, 3, 5)
        center |= p
        for _ in range(s):
            y, z, a = next(stream), next(stream), next(stream)
            pair(x, p, y, 3, 5, "G")
            pair(x, q, z, 3, 5)
            pair(x, y, z, 1, 7, "F")
            pair(y, z, a, 5, 6)
            drop |= y
    assert close(n, F) == close(n, G) == (set(H), d*(4+7*s))
    deg = max(neighbourhood(F, 1 << i).bit_count()-1 for i in range(n))
    assert deg == max(3*d, 3+2*s)
    assert all((m & ~e & ~v).bit_count() <= 1 for m, v in F)
    assert all((m & ~drop & ~(center ^ v)).bit_count() <= 1 for m, v in H)
    assert not old_test(F, 0)
    if n <= 16:
        Z = [u for u in range(1 << n) if all(u & m != v for m, v in H)]
        assert len(Z) == 2*(4*6**s+1)**d
        for m, v in H:
            assert len({u & m for u in Z}) == 6
            assert all((v ^ w).bit_count() == 2 for r, w in H if r == m and w != v)
    assert [minimum(n, rows)[0] for rows in (F, G, H)] == [1, d*s, d*s]
    print("axes", d, "bundles", s, "n", n, "degree", deg, "rank", len(F), "costs", 1, d*s)


if __name__ == "__main__":
    for d, s in ((1, 1), (1, 2), (2, 1), (2, 2), (3, 3)):
        test(d, s)
