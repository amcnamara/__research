"""A measured cap on the blow-up in the maximal signed list."""
from itertools import combinations
from random import Random

from check_horn_deletions_that_change_under_identical_mixed_rows import (
    close, minimum, old_test,
)
from horn_deletions_on_the_measured_cubic_span import deletions, horn_word
from recovering_the_activated_cubic_system_from_one_hidden_map import bits


def neighbourhood(rows, S):
    ans = S
    for edge, _ in rows:
        if edge & S:
            ans |= edge
    return ans


def cone(delta):
    # e and b, then (delta-1) axes with their private cliques.
    e, b = 1, 2
    F, H = set(), set()
    cover = e
    holes = [(e, b)]
    for j in range(delta-1):
        x = 1 << (2+j*(delta-1))
        leaves = [x << i for i in range(1, delta-1)]
        cover |= sum(leaves[1:])
        holes.append(leaves)
        for p, q in [(e, b)]+list(combinations(leaves, 2)):
            for c in (0, p, q, p|q):
                H.add((x|p|q, x|c))
                if p == e or c:
                    F.add((x|p|q, x|c))
    n = 2+(delta-1)**2
    assert max(neighbourhood(F, 1 << i).bit_count()-1 for i in range(n)) == delta
    assert neighbourhood(F, neighbourhood(F, e)) == (1 << n)-1
    assert old_test(F, e) and not old_test(F, 0)
    assert close(n, F)[0] == H
    # Lower certificate: these disjoint sets have every possible pair
    # of polarities on every distinct pair, so at most one can remain.
    used = 0
    for block in holes:
        mask = sum(block)
        assert not mask & used
        used |= mask
        assert (mask & ~cover).bit_count() == 1
        for p, q in combinations(block, 2):
            assert {v & (p|q) for m, v in H if m & p and m & q} == {0, p, q, p|q}
    need = used.bit_count()-len(holes)
    assert need == 1+(delta-1)*(delta-3) == cover.bit_count()
    assert old_test(H, cover)
    if delta <= 5:
        assert deletions(n, H, need-1) is None
        selected = deletions(n, H, need)
        assert selected and horn_word(H, *selected) is not None
    print("degree", delta, "bits", n, "clauses", len(F), len(H), "from one to", need)


def sampled():
    rng = Random(3665637)
    tests = increases = 0
    for n in range(3, 9):
        scopes = [sum(1 << i for i in t) for t in combinations(range(n), 3)]
        for _ in range(80):
            old = rng.getrandbits(n)
            dropped = 1 << rng.randrange(n)
            F = set()
            for _ in range(6*n):
                m = rng.choice(scopes)
                v = rng.getrandbits(n) & m
                if (m & ~dropped & ~(v ^ old)).bit_count() <= 1:
                    F.add((m, v))
            H, _ = close(n, F)
            near = neighbourhood(F, dropped)
            paid = neighbourhood(F, near)
            for m, v in H:
                if (m & ~(v ^ old)).bit_count() >= 2:
                    assert m & near and not m & ~paid
                assert (m & ~paid & ~(v ^ old)).bit_count() <= 1
            if n <= 6:
                increases += int(minimum(n, list(H))[0] > minimum(n, list(F))[0])
            tests += 1
    print("controlled enlargements", tests, "strict at small sizes", increases)


if __name__ == "__main__":
    sampled()
    for bound in (4, 5, 6, 9):
        cone(bound)
