"""Independent checks for the public binary reader and the cost of a selector."""
from collections import Counter
from itertools import product
from random import Random

from a_center_in_a_signed_cross_of_solutions import center, source
from forced_public_choices_in_two_activation_halves import ternary
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity
from passive_histories_on_a_public_noise_verifier import parity_rows
from reading_a_surviving_bit_by_splitting_public_multiplication_maps import (
    read, solve, support)


def plane(k, checks, flips=0):
    """Word positions are x, y, all x_i y_j, then the private parity prefixes."""
    r = len(checks)
    last = k+r+k*r
    rows = []
    for j in range(r):
        y = k+j+1
        wire = [k+r+1+j*k+i for i in range(k)]
        for i, t in enumerate(wire, 1):
            rows.append((t, -i, -y))
            rows.extend(ternary((-t, i), last))
            rows.extend(ternary((-t, y), last))
        for h in checks:
            nodes = [wire[i] for i in support(h)]
            while len(nodes) > 3:
                last += 1
                rows.extend(parity_rows([nodes[0], nodes[1], last], last, 0))
                nodes = [last]+nodes[2:]
            rows.extend(parity_rows(nodes, last, 0))
    signed = {tuple(sorted((-v if (flips >> (abs(v)-1)) & 1 else v for v in row),
                           key=abs)) for row in rows}
    return last, sorted(signed)


def words(n, rows):
    return [x for x in range(1 << n) if all(
        any(((x >> (abs(j)-1)) & 1) == (j > 0) for j in row) for row in rows)]


def keep(ws, eqs):
    return [w for w in ws if all(parity((w << 1) & h) == h & 1 for h in eqs)]


def flag(answers):
    return "flex" if len(answers) == 2 else str(next(iter(answers), "dead"))


def physical(n, rows, hashes, ws, seed, omitted=None):
    p = HashBody(n, rows)
    rng = Random(seed)
    stats = Counter()
    for U in hashes:
        live = keep(ws, U)
        A = U + [rng.getrandbits(n+1) for _ in range(p.q-1-len(U))]
        h = rng.getrandbits(p.D)
        for z in range(2):
            hist = p.history(len(U), 4, A, h, z)
            arms = public_rows(p, None, hist)
            possible = {z ^ parity(h & p.field.tag(w, p.t)) for w in live}
            answer, x, rec = read(n, arms, coins=rng.getrandbits)
            assert set(rec.verified) <= set(live)
            if x is not None:
                assert x in live and answer in possible
                assert verify(p, hist, answer, arms[answer], p.complete(hist, answer, [x]))
                assert not verify(p, hist, answer ^ 1, arms[answer ^ 1],
                                  p.complete(hist, answer ^ 1, [x]))
                if omitted is not None and omitted not in live:
                    stats["center excluded"] += 1
            stats[flag(possible), "coin" if x is None else "word"] += 1
    try:
        read(n, (arms[0], arms[0]))
    except ValueError:
        pass
    else:
        raise AssertionError("duplicated trial accepted")
    print("joint signed", n, p.n, len(p.base), stats)
    return stats


def small():
    # All legal affine rows, including repeated rows and constants.
    count = Counter()
    for flip in (0, 5):
        for b, letter in product(range(2), range(3)):
            clauses = source(1, 1, flip, b, (letter,))
            W = words(4, clauses)
            assert len(W) == 4
            a = center(1, 1, flip, b ^ 1, (letter,))
            for rows in product(range(32), repeat=2):
                cs = set(keep(W, rows))
                r = solve(4, clauses, rows)
                # At full cap test a basic fact about the implementation. The
                # selector of a point need not have degree one at full cap.
                full = solve(4, clauses, rows, degree=4, selector=3)
                assert set(full.verified) == cs
                assert set(r.verified) <= cs
                if a in cs and any(v & 16 for v in rows):
                    assert a in r.verified
                    count["covered"] += 1
                count["all"] += 1
    print("all paired rows", count)
    clauses = source(1, 1, 5, 1, (2,))
    W = words(4, clauses)
    stats = physical(4, clauses, [[], [1], [16], [17], [0, 1]], W, 678)
    assert stats["0", "word"] and stats["1", "word"] and stats["dead", "coin"]
    none = sorted(set(clauses) | set(tuple(a*b for a, b in zip((1, 2, 3), signs))
                                    for signs in product((-1, 1), repeat=3)))
    assert physical(4, none, [[], [0], [1]], [], 679)["dead", "coin"] == 6


def crossings():
    # No caller tells the receiver which bit guards the binary part.
    for signs in (0, 37):
        n, k, f = 10, 2, 4
        letters = (1, 2)
        b = 9
        cs = source(f, k, signs, b, letters)
        W = words(n, cs)
        c = center(f, k, signs, b, letters)
        assert len(W) == 24
        pins = [(2 << (3*k+i)) | ((b >> i) & 1) for i in range(f)]
        single = [pins[0] ^ 1] + pins[1:]
        alt = [pins[0] ^ 4 ^ ((signs >> 1) & 1)] + pins[1:]
        assert keep(W, single) == [c ^ (1 << (3*k))]
        r = solve(n, cs, alt)
        assert len(keep(W, alt)) == 7 and c not in keep(W, alt)
        assert r.verified == tuple(keep(W, single))
        print("nonflat", signs, len(keep(W, alt)), r)
        stats = physical(n, cs, [single, alt], W, 81, c)
        assert stats["center excluded"] == 4
        assert stats["0", "word"] and stats["1", "word"] and stats["flex", "word"]


def dense():
    for flips in (0, 731):
        n, cs = plane(4, [15], flips)
        assert n == 10
        W = words(n, cs)
        assert len(W) == 24 and sum(1 for x in W if ((x ^ flips) >> 4) & 1) == 8
        # The y bit alone can identify the binary arm for one check.
        for h in set(range(n)) - {4}:
            for x in W:
                if not (x ^ flips) & 16:
                    assert any((w ^ flips) & 16 and not (w ^ x) & (1 << h) for w in W)
        single = [(2 << i) | ((flips ^ 1) >> i & 1) for i in range(4)]
        assert keep(W, single) == [flips ^ 1]
        stats = physical(n, cs, [single, [1]], W, 902)
        assert stats["0", "word"] and stats["1", "word"]
    n, rows = plane(6, [0b001111, 0b110011, 0b101010])
    pins = [(2 << i) | int(i == 0) for i in range(6)]
    pins[0] ^= 2 << 6
    r = solve(n, rows, pins)
    # y_0=1 admits all four combinations of the other two bits.
    # The fifth point, with y=0, is returned even though no literal on
    # that arm of the unpinned input excludes the other arm.
    assert n == 33 and r.verified == (1,)
    print("three checks", n, len(rows), r.profiles, r.dimensions[:12], r.verified)

    rng = Random(708)
    n, rows = plane(4, [15], 731)
    W = words(n, rows)
    counts = Counter()
    for _ in range(400):
        eqs = [rng.getrandbits(n+1) for _ in range(6)]
        live = keep(W, eqs)
        r = solve(n, rows, eqs)
        assert set(r.verified) <= set(live)
        if any(parity((w ^ 731) & 15) and not (w ^ 731) & 16 for w in live):
            colrank = len({tuple(parity((a << 1) & row) for row in eqs) for a in range(16)})
            if colrank == 16:
                counts["guaranteed"] += 1
                assert r.verified
        counts["width six"] += 1
        counts["nonempty"] += bool(live)
        counts["answered"] += bool(r.verified)
    print("random checks", counts)


if __name__ == "__main__":
    small()
    crossings()
    dense()
