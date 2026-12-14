"""Reverse the public fold order on both original signs and lift all terminal words.

Run with NumPy and NetworkX. Shortened paired checks use 3,144,952 rows.
"""
from unittest.mock import patch
import choosing_an_affine_retraction_of_mixed_public_equations as public_reader
from check_all_affine_moves_against_the_public_directions import answers, low, restrict, linear_chart, public
import numpy as np
from itertools import product
from check_both_verified_words_at_one_more_wrong_prism_chain import checked_pair, dense_word, packet
from returning_one_public_word_after_retracting_dependent_products import system
from growing_product_conditions_with_a_hidden_free_choice import encode
from choosing_an_affine_retraction_of_mixed_public_equations import acquire
from compressed_public_address_on_a_verified_sat_assignment import Field, Selector


def checked_payload(word, rows, forced):
    s = Selector(word, rows, forced)
    n = len(word)
    assignment = dict(enumerate((word[i] for i in sorted(word)), s.prefix_sites+1))
    rename = {old: j for j, old in enumerate(sorted(word), s.prefix_sites+1)}
    fixed = s.prefix_sites+n+1
    assignment.update({1: 0, fixed: forced, fixed+1: 0, fixed+2: 0})
    extra = [(fixed if forced else -fixed, i*(fixed+1), j*(fixed+2))
             for i, j in product((1, -1), repeat=2)]
    signed = [tuple(rename[abs(x)]*(1 if x > 0 else -1) for x in row) for row in rows]+extra

    def check_record(row, k):
        names = sorted(map(abs, row))
        hit = [w for w in product(range(2), repeat=3) if any(w[i] == (j in row)
                                                             for i, j in enumerate(names))]
        bits = s.records[7*k:7*k+7]
        assert len(hit) == 7 and sum(bits) == 1
        assert hit[bits.index(1)] == tuple(assignment[j] for j in names)
    for i, (a, b, c) in enumerate(signed):
        j = fixed+3+i
        assignment[j] = int(assignment[abs(a)] != (a > 0))
        check_record((1, a, j), 2*i)
        check_record((-j, b, c), 2*i+1)
    assert len(s.records) == 14*len(signed)
    assert len(s.variables) == 2*(s.sites-s.prefix_sites)
    for j, bit in enumerate(s.variables):
        assert bit == int(assignment[s.prefix_sites+1+j//2] == j % 2)
    assert s.variables[2*n+1] == forced
    return s


def field_probe(s, field):
    q = field.q
    assert (s.m, s.d, s.Q) == (649, 20, q)

    def power(t, k):
        x = 1
        while k:
            if k & 1:
                x = field.mul(x, t)
            t = field.mul(t, t)
            k >>= 1
        return x

    def prefix(step, n):
        r = power(2, step)
        assert r != 1
        return field.mul(1 ^ power(r, n), power(1 ^ r, q-2))
    # Evaluate directly from coefficient positions and geometric prefix sums.
    total = prefix(2, s.prefix_sites)
    base = power(2, 2*s.prefix_sites)
    for bit in s.variables:
        if bit:
            total ^= base
        base = field.mul(2, base)
    total ^= field.mul(base, prefix(7, s.prefix_rows))
    base = field.mul(base, power(2, 7*s.prefix_rows))
    for bit in s.records:
        if bit:
            total ^= base
        base = field.mul(2, base)
    assert total and total == s.evaluate(field, 2)
    # Front factors all one because the very first coefficient is one.
    start = [0, 1]*19+[2]
    h = total & -total
    # Consecutive binary pairs (a,b) rotate to (b,a+b).

    def rot(x):
        lo = ((1 << 38)-1)//3
        return ((x >> 1) & lo) | (((x << 1) ^ x) & (lo << 1))
    h = min(h, rot(h), rot(rot(h)))
    val = tuple((total & j).bit_count() % 2 for j in (h, rot(h), rot(rot(h))))
    assert sum(val) == 2
    a, b, c = val
    assert s.address_rows(field, start, [0]*39, 0, h) == (val, (a, b), (b ^ c, a ^ c))
    return total, val


def abbreviated(forced, fixture):
    from verifying_a_public_pair_without_a_supplied_lift import split
    codec, reader, model, rows = fixture
    t = 2+forced
    encoded = codec.encode(codec.outer.words[3*forced, t])
    lift = bytes(dense_word(model, encoded))
    left = split(model, {i for i, x in enumerate(encoded) if x})
    right = bytes(a ^ b for a, b in zip(lift, left, strict=True))
    assert max(sum(left), sum(right)) <= model.t
    # Evaluate every syndrome by XOR of the numbered indices.

    def at(word):
        u, v, w = rows.T
        a = np.frombuffer(word, dtype=np.uint8)
        return a[u] ^ a[v] ^ a[w]
    sigma = at(lift)
    s = at(left)
    assert np.array_equal(at(right), s ^ sigma)
    ok, l, r, paid = checked_pair(model, reader, rows, sigma, s)
    assert ok and l[0] ^ r[0] == forced
    return sum(left), sum(right), paid


def descend(n, F):
    lifts = []
    counts = []
    while n > 8:
        R = low(n, F)
        pubs = list(public(n, R))
        counts.append(len(pubs))
        assert len(pubs)
        v, h = pubs[-1]
        G = {1 << i for i in range(n) if h >> i & 1} ^ ({0} if h >> n else set())
        n, F, restore = restrict(n, R, [G])
        lifts.append(restore)
    Y = answers(n, F)
    assert len(Y) == 120
    assert counts == [12, 11, 10, 9, 8, 8, 6, 5, 5, 4, 2, 1]
    print("available", counts, len(Y), flush=True)
    result = []
    for x in Y:
        for lift in reversed(lifts):
            x = lift(x)
        result.append(x)
    return result


def raw_case(sign):
    n, F = system(8)
    raw, mark = encode(n, linear_chart(n, F, 37), sign, 37, preserve=True)
    k, E, expand, gates, free = acquire(raw)
    assert k == n == 20 and not free
    words = []
    for x in descend(k, E):
        a = expand(x)
        assert set(a) == {abs(t) for c in raw for t in c} and all(
            any(a[abs(t)] == int(t > 0) for t in c) for c in raw)
        words.append(a)
    print(sign, len(raw), len(words[0]), sum(w[mark] for w in words))
    assert (len(raw), len(words[0]), mark) == (5701, 1480, 931)
    assert sum(w[mark] for w in words) == 64-8*sign
    original = public_reader.candidates

    def backwards(k, rows):
        return reversed(list(original(k, rows)))
    with patch.object(public_reader, "candidates", backwards):
        status, w, trace = public_reader.read(raw)
        assert status == "verified" and w in words
        assert len(trace) == 13 and trace[-1] == ("terminal", 8, 1)
        # Mixed old rows force each old coordinate to zero, incompatible
        # with the equation whose sum of pair products must be one.
        Q = {0, 3, 12, 48, 192}
        extra = F+[Q ^ {1 << i} for i in range(8)]
        bad, _ = encode(n, linear_chart(n, extra, 37), sign, 37, preserve=True)
        assert len(bad) == 8709 and public_reader.read(bad) == ("empty", None, [("contradiction", 20)])
    print("reversed API", sign, w[mark], "NO", len(bad), trace[0], flush=True)
    return raw, mark, (w, next(x for x in words if x[mark] != w[mark]))


def signs():
    field = Field(1 << 38)
    measured = set()
    for sign in (0, 1):
        rows, mark, words = raw_case(sign)
        for x in words:
            for forced in (0, 1):
                s = checked_payload(x, rows, forced)
                print("mark and input", x[mark], forced, field_probe(s, field), flush=True)
                measured.add(s.variables[2*len(x)+1])
    assert measured == {0, 1}
    tiny = packet()
    for f in sorted(measured):
        print("literal shorter", f, abbreviated(f, tiny), flush=True)


if __name__ == "__main__":
    signs()
