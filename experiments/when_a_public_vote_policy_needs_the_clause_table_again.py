"""Can a list of policies using the entire history of votes always succeed?

The public preprocessor may inspect the complete verifier before choosing
the policy. A separate control computes the answer directly at each prefix.
The checked lower bound concerns the former composition only.
"""
from collections import Counter
from itertools import product
from types import SimpleNamespace

from reading_a_forced_mask_by_searching_the_public_hash_bucket import parse
from two_public_switches_on_one_moved_matching import (
    HashBody, public_rows, read_source, solutions, verify,
)


def robust_maps():
    """All 2^16 Boolean maps on four votes, tolerance one, p = 1/4."""
    support = tuple(tuple((v & s).bit_count() for s in range(16)) for v in range(16))
    counts = Counter()
    for f in range(1 << 16):
        good = [s for s in range(16)
                if all(support[v if f >> v & 1 else 15 ^ v][s] > 1
                       for v in range(16))]
        assert all((u & v).bit_count() >= 3 for u, v in product(good, repeat=2))
        mass = sum(3**(4-s.bit_count()) for s in good)
        assert 27*mass <= 4**4
        counts[mass] += 1
    assert max(counts) == 4
    print('p=1/4 robust family mass over 256, frequencies', sorted(counts.items()))


MASK = (1 << 16)-1


def rotate(v, shift):
    return ((v << shift) | (v >> (16-shift))) & MASK


def stage_one(shift, root):
    return rotate(0xFF00 | (1 << root), shift)


def orientation(v, b):
    return v ^ (MASK if b else 0)


def votes(shift, a, b, prefix):
    """At a live prefix the root is flexible. All four successors are forced."""
    if not prefix:
        return rotate(0xAAAA, shift)
    h = prefix[0]
    if len(prefix) == 1:
        return orientation(stage_one(shift, h), h ^ a)
    if len(prefix) == 2 and prefix[1] == h ^ a:
        return orientation(rotate(0xF0 | (1 << (2+h)), shift), h ^ b)
    return 0


def intended(v, core):
    """Return each branch with more than one supporter in the core."""
    return {b for b in (0, 1) if (core & orientation(v, 1-b)).bit_count() > 1}


def dissent(v, h):
    """The designated exceptional policy is unique for every current vote."""
    a = orientation(v, int(v.bit_count() < 8))
    matches = [s for s in range(16) if stage_one(s, h) == a]
    assert len(matches) <= 1
    return (0, matches[0]) if matches else (1+(v & 15), 0)


def choose(policy, seen, v):
    """Predictions have only the current votes, past votes and policy index."""
    h, key = policy
    if not seen:
        return h
    if len(seen) == 1:
        special, _ = dissent(v, h)
        return int(v.bit_count() > 8) ^ (key == special)
    _, shift = dissent(seen[-1], h)
    return int((v & rotate(0xFF, shift)).bit_count() > 4)


def source(shift, a, b):
    # The path uses names 1,2,3. All six table parameters are literal units
    # on names 4..9 with both signs of names 2,3 as padding. Using 1,2
    # would share a scope with the first XOR and duplicate some active rows.
    rows = []
    for i, bit in enumerate([*((shift >> i) & 1 for i in range(4)), a, b], 4):
        for s, t in product((-1, 1), repeat=2):
            rows.append((2*s, 3*t, i if bit else -i))
    for k, flag in ((2, 8), (3, 9)):
        for u, v, w in product(range(2), repeat=3):
            if u ^ v ^ w:
                rows.append((-1 if u else 1, -k if v else k, -flag if w else flag))
    return sorted(rows)


def path(x, length):
    return tuple((x >> j) & 1 for j in range(length))


def check(shift, a, b):
    cnf = source(shift, a, b)
    words = set(solutions(cnf, 9))
    assert len(words) == 2
    parent, core = rotate(0xFF, shift), rotate(0xF, shift)
    live = {path(w, j) for w in words for j in range(3)}
    wrong = {}
    for p in live:
        legal = {path(x, len(p)+1)[-1] for x in words if path(x, len(p)) == p}
        v = votes(shift, a, b, p)
        assert legal == intended(v, core)
        if not p:
            assert len(legal) == 2
            continue
        y, = legal
        if len(p) == 1:
            assert legal == intended(v, parent)
        else:
            # Before the second restriction the two sons are both live.
            assert intended(v, parent) == {0, 1}
        wrong[p] = y, orientation(v, y)
        assert (wrong[p][1] & core).bit_count() == 1
    assert len(wrong) == 4
    assert sum(e & core for _, e in wrong.values()) == core
    # Deleting any one forced row loses a voter, and all four suffice.
    for i in range(16):
        by_truth = [{y ^ ((e >> i) & 1) for y, e in wrong.values() if y == z}
                    for z in (0, 1)]
        assert by_truth[0] & by_truth[1]
    # Both balanced splitting and a majority that leaves a dissenter occur.
    losses = Counter()
    for policy in product(range(2), range(17)):
        p, seen = (), []
        while p in live:
            v = votes(shift, a, b, p)
            p += choose(policy, seen, v),
            seen.append(v)
        assert not any(path(w, len(p)) == p for w in words)
        losses[p[0], len(p)] += 1
    assert losses == {(0, 2): 16, (1, 2): 16, (0, 3): 1, (1, 3): 1}
    return cnf, words, live


def physical(shift, a, b):
    cnf, words, live = check(shift, a, b)
    body = HashBody(9, cnf)
    template = SimpleNamespace(**{k: getattr(body, k) for k in
                                ('mark', 'n', 'names', 'old', 'prefix', 'D',
                                 'start', 'width_bits')}, source=())
    tested = 0
    for p, flip in product(sorted(live), (0, 1)):
        rows = [(2 << j) ^ c for j, c in enumerate(p)]
        marker = 2 << len(p)
        history = body.history(len(p), 4, rows + [0]*(body.q-1-len(p)), marker, flip)
        arms = public_rows(body, None, history)
        _, equations, h, mask = parse(template, arms)
        assert list(equations) == rows and h == history and mask == marker
        actual = sorted(read_source(template, arms[1]))
        assert actual == cnf
        # Acquire all six parameters from the public units. Their positions
        # are fixed, including the padding signs. No path witness is given.
        table = [next(r[2] > 0 for r in actual if abs(r[2]) == k
                      and (abs(r[0]), abs(r[1])) == (2, 3)) for k in range(4, 10)]
        s = sum(bit << j for j, bit in enumerate(table[:4]))
        aa, bb = table[4:]
        v = votes(s, aa, bb, tuple(i & 1 for i in equations))
        direct = intended(v, rotate(15, s))
        # Direct threshold reading from the clauses always selects a real bit.
        assert direct == {path(x, len(p)+1)[-1] for x in words if path(x, len(p)) == p}
        h0 = p[0] if p else 0
        word = (h0 | ((h0 ^ aa) << 1) | ((h0 ^ bb) << 2) |
                (s << 3) | (aa << 7) | (bb << 8))
        assert word in words and path(word, len(p)) == p
        y = path(word, len(p)+1)[-1]
        assert y in direct
        for label, arm in enumerate(arms):
            assert verify(body, h, label, arm, body.complete(h, label, [word])) == (
                label == (y ^ flip))
            tested += 1
    print('full verifier', shift, a, b, 'source', len(cnf), 'lifted names', body.n,
          'active clauses', len(body.base), 'named trials', tested)


if __name__ == '__main__':
    robust_maps()
    for parameters in product(range(16), range(2), range(2)):
        check(*parameters)
    print('64 visible tables, 34 history policies, 2176 failures and 256 forced rows')
    physical(0, 0, 1)
    physical(11, 1, 0)
