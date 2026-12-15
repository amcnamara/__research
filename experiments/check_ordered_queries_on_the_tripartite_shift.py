"""Exact small common-law and printed offset checks on late histories."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import factorial, prod

import numpy as np

from addressing_two_signed_arms_of_the_tripartite_shift import Shift
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, slot


def score(z):
    return z*(z-3)**2 / 4


def checks():
    # m=2, q=m^12. The alternating sum over a face with one nonzero
    # target cannot vanish. At most seven of the eight equations can hold.
    s = Shift(2, 12, (0,)*7+(1,), 2)
    yes = ((0, 2), (0, 4), (0, 4091))
    no = ((1, 1),)*3
    extra = ((0, 2), (0, 0), (0, 4095))
    allzero = ((0, 0),)*3
    for x, count in [(yes, 2), (no, 0), (extra, 3), (allzero, 7)]:
        assert len(list(s.solutions(x))) == count
    assert all(0 <= score(Fraction(j, 2)) <= 1 for j in range(9))
    assert score(Fraction(3, 2)) == Fraction(27, 32)
    assert score(Fraction(64, 4)) == 676  # all-zero table at m=4
    totals = []
    for rival in (extra, allzero):
        inputs = ((yes, no), (no, yes), (no, no), (yes, rival))
        bodies = set()
        for i in range(4):
            h = s.history(i)
            trials = public_rows(s, inputs, h)
            bodies.add(trials[0][s.mark:])
            ans = Counter(b for b, _, _ in s.receive(trials, i))
            totals.append((ans[0], ans[1]))
        assert len(bodies) == 1
        assert len(next(iter(bodies))) == 1832
    assert totals == [(2, 0), (0, 2), (0, 0), (2, 3),
                      (2, 0), (0, 2), (0, 0), (2, 7)]
    print("public", s.n, len(s.banks), len(s.base), totals)

    # Change one private bit on arm one of history zero in a new file.
    edited = ((yes, no), (no, yes), (no, no), (yes, extra))
    changed = ((yes, ((0, 1), *no[1:])), *edited[1:])
    diff = s.active(edited) ^ s.active(changed)
    assert {s.banks[c] for c in diff} == {(0, 1, 0, 0, 0, t) for t in (0, 1)}
    pair = list(public_rows(s, edited, s.history(0)))
    trial = pair[0]
    loc = s.n+slot(s.n, next(c for c in diff if c in s.active(edited)))
    broken = tuple(row for row in trial[s.mark:] if row[0] != loc)
    for defects in [(trial[:s.mark]+broken, pair[1]),
                    tuple(side[:s.mark]+broken for side in pair)]:
        try:
            s.decode_at(defects, 0)
        except ValueError:
            continue
        raise AssertionError("broken complementary exclusions accepted")

    # All 64 opposite pairs, reading the unknowns from actual ternary positions.
    def encode(u, v):
        return ((16*u, 2+16*u), (48-16*v, 52-16*v), (4048, 4043))

    on = [(u, u) for u in range(4)]
    off = [(u, u ^ v) for u in range(4) for v in (1, 2)]
    correct = list(product(on, off)) + list(product(off, on))
    raw = []
    for j, pair in enumerate(correct):
        rows = tuple(encode(*z) for z in pair)
        trials = public_rows(s, (rows,)*4, s.history(0))
        ans = list(s.receive(trials, 0))
        assert [b for b, _, _ in ans] == [j//32]*2
        offsets = {i: t for i, t, _ in trials[1][s.mark:]}
        digits = {}
        for c, (i, b, part, index, digit, t) in s.banks.items():
            if i == t == 0:
                # Excluding guessed zero means input one, hence activation one.
                value = 1-offsets.get(s.n+slot(s.n, c), 1)
                digits[b, part, index, digit] = value
                assert value == rows[b][part][index] >> digit & 1
        raw.append(digits)
    print("layout signs", len(raw), "logical words", 2*len(raw))
    return on, off, raw


def adversary(on, off, raw):
    def dist(x, y):
        return sum((i ^ j).bit_count() for i, j in zip(x, y, strict=True))
    g = np.array([[8 if dist(a, b) == 1 else -1 for b in off] for a in on])
    # Explicit eigenbases. Verify every squared singular value as an integer.
    signs = np.array([[(-1)**(x & i).bit_count() for x in range(4)]
                      for i in range(4)])
    assert np.array_equal(signs @ signs.T, 4*np.eye(4, dtype=np.int64))
    def eig(a):
        gram = signs @ a @ a.T @ signs.T
        assert np.array_equal(gram, np.diag(np.diag(gram)))
        assert not np.any(np.diag(gram) % 4)
        return sorted(np.diag(gram)//4)
    assert eig(g) == [0, 324, 324, 392]
    single = []
    for d in raw[0]:
        b = d[0]
        yes = [raw[i*8][d] if b == 0 else raw[32+i][d] for i in range(4)]
        no = [raw[32+4*j][d] if b == 0 else raw[j][d] for j in range(8)]
        filtered = g*(np.array(yes)[:, None] != np.array(no)[None, :])
        single.append(max(eig(filtered)))
    assert set(single) == {0, 81}
    a = np.kron(g, g.T)
    zero = np.zeros_like(a)
    gamma = np.block([[zero, a], [a.T, zero]])
    labels = np.repeat([1, -1], 32)
    assert np.all(gamma.sum(axis=1) == 392)
    assert np.all(gamma @ labels == -392*labels)
    print("single", Counter(map(int, single)), "negative entries", (gamma < 0).sum())
    return gamma, labels


def commuted(gamma, labels, raw):
    """All six choices of two slots out of four, using exact integers.

    Unnormalized channel rotations have norm 5. Gamma has norm 392.
    The two coherent addresses at a query are in DISTANT histories.
    """
    basis = np.ones((2, 64, 64), dtype=np.int64)
    basis[0] *= 3
    basis[1] *= 4
    final = basis * labels[:, None] * labels[None, :]
    gate = np.array([[3, 4], [4, -3]], dtype=np.int64)
    choices = np.array([[(-1)**x[0, i, 0, 4] for x in raw] for i in (0, 1)])
    assert np.array_equal(choices[0]*choices[1] @ labels, -32)
    phases = []
    for j in range(4):
        p = np.empty_like(basis)
        p[0] = choices[j % 2, :, None]
        p[1] = choices[j//2, None, :]
        phases.append(p)

    def act(x, axis):
        return gamma @ x if axis == 0 else x @ gamma

    def run(hit, signs, mixed=False):
        state = basis
        for j, phase in enumerate(phases):
            if j in hit:
                # Signs weight which commutator acts on this query.
                u = np.empty_like(state)
                for axis in (0, 1):
                    mask = phase[axis]
                    step = act(state[axis]*mask, axis)-mask*act(state[axis], axis)
                    if mixed:
                        cross = act(state[axis], 1-axis)
                        test = act(cross*mask, axis)-mask*act(cross, axis)
                        assert np.array_equal(act(step, 1-axis), test)
                    u[axis] = step * signs[axis]
                state = u
            else:
                state = state*phase
            state = (gate @ state.reshape(2, -1)).reshape(2, 64, 64)
        return int((final*state).sum())

    direct = run((), (0, 0))
    pieces = []
    for hit in combinations(range(4), 2):
        value = sum(a*b*run(hit, (a, b), mixed=True)
                    for a, b in product((-1, 1), repeat=2))
        assert value % 4 == 0
        pieces.append(value//4)
    assert direct and sum(pieces) == direct*(2*392)**2
    denominator = 25 * 64**2 * 5**4
    assert all(abs(term) <= denominator * 4*81*392 for term in pieces)
    print("commuted", Fraction(direct, denominator), pieces)


def bijections():
    checks = 0
    for k in range(1, 6):
        signs = list(product((-1, 1), repeat=k))
        kept = 0
        for choices in product(range(k), repeat=k):
            weight = sum(prod(e)*prod(e[i] for i in choices) for e in signs)
            assert weight == 2**k*int(len(set(choices)) == k)
            kept += weight != 0
            checks += 1
        assert kept == factorial(k)
    print("assignment masks", checks)


if __name__ == "__main__":
    on, off, raw = checks()
    gamma, labels = adversary(on, off, raw)
    commuted(gamma, labels, raw)
    bijections()
