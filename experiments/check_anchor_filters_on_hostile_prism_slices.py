"""A second consistency filter for the protected regular decoder.

Two nested uses of an affine schedule followed by one simultaneous degree
test. Finite controls use all binary forms on four coordinates. They do
not run the large-field polynomial interpolation step.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product

from decode_a_received_marked_regular_syndrome import MiniDecoder

N = 16
S = range(N)
FORM = tuple(sum(((j & b).bit_count() % 2) << j for j in S) for b in S)
D = F(499, 1000)
INNER = F(37, 200)
OUTER = F(17, 128)
ROW = 1-INNER/F(2, 5), 1-D, 26
SLICE = 1-OUTER/INNER, 1-3*D/2, 1


def steps(params):
    a, b, k = params
    gap = a-b
    r = int((k-gap)*(1-gap)//(gap*gap))+1
    assert k*(1-gap)/(1+(r-1)*gap) < gap <= k*(1-gap)/(1+(r-2)*gap)
    t = next(t for t in range(200) if k*(b/a)**t < gap)
    return r, t


def constants():
    assert 2*INNER < 3*D**2/2 and 2*OUTER < 9*D**3/4
    assert 2*D // (F(1, 25)-(1-2*D)) == 26
    assert steps(ROW) == (18778, 94) and steps(SLICE) == (1004, 31)
    assert ROW[0] > F(53, 100) > F(502+10, 1000) > ROW[1]
    assert SLICE[0] > F(28, 100) > F(252+10, 1000) > SLICE[1]
    print("pairwise and independent anchor counts", steps(ROW), steps(SLICE))


def gf(a, b):
    """The schedule field of order 16, modulus X^4+X+1."""
    c = 0
    for _ in range(4):
        if b & 1:
            c ^= a
        a = (a << 1) ^ (19 if a & 8 else 0)
        b >>= 1
    return c


SCHEDULES = tuple(tuple(gf(m, i) ^ c for i in S) for m, c in product(S, S))


def affine_test():
    assert sum(len(set(s)) == 1 for s in SCHEDULES) == N
    assert sum(len(set(s)) == N for s in SCHEDULES) == N*(N-1)
    for i in S:
        for j in range(i):
            assert len({(s[i], s[j]) for s in SCHEDULES}) == N*N


def cell(word, j, stride):
    return (word >> (stride*j)) & ((1 << stride)-1)


def agrees(a, b, stride):
    return cell(a[1], b[0], stride) == cell(b[1], a[0], stride)


def branch(lists, anchors, stride, alpha):
    # A trial has no knowledge of which of its input list entries are true.
    rows = [(i, w) for i, choices in enumerate(lists) for w in choices
            if all(agrees((i, w), other, stride) for other in anchors)]
    # Count entries, not positions. Wrong survivors, including simultaneous
    # alternatives at one position, are charged in full.
    keep = tuple(a for a in rows if sum(agrees(a, b, stride) for b in rows) >= alpha*N)
    if len(keep) < alpha*N or len(set(i for i, _ in keep)) != len(keep):
        return None
    return keep


def blind(lists, stride, alpha, certify, depth):
    # A single permutation suffices if we have to query every position.
    calls = Counter()
    for t in range(depth+1):
        for schedule in sorted(set(s[:t] for s in SCHEDULES)):
            slots = ([None] + [(i, w) for w in lists[i]] for i in schedule)
            for guess in product(*slots):
                calls["trials"] += 1
                out = branch(lists, [a for a in guess if a is not None], stride, alpha)
                if out:
                    calls["hypotheses"] += 1
                    decoded = certify(out)
                    if decoded is not None:
                        return decoded, t, calls
    raise AssertionError("no certified output in tested prefix")


def checked_schedule(lists, true, stride, params):
    # Diagnostic oracle only. Count every wrong entry for every slope,
    # including the 16 constant schedules and absent true items.
    alpha, beta, k = params
    good = tuple((i, w) for i, w in enumerate(true) if w in lists[i])
    assert len(good) >= alpha*N and max(map(len, lists)) <= k
    assert all(agrees(a, b, stride) for a in good for b in good)
    false = [(i, w) for i, choices in enumerate(lists) for w in choices if w != true[i]]
    bad = [frozenset(a[0] for a in good if not agrees(c, a, stride)) for c in false]
    assert all(len(good)-len(d) <= beta*N for d in bad)
    for t in (1, 2, 5, 8, N):
        totals = [0]*len(SCHEDULES)
        for d in bad:
            misses = 0
            for i, s in enumerate(SCHEDULES):
                if d.isdisjoint(s[:t]):
                    totals[i] += 1
                    misses += 1
            assert misses*(N+(t-1)*len(d)) <= N*N*(N-len(d))
        if t == N:
            assert min(totals) == 0
            schedule = set(SCHEDULES[totals.index(0)])
            guess = [(i, w) for i, w in good if i in schedule]
            assert branch(lists, guess, stride, alpha) == good
    return len(good), len(false)


def matrices():
    """All binary symmetric 4-by-4 matrices in V_x. No parent solver."""
    pairs = tuple(combinations_with_replacement(range(4), 2))
    space = [[] for _ in S]
    for bits in range(1 << len(pairs)):
        rows = [0]*4
        for p, (a, b) in enumerate(pairs):
            if bits >> p & 1:
                rows[a] |= 1 << b
                rows[b] |= 1 << a
        diag = sum((v & 1 << b) for b, v in enumerate(rows))
        mul = [sum(((x & v).bit_count() % 2) << j for j, v in enumerate(rows))
               for x in S]
        word = sum(FORM[p] << (j*N) for j, p in enumerate(mul))
        for x in S:
            if mul[x] == diag and not ((x & diag).bit_count() % 2):
                space[x].append(word)
    return space


def cubic_basis_word():
    """Sum the first two pure cubes and the cube of their sum."""
    def row(x, y):
        bits = 0
        for i in (1, 2, 3):
            if (x & i).bit_count() % 2 and (y & i).bit_count() % 2:
                bits ^= FORM[i]
        return bits

    return tuple(sum(row(x, y) << (N*y) for y in S) for x in S)


def observations(space, original, decoder):
    # Check the actual transposed comparisons to every true position of a
    # nonzero tensor. Even at x=0 there are false matrices in V_x.
    agreements = Counter()
    for x in S:
        assert original[x] in space[x]
        for w in space[x]:
            assert decoder.matrix(x, w) == w
            if w == original[x]:
                continue
            accepted = sum(agrees((x, w), z, N) for z in enumerate(original))
            assert accepted <= N//4
            agreements[accepted] += 1
    assert any(space[0]) and not original[0]
    # Bad rank-one matrix at x=1. It satisfies A x=diag A, but x^T A x=1.
    outer = sum((FORM[1] if i % 2 else 0) << (N*i) for i in S)
    assert outer not in space[1] and outer.bit_count() == 64
    assert sum(cell(outer, i, N) == 0 for i in S) == 8
    assert decoder.matrix(1, outer) is None
    print("wrong compatible slice agreements, rank-one control", dict(agreements), 8)


def support(word, size):
    assert word.bit_count() >= size
    return sum(1 << j for j in [j for j in range(word.bit_length()) if word >> j & 1][:size])


def row_control(space, decoder):
    x = 0
    answer = next(w for w in space[x] if w.bit_count() == 96)
    receive = answer
    for j in range(6):
        receive ^= support(FORM[1], 7) << (j*N)
    receive ^= support(FORM[3], 5) << (7*N)
    assert (receive ^ answer).bit_count() == 47
    true = tuple(cell(answer, j, N) for j in S)
    lists = tuple(tuple(w for w in FORM if 5*(w ^ cell(receive, j, N)).bit_count() <= 2*N)
                  for j in S)
    assert decoder.matrix(x, receive) == answer
    report = checked_schedule(lists, true, 1, ROW)
    assert report[0] == 10 and report[1] >= 7
    def check(items):
        for w in space[x]:
            if all(cell(w, j, N) == r for j, r in items) and 200*(w ^ receive).bit_count() <= 37*N*N:
                return w
    result, t, calls = blind(lists, 1, ROW[0], check, 3)
    assert result == answer
    print("x=0, listed true and false rows, depth, work", report, t, dict(calls))


def tensor_control(space, original, decoder):
    tensor = sum(w << (N*N*j) for j, w in enumerate(original))
    assert tensor.bit_count() == 1152
    active = [i for i in S if original[i]]
    zero_bad = next(w for w in space[0] if w.bit_count() == 96)
    lookup = [zero_bad, *original[1:]]
    # Independent exhaustive description of the 1,024 kernels. Build a
    # generator on each two- or three-element support by inclusion-exclusion.
    pure = [sum((FORM[x] if FORM[x] >> i & 1 and FORM[x] >> j & 1 else 0)
                << (N*(N*i+j)) for i in S for j in S) for x in S]
    code = [0]
    for used in S:
        if used.bit_count() not in (2, 3):
            continue
        basis = 0
        for x in S:
            if not x & ~used:
                basis ^= pure[x]
        code.extend([z ^ basis for z in code])
    assert len(set(code)) == 1024 and tensor in code
    for bad, erased in ((active[:11], False), ([0]+active[:10], False), ([0]+active[:10], True)):
        receive = 0
        for j, i in enumerate(bad):
            amount = 48 if erased else 49 + 5*int(j == 0)
            receive |= support(lookup[i], amount) << (N*N*i)
        if erased:
            receive |= support(original[active[-1]], 16) << (N*N*active[-1])
        assert receive.bit_count() == 544
        lists = []
        for i in S:
            here = cell(receive, i, N*N)
            permitted = tuple(w for w in space[i] if (w ^ here).bit_count() <= 47)
            assert len(permitted) <= 1 and decoder.matrix(i, here) == next(iter(permitted), None)
            lists.append(permitted)
        report = checked_schedule(lists, [0]*N, N, SLICE)
        assert report == (5, 0 if erased else 11)
        assert decoder.tensor(receive) == 0
        if 0 not in bad:
            assert sum(original[i] in lists[i] for i in S) == 15
            assert (tensor ^ receive).bit_count() == 608
        def check(items):
            for w in code:
                if all(cell(w, j, N*N) == r for j, r in items) and (w ^ receive).bit_count() <= 544:
                    return w
        result, t, calls = blind(lists, N, SLICE[0], check, 3)
        assert result == 0
        print("bad zero, erasures, listed true and false slices, depth, work",
              0 in bad, erased, report, t, dict(calls))


if __name__ == "__main__":
    constants()
    affine_test()
    tables = matrices()
    d = MiniDecoder(4)
    cube = cubic_basis_word()
    observations(tables, cube, d)
    row_control(tables, d)
    tensor_control(tables, cube, d)
