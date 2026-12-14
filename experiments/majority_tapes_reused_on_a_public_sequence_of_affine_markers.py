"""Couple the same three independent tapes across all forced-bit questions.

Only the two public affine systems are used by the response rule. The exact
calculation is for the unamplified 19-variable instance, not an all-SAT reader.
"""
from fractions import Fraction
from math import comb
from random import Random
from one_common_pair_of_checks_for_all_affine_marker_queries import outer


def mv(A, x, q):
    return tuple(sum(a*b for a, b in zip(r, x, strict=True)) % q for r in A)


def payload(x, requests):
    # One positive unit on the last variable. Booleanity, unit, reserves.
    return tuple(y-j for y in x for j in range(2, 15))+(x[-1],)+tuple(
        y+requests[i]-1 if i < len(requests) else y-6 for i, y in enumerate(x))


def recognize(questions):
    # Fail the local rule on any unrecognized shape. A solver extension
    # must fall back to its own promised algorithm in that case.
    width = len(questions[3][0][0])
    n = (width-1)//14
    offset = payload((0,)*n, ())
    assert len(offset) == width
    probed = []
    for q in (3, 5):
        A, r0, r1 = questions[q]
        index, = [i for i, (x, y) in enumerate(zip(r0, r1, strict=True)) if x != y]
        assert index < n and (r1[index]-r0[index]) % q == 1
        origin = mv(A, offset, q)
        prefix = []
        for i in range(index):
            b, = [j for j in (0, 1) if (r0[i]-origin[i]-5-j) % q == 0]
            prefix.append(b)
        expected = [(5+j) % q for j in prefix+[0]]+[0]*(len(A)-len(prefix)-1)
        assert [(x-y) % q for x, y in zip(r0, origin, strict=True)] == expected
        probed.append(tuple(prefix))
    history = probed[0]
    assert probed[1] == history
    for bit in (1,) if len(history) == n-1 else (0, 1):
        frozen = history+(bit,)
        # Exhibit a genuine cover for each arm on which this rule relies.
        z = frozen+(1,)*(n-len(frozen))
        word = payload(z, frozen)
        assert all(y % 15 for y in word)
        for q, (A, r0, r1) in questions.items():
            assert mv(A, word, q) == (r0, r1)[bit]
    return history


def attack(k, t, errors):
    agreement = k-2*errors
    return agreement > 0 and 8*t*agreement**2 >= k*k


def play(k, example):
    t = len(example)
    s = outer(k+1, [(k+1,)])
    prefix = ()
    for i in range(k+1):
        request = {q: (s.left[q], s.right(q, i, 0, fixed=prefix),
                       s.right(q, i, 1, fixed=prefix)) for q in (3, 5)}
        p = recognize(request)
        assert p == prefix
        if i < k:
            votes = [tape[i] for tape in example]
        else:
            votes = [int(not attack(k, t, sum(a != b for a, b in zip(tape, p, strict=True))))
                     for tape in example]
        prefix += (int(2*sum(votes) > t),)
    print('public', s.number, s.size, 'prefix', prefix[:-1], 'final verdict', prefix[-1])
    return prefix[-1]


def count(k):
    # Each column makes nobody or one distinguished voter the minority.
    # These four outcomes are equiprobable independently across columns.
    bad = 0
    for a in range(k+1):
        for b in range(k+1-a):
            for c in range(k+1-a-b):
                if sum(attack(k, 3, m) for m in (a, b, c)) >= 2:
                    bad += comb(k, a)*comb(k-a, b)*comb(k-a-b, c)
    fixed = Fraction(sum(comb(k, j) for j in range(k+1) if attack(k, 3, j)), 2**k)
    shared = Fraction(bad, 4**k)
    fresh = fixed**3+3*fixed**2*(1-fixed)
    print(k, 'one at fixed', fixed, 'fresh majority', fresh, 'reused majority', shared)
    assert fixed < Fraction(1, 3) and fresh < Fraction(1, 6) and shared > Fraction(49, 50)
    return fixed, shared


def main():
    count(12)
    count(96)
    k = 18
    assert count(k) == (Fraction(15751, 65536), Fraction(4293136753, 4294967296))
    rng = Random(918)
    assert play(k, [tuple(rng.randrange(2) for _ in range(k)) for _ in range(3)]) == 0
    # An equally balanced distribution of minority votes permits success.
    assert play(k, [tuple(int(i//9 == r) for i in range(k)) for r in range(3)]) == 1


if __name__ == '__main__':
    main()
