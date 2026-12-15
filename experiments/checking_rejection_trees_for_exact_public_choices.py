"""The caller sees the signed inputs, including all the active equations.

For a finite control, enumerate every choice of dead and flexible replies
using the original signed indicators. No guard or witness supplied to DPLL.
Also test the separate impossibility-certificate induction under every
intermediate separator on some small classes from the same five bit panel.
"""

from collections import Counter
from fractions import Fraction
from itertools import product

from reading_a_signed_cross_through_binary_hash_paths import (
    Program, all_clauses, histories, large_check, matches, old_words, signed_rows,
)


def code_for(triples, belongs):
    """Switch on the clauses forbidding just the unwanted three-bit patterns."""
    return sum(int(not belongs(sum((s < 0) << i for i, s in enumerate(c)))) << j
               for j, c in enumerate(triples))


def panels():
    """Two witness bits w, selector b, two tag bits.

    Three banks test respectively F(w), the relationship of b to w, and
    the relationship of b to the tag. A guard fixes b=0 and its own tag.
    A path question fixes tag zero and the prefix relation, with b the
    next bit. Contradictory F does not coalesce different public queries.
    """
    first = all_clauses(3)
    last = [tuple((1 if v > 0 else -1) * (1, 4, 5)[abs(v)-1] for v in c)
            for c in first]
    p = Program(5, first + first + last)
    base = p.rows(0)
    source_pins = []
    for j in range(8):
        i, = (i for i, (a, b) in enumerate(zip(base, p.rows(1 << j), strict=True))
              if a != b)
        source_pins.append(i)
    assert len(set(source_pins)) == 8
    codes = []
    result = []
    for F in range(16):
        original = {w for w in range(4) if (F >> w) & 1}
        check = code_for(first, lambda x: (x >> 1) in original)
        questions = []
        for i in range(4):
            q = check | (code_for(last, lambda x: x == 2*i) << 16)
            expected = {(w << 1) | (i << 3) for w in original}
            questions.append((q, expected))
        for j, prefix in ((0, 0), (1, 0), (1, 1)):
            def proper(x):
                w = x >> 1
                return ((w ^ prefix) & ((1 << j)-1)) == 0 and (x & 1) == (w >> j & 1)
            q = check | (code_for(first, proper) << 8) | (code_for(last, lambda x: x < 2) << 16)
            expected = {x for x in range(8) if (x >> 1) in original and proper(x)}
            questions.append((q, expected))
        labels = []
        for q, expected in questions:
            rows = p.rows(q)
            # A competing direct reader knows the fixed panel for this size.
            # Recover the first bank by reading the eight active shifts.
            front = sum(((rows[i] ^ base[i]) & 1) << j for j, i in enumerate(source_pins))
            saw = {sum((s < 0) << i for i, s in enumerate(c)) >> 1
                   for j, c in enumerate(first) if not (front >> j & 1)}
            assert saw == original
            codes.append(tuple(a & 1 for a in rows))
            original_counts = Counter(p.original(t) for t in large_check(p, q))
            assert original_counts == Counter(expected)
            labels.append({x & 1 for x in original_counts})
        result.append(labels)
    assert len(set(codes)) == len(codes) == 112
    print("distinct active programs", len(codes), "old names", p.n,
          "trits", p.k, "pairs", len(p.links))
    return result


def run(F, answers):
    """Robust reduction. The only direct SAT test is of the final word."""
    seen = []
    for guard in range(4):
        seen.append(guard)
        if answers[guard]:
            return False, seen
    root = answers[4]
    next_id = 5+root
    seen.extend((4, next_id))
    w = root + 2*answers[next_id]
    return bool((F >> w) & 1), seen


def controls(sets):
    negative = Counter()
    tested = 0
    for F, labels in enumerate(sets):
        available = [sorted(choices) if choices else [0, 1] for choices in labels]
        for answers in product(*available):
            yes, path = run(F, answers)
            assert yes == bool(F)
            assert len(path) == len(set(path))
            missing = sum(not labels[i] for i in path)
            if yes:
                assert missing == 0
            else:
                negative[missing] += 1
            tested += 1
    assert negative == Counter({1: 64, 2: 32, 3: 16, 4: 8, 6: 8})
    expectation = lambda v: sum(Fraction(h, 128) * v**i for i, h in negative.items())
    assert expectation(2) == 8 and expectation(Fraction(3, 2)) < 4
    assert len(run(0, (0,)*7)[1]) == 6
    print("all legal tables", tested, "NO histogram", sorted(negative.items()),
          "critical", expectation(2), "base 3/2", expectation(Fraction(3, 2)))
    # Cache control: query 0 twice, following different responses would
    # appear to reject although both consistent tables must accept.
    accept = lambda first, second: (not first) or second
    assert all(accept(i, i) for i in (0, 1))
    assert not accept(1, 0)
    # The same negative tree under the hidden-membership promise. A singleton
    # can follow a dead branch until the first distinct membership test.
    for w in range(4):
        per_position = sets[1 << w]
        for table in product(*(sorted(s) if s else [0, 1] for s in per_position)):
            yes, path = run(1 << w, table)
            reject, no_path = run(0, table)
            assert yes and not reject and path == no_path
            assert table[4] + 2*table[5 + table[4]] == w


def submasks(mask):
    first = mask
    while True:
        yield mask
        if mask == 0:
            return
        mask = (mask-1) & first


def literal_guards():
    # Query banks: guard one, guard two, and the selector. Each input bit
    # changes a single active RHS per bank. No two of the 12 panels coincide.
    data = (4, 3, 173, 10, (0, 0, 0))
    masks = (9, 72, 18, 132, 288)
    codes = [(6, 7, 22, 23), (17, 21, 1, 5), (11, 10, 9, 8)]
    assert len(set(sum(codes, ()))) == 12
    for base, a, b, pair in codes:
        assert (base ^ a).bit_count() == (base ^ b).bit_count() == 1
        assert base ^ a ^ b == pair
    results = histories(data, masks, sum(codes, ()), 8, (0, 1), exhaustive=True)
    # Normalize the observed sign to complement the physical third bit of
    # the first trit, regardless of the supplied shift z.
    distributions = []
    for z in (0, 1):
        choices = {d: {b ^ z ^ 1 for b in results[d, z][0]} for d in sum(codes, ())}
        for F in range(4):
            true = {u for u in (0, 1) if (F >> u) & 1}
            assert choices[codes[2][F]] == true
            for guard in codes[:2]:
                assert choices[guard[F]] == ({0} if F else set())
        legal = negative = 0
        no = Counter()
        for bits in product(*(labels or {0, 1} for labels in choices.values())):
            assignment = dict(zip(choices, bits, strict=True))
            for F in range(4):
                g, h, last = (assignment[code[F]] for code in codes)
                yes = not g and not h and bool((F >> last) & 1)
                assert yes == bool(F)
                if not F:
                    no[1 if g else (2 if h else 3)] += 1
                    negative += 1
            legal += 1
        assert no == {1: 8, 2: 4, 3: 4} and legal == negative == 16
        distributions.append(sorted(no.items()))
    print("one-bit literal guards, two shifts, 16 global tables each", distributions)


def separation_control():
    """Forbid a proposed wrong answer. Opposite bits differ only in the low bit."""
    data = (4, 3, 173, 10, (0, 0, 0))
    masks = (9, 72, 18, 132, 288)
    available = []
    for d in (11, 8, 14, 2, 26, 6):
        rows = signed_rows(masks, d, data[2])
        available.append({(x >> 1) & 1 for x in old_words(data) if matches(rows, x)})
    assert available == [set(), {0, 1}, {0}, {1}, {0}, set()]
    n = len(available)
    low = sum(1 << (2*i) for i in range(n))

    def flip(bits):
        return ((bits & low) << 1) | ((bits >> 1) & low)

    universe = (1 << (2*n))-1
    live = sum(1 << (2*i+b) for i, opts in enumerate(available) for b in opts)
    impossible = universe ^ live
    forced_wrong = impossible & flip(live)
    proposals = [mask for mask in range(universe+1)
                 if mask & forced_wrong and not mask & flip(mask)]
    assert proposals
    traces = Counter()
    for salt in range(19):
        # Instance families with singleton proposals suppressed, including a
        # family with no one-absence list.
        family = {mask for mask in proposals if mask.bit_count() >= 2 and
                  ((salt < 2 and (mask & impossible).bit_count() > salt)
                   or (salt >= 2 and (mask*3511 ^ (mask >> 2)) % 17 == salt-2))}
        assert family
        states = {0}
        for j in range(1, 1+max((m & impossible).bit_count() for m in family)):
            following = set()
            for d in states:
                suspect = 0
                for m in family:
                    if d & m:
                        continue
                    assert (m & impossible).bit_count() >= j
                    for i in range(2*n):
                        a = 1 << i
                        if m & a and ((m ^ a) & impossible).bit_count() < j:
                            suspect |= a
                assert not suspect & live
                for extra in submasks(impossible ^ suspect):
                    sep = extra | suspect
                    frozen = d | (sep & ~flip(sep | d))
                    assert not (frozen & (live | flip(frozen)))
                    assert all((m & frozen) or (m & impossible).bit_count() > j for m in family)
                    following.add(frozen)
                    traces[j] += 1
            states = following
        for d in states:
            answers = sum(1 << (2*i + ((d >> (2*i)) & 1)) for i in range(n))
            assert all(m & ~answers for m in family)
    print("separator transitions", sum(traces.values()), "by pass", dict(traces))


if __name__ == "__main__":
    separation_control()
    controls(panels())
    literal_guards()
