"""Recover the genuine signed address when one of three centres is ruled out.

The upper test sees only the old signed clauses.  The centre templates have
no private information.  The column calculations also check the second-degree
obstruction for all possible characteristic-two scalings after normalization.
"""

from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random
from unittest.mock import patch

from reading_the_genuine_word_by_signed_clause_rank import (
    Series, TREES, address, aggregate, cover, dot, early, holds, inspect, late,
    linear, literal, row_basis, source, span, support, total,
)
from which_triangle_patterns_survive_at_the_genuine_address import (
    basis, force, panel,
)


EDGES, FACES, COLS = panel(False)
CLEAN = [sum((j not in e) << i for i, e in enumerate(EDGES)) for j in range(3)]
# Low bit constant. First four are equations, final two form a disjunction.
# Key is the excluded vertex. All three templates keep mask 58.
CHOICES = {
    0: [16, 77, 268, 672, 2, 4],
    1: [64, 177, 268, 528, 2, 32],
    2: [72, 144, 293, 549, 4, 32],
}

CERTIFICATES = {
    (0, 0): [43, 57],
    (1, 0): [71, 85, 170, 197, 210, 306, 418],
    (0, 1): [71, 85, 210, 306, 312, 325, 464],
    (1, 1): [71, 85, 170, 197, 210, 306, 312, 325, 418, 424, 464],
}


def hit(x):
    return all(r & x for r in FACES)


def exterior(columns):
    """Exterior product on five rows with bit positions indexed by row sets."""
    answer = 1
    for col in columns:
        answer = total(1 << (j | (1 << i)) for i in support(col) for j in support(answer)
                       if not j >> i & 1)
    return answer


def derivative(cols, mask):
    ids = list(support(mask))
    r = exterior([cols[i] for i in ids])
    return r ^ total(exterior([cols[j] for j in ids if j != i]) << (32*(i+1))
                     for i in ids)


def certificate():
    quads = [m for m in range(512) if m.bit_count() == 4]
    assert all(hit(x) and not any(hit(x ^ (1 << j)) for j in support(x))
               for x in CLEAN+[58])
    for (a, b), test in CERTIFICATES.items():
        cols = [1+2*a+4*b, 1+8*a+16*b, 10, 20, 1, 2, 4, 8, 16]
        assert all(exterior([cols[i] for i in support(m)]) for m in CLEAN)
        assert all(s in quads and not hit(s) for s in test)
        assert derivative(cols, 58) == total(derivative(cols, s) for s in test)
        on_false = span(derivative(cols, s) for s in quads if not hit(s))
        overall = span(derivative(cols, s) for s in quads)
        print("directions", a, b, len(on_false), len(overall), "certificate", len(test))


def templates():
    rules = {i: {} for i in range(3)}
    for p, q in product(permutations(range(3)), permutations([3, 4])):
        labels = p+q

        def perm(bits):
            return sum(1 << EDGES.index(tuple(sorted(labels[t] for t in EDGES[i])))
                       for i in support(bits))

        for i, template in CHOICES.items():
            flags = [2*perm(f >> 1)+(f & 1) for f in template]
            rules[p[i]].setdefault(perm(58), [[j] for j in flags[:4]]+[flags[4:]])
    return rules


TEMPLATES = templates()


def column_test(target):
    """Extend an independent representation on true columns to a basis."""
    ids = []
    for j in sorted(range(9), key=lambda t: 1-(target >> t & 1)):
        used = [COLS[i] for i in ids]
        if COLS[j] not in basis(used):
            ids.append(j)
    assert len(ids) == 5
    rules = []
    for i in ids:
        a = next(u for u in range(128) if all(dot(u, COLS[j]) == int(j == i) for j in ids))
        logic = 1 ^ (a.bit_count() & 1) ^ (total(FACES[t] for t in support(a)) << 1)
        rules.append([logic, 2 << i])
    return rules


def check_templates():
    for missed in range(3):
        missing = set(TEMPLATES[missed])
        assert len(missing) == 6
        hits = 0
        sizes = []
        for y in range(512):
            if not hit(y):
                continue
            assert (y in missing) == (127 not in basis(COLS[i] for i in support(y)))
            system = TEMPLATES[missed][y] if y in missing else column_test(y)
            passed = set(x for x in range(512)
                         if all(any(dot(2*x+1, f) for f in q) for q in system))
            assert y in passed and all(hit(w) for w in passed)
            assert all(c in passed for j, c in enumerate(CLEAN) if j != missed)
            if y in missing:
                sizes.append(len(passed))
            hits += 1
        print("omitted", missed, "covered", hits, "special sizes", sizes)


def decode_group(rows, a, b):
    shared, = a & b
    signed = sorted(rows[shared])
    base = dict(zip(combinations(range(3), 2), signed))
    names = base.copy()
    for tip, block in zip([3, 4], [a, b]):
        for j in range(3):
            relevant = [rows[v] for v in block-{shared}
                        if any(j in pair and bit in rows[v] for pair, bit in base.items())]
            assert len(relevant) == 2
            item, = relevant[0] & relevant[1]
            names[j, tip] = item
    table = [names[k] for k in EDGES]
    assert len(set(map(abs, table))) == 9
    assert {frozenset(table[h] for h in support(mask)) for mask in FACES} == {
        rows[h] for h in a | b}
    outside = set().union(*(c for k, c in enumerate(rows) if k not in a | b))
    pos = next(j for j, x in enumerate(table) if x in outside)
    omit = next(t for t, y in enumerate(CLEAN) if y >> pos & 1)
    return table, omit


def acquire(clauses):
    rows = [frozenset(c) for c in clauses]
    blocks = {}
    for q in combinations(range(len(rows)), 4):
        joint = [rows[i] & rows[j] for i, j in combinations(q, 2)]
        if all(len(t) == 1 for t in joint):
            edge = [next(iter(t)) for t in joint]
            if len(set(edge)) == 6:
                blocks[frozenset(q)] = edge
    seen, paired, simple = set(), [], []
    for a in blocks:
        if seen & a:
            continue
        other = [b for b in blocks if b != a and b & a]
        if not other:
            simple.append(blocks[a])
            seen |= a
            continue
        b, = other
        assert len(a & b) == 1 and all(c == a or c == b or not c & b for c in blocks)
        paired.append(decode_group(rows, a, b))
        seen |= a | b
    other = [[literal(i) for i in row] for j, row in enumerate(rows) if j not in seen]
    return paired, simple, other


def swap(table, f):
    return (f & 1) ^ total(literal(table[i]) for i in support(f >> 1))


def read(n, clauses, rng):
    paired, simple, rest = acquire(clauses)
    d = 5*len(paired)+3*len(simple)+len(rest)-n
    print("paired", len(paired), "singles", len(simple), "rest", len(rest),
          "exponent", d, "previous", d+len(paired), flush=True)
    assert 0 <= d <= 6
    ring = Series(max(n, 10), d)
    extra = Series(max(n, 10), d+1)
    for attempt in range(36):
        tests = list(rest)
        for names in simple:
            tests.extend(cover(names, rng.choice(TREES)))
        # Sample each pair independently from the checked templates.
        # Reserve half the mass for the six missing covers.
        for table, omitted in paired:
            bank = TEMPLATES[omitted]
            if rng.getrandbits(1):
                system = list(bank.values())[rng.getrandbits(3) % 6]
            else:
                target = rng.getrandbits(9)
                if not hit(target):
                    target = 511
                system = bank[target] if target in bank else column_test(target)
            tests.extend([[swap(table, f) for f in q] for q in system])
        forms = []
        for row in tests:
            for _ in range(12):
                weights = [rng.randrange(ring.field.q) for _ in row]
                if len(span(weights)) == len(row):
                    break
            else:
                return None
            forms.append([total(a for a, v in zip(weights, row) if v >> j & 1)
                          for j in range(n+1)])
        piv = row_basis(ring, forms, n)
        if piv is None:
            continue
        ordered, inv = piv
        z = aggregate(ring, ordered, inv)
        if not z:
            continue
        answer = 0
        width = ring.field.degree
        for j in range(0, n, width):
            marker = [0]+[1 << (i-j) if j <= i < j+width else 0 for i in range(n)]
            part = aggregate(extra, ordered+[marker], inv)
            answer |= ring.times(part, ring.field.inverse[z]) << j
        print("trial", attempt+1, "field", ring.field.q, "mass", z, flush=True)
        if answer < 1 << n and holds(clauses, answer):
            return answer
    return None


def old(layers):
    # Start from a missing pattern in the overlap. Its extra exterior
    # clause and those of later groups each force one more new variable.
    rows = [tuple(i+1 for i in support(t)) for t in FACES]
    rows.extend(force(1, 3, 7)+[(-8, 1, 3), (-9, 1, 3), (1, 3, 10)])
    n = 10
    prior = [-2, -4, -5, -6]
    for _ in range(layers):
        values = prior+list(range(n+1, n+6))
        rows.extend(tuple(values[i] for i in support(t)) for t in FACES)
        rows.append((prior[0], prior[2], n+6))
        prior = [-(n+i) for i in range(1, 5)]
        n += 6
    rng = Random(4050)
    names = [j*rng.choice([1, -1]) for j in range(1, n+1)]
    rng.shuffle(names)
    rng.shuffle(rows)
    return n, [tuple((1 if i > 0 else -1)*names[abs(i)-1] for i in r) for r in rows]


def example():
    n, rows = old(3)
    x = read(n, rows, Random(470))
    assert x is not None and holds(rows, x)
    k, bad, even = inspect(n, rows, x)
    assert k == 2
    points = [sum(early.bit(x, p) << j for j, p in enumerate(v))
              for v, _ in acquire(rows)[0]]
    assert sum(y in TEMPLATES[0] for y in points) == 1
    print("old", n, len(rows), "excess", k, "affected", bad, "even", even,
          "word", x, "groups", points, flush=True)
    return n, rows, x


def signed():
    n, clauses, word = example()
    rng = Random(4101)
    masks = [[rng.getrandbits(n+1) for _ in range(5)] for _ in range(5)]
    guess = address(word, [linear(rows, 31) for rows in masks])
    pad = 1 << (250+26*n).bit_length()
    rows, truth, z, length = source(n, word, [], [], masks, pad)
    start = 8+early.B
    rows.extend(tuple(i+start if i > 0 else i-start for i in c) for c in clauses)
    assert z == guess and length <= pad
    with patch.object(late, "PAD", pad):
        f, true = next(p for seed in range(400, 500)
                       if (p := late.circuit(seed, source=lambda: (rows, truth, z, length))))
    size, body = f.full()
    perm, printed = late.rename(size, body, Random(915))
    del body
    x, y = [late.relabel(w, perm) for w in f.pair(true)]
    assert late.satisfied(printed, x, y)
    loops = [abs(perm[f.tags[i, i]]) for i in range(8)]
    diffs = [late.chord(late.high(late.H, root)) for root in late.X]
    bits = late.packed(x ^ y, loops)
    assert bits == diffs[guess & 7]
    parities = [a for a in range(256) if dot(a, diffs[guess & 7])]

    def score(w):
        return Fraction(sum(dot(a, w) for a in parities), len(parities))

    matched = sum(score(diffs[i & 7]) for i in range(32))/32
    assert matched == Fraction(9, 16) and score(bits) == 1
    print("names", size, "proper ternaries", len(printed), "predicted", guess,
          "real", score(bits), "fresh", matched)


if __name__ == "__main__":
    certificate()
    check_templates()
    signed()
