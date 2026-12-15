"""How many of the easy old labels must a new public question combine?

The rank is computed on received coefficient rows, before imposing any
source clauses. A pair of actual 31-name prints uses the previous chart
unchanged. Larger tests use the raw pair wires without expanding CNF gates.
"""

from collections import Counter
from itertools import product
from random import Random
from types import SimpleNamespace

from answering_every_other_right_side_of_a_public_choice import (
    Chart, HashBody, TINY, affine_cosets, binary_rank, parity, physical_masks,
    public_rows, read_source, source_word, tiny_formula, verify,
)
from reading_a_signed_cross_through_binary_hash_paths import matches, solve


def outputs(base, x):
    return sum(parity(x & row) << i for i, row in enumerate(base))


def image(base, equations):
    """Affine constraints on *old* labels achievable under the new rows.
    Equations store RHS in the lowest bit. The original base is linear."""
    pivots = {}
    result = []
    for block in [((a, 0) for a in equations),
                  ((mask << 1, 1 << i) for i, mask in enumerate(base))]:
        for row, tag in block:
            while row > 1:
                j = row.bit_length()
                if j not in pivots:
                    pivots[j] = row, tag
                    break
                r, t = pivots[j]
                row ^= r
                tag ^= t
            else:
                if tag:
                    result.append((tag << 1) | row)
                elif row:
                    return None
    assert len(base)-len(result) == (
        binary_rank([*base, *(v >> 1 for v in equations)]) -
        binary_rank([v >> 1 for v in equations]))
    return tuple(result)


def labels(m, rows):
    def branch(prefix, length):
        if solve(m, rows+prefix) is None:
            return
        if length == m:
            yield sum((row & 1) << i for i, row in enumerate(prefix))
            return
        for bit in (0, 1):
            yield from branch(prefix+((2 << length) | bit,), length+1)
    yield from branch((), 0)


def strata(chart, projection, probe, flip):
    """Disjoint linear cases grouped by the probed bit.
    probe is on the m-bit old label. The old marker is XORed into it."""
    m, high = chart.m, chart.reserve << 1
    columns = [4 << (i*(chart.d+1)) for i in range(chart.h+1)]
    cases = [((high | 1,), 0), ((high, *columns), 0)]
    for i, col in enumerate(columns):
        cases.append(((high, *columns[:i], col | 1), 1))
    for case, marker in cases:
        for b in (0, 1):
            eq = projection+case+((2*probe+(b ^ marker ^ flip)),)
            solution = solve(m, eq)
            if solution is not None:
                yield b, eq, 1 << (m-solution[1])


def choose(chart, base, equations, lookup, probe=0, flip=0):
    """Return an admissible bit without testing the larger class."""
    section = image(base, equations)
    if section is None:
        return 0, 0
    if not any(row & 1 for row in section):
        raise ValueError("old zero is possible before evaluating the source")
    groups = list(strata(chart, section, probe, flip))
    counts = [sum(n for b, _, n in groups if b == i) for i in (0, 1)]
    assert sum(counts) == 1 << (chart.m-len(section))
    small = int(counts[1] < counts[0])
    calls = 0
    for b, eq, n in groups:
        if b == small:
            for y in labels(chart.m, eq):
                assert y and b == chart.guide(y) ^ parity(y & probe) ^ flip
                calls += 1
                assert calls <= min(counts)
                for x in lookup(y):
                    if matches(equations, x):
                        return b, calls
    assert calls == min(counts)
    return 1-small, calls


def constrain(base, subset):
    """Supply every old linear form constant on this subset, with redundancy."""
    for mask in range(1 << len(base)):
        bits = {parity(y & mask) for y in subset}
        if len(bits) == 1:
            c, = bits
            for i, row in enumerate(base):
                if mask >> i & 1:
                    c ^= row << 1
            yield c


def all_small():
    rng = Random(20261215)
    histogram = Counter()
    costs = Counter()
    for S in sorted(affine_cosets(5), key=lambda s: tuple(sorted(s))):
        if 0 in S:
            continue
        for a in (0, 1):
            base = physical_masks(a)
            determined = tuple(constrain(base, S))
            probe, flip = rng.randrange(32), rng.randrange(2)
            lookup = lambda y: [source_word(r) for r in TINY.outside(a, y)]
            for extras in range(4):
                equations = determined+tuple(rng.getrandbits(32) for _ in range(extras))
                proj = image(base, equations)
                if not extras:
                    assert set(labels(5, proj)) == S
                bit, calls = choose(TINY, base, equations, lookup, probe, flip)
                actual = set()
                for r in range(42):
                    x = source_word(r)
                    if matches(equations, x):
                        y = outputs(base, x)
                        assert y in S
                        actual.add((x >> 30) ^ parity(probe & y) ^ flip)
                assert not actual or bit in actual
                histogram[tuple(sorted(actual))] += 1
                if proj is None:
                    assert not actual and not calls
                else:
                    lost = 5-len(proj)
                    assert 2*calls <= (1 << lost)
                    costs[lost] = max(calls, costs[lost])
    print("original 31 names, affine constraints plus up to three raw tests",
          histogram.total(), sorted(histogram.items()), "peak calls", sorted(costs.items()))


def make(h, d, verifier):
    k = 1
    while True:
        s = 3**k
        m = s.bit_length()
        if (h+1)*(d+1) < m and 4*s >= 5 << (m-1):
            return Chart(k, h, d, verifier)
        k += 1


def raw(chart, rank):
    """D, Z, T laid out in three intervals of length m. Program bit zero
    is ignored by the verifier. The marker itself is last."""
    m, d = chart.m, chart.d
    unprogrammed, payload, marker = chart.unprogrammed(rank)
    Z = 2
    T = Z ^ sum(payload << (i*(d+1)) for i in range(chart.h))
    return (unprogrammed ^ Z) | (Z << m) | (T << (2*m)) | (marker << (3*m))


def system(chart, a, added):
    """Start with m pairs. Keep m-d rows. Alter the RHS of the first
    column, and supply added pairs on exactly that many new directions."""
    m, d = chart.m, chart.d
    assert a % 2 == 0 and 1 <= added <= d
    base = tuple((1 << j) | (1 << (m+j+m*((a >> (j//(d+1))) & 1)))
                 for j in range(m))
    q = [(b << 1) | int(i == 0) for i, b in enumerate(base)]
    q[1] = ((1 << (m+1)) | (1 << (2*m))) << 1
    for j in range(2, d+1):
        q[j] = ((1 << j) | (1 << (2*m+j))) << 1 if j <= added else 0
    supp = [z >> 1 for z in q if z]
    assert len(supp) == binary_rank(supp) == m-d+added
    assert all(z.bit_count() == 2 for z in supp)
    assert sum(supp).bit_count() == 2*len(supp)
    assert binary_rank([*supp, *base]) == m+added
    assert sum((v ^ (old << 1)).bit_count() for v, old in zip(q, base)) == 2*d+1
    return base, tuple(q)


def check_crossing(chart, a, expected, levels):
    d, m = chart.d, chart.m
    all_candidates = [raw(chart, chart.region+i) for i in range(1 << (d+chart.h))]
    for r in levels:
        base, q = system(chart, a, r)
        section = image(base, q)
        assert m-len(section) == d
        assert any(row & 1 for row in section)
        # Dimension and the independent null columns identify the whole label space.
        assert matches(section, 1)
        assert all(matches(section, 1 ^ (2 << j)) for j in range(d))
        inside = {i ^ (a << d) for i, x in enumerate(all_candidates)
                  if outputs(base, x) == 0}
        moved = {i ^ ((a+1) << d) for i, x in enumerate(all_candidates) if matches(q, x)}
        assert inside == moved == expected
        for w in expected:
            x = all_candidates[((a+1) << d)+w]
            assert outputs(base, x) == 1+2*w and (x >> (3*m)) == w & 1
        for w in range(1 << d):
            y = 2*w+1
            matches_at_y = [u for u in chart.outside(a, y) if matches(q, raw(chart, u))]
            assert matches_at_y == ([chart.region+((a+1) << d)+w] if w in expected else [])
        lookup = lambda y: [raw(chart, u) for u in chart.outside(a, y)]
        for z in (0, 1):
            reply, calls = choose(chart, base, q, lookup, flip=z)
            assert not expected or any((w & 1) ^ z == reply for w in expected)
            if not expected:
                assert calls == 1 << (d-1)


def widths():
    status = Counter()
    for d in range(1, 9):
        chart = make(3, d, lambda u, w: (u >> (1 + (w & 1))) & 1)
        for a in range(0, 8, 2):
            expected = {w for w in range(1 << d) if chart.test(a, w)}
            check_crossing(chart, a, expected, range(1, d+1))
            status[tuple(sorted({w & 1 for w in expected}))] += d
    print("typed systems, widths 1..8, all new ranks", status.total(), sorted(status.items()))


def transcripts():
    """Count the tight adversary on the complete small decision tree.
    Every order of the tested addresses before the first positive hit
    reduces to a permutation along the all-negative path."""
    from itertools import permutations
    for d in (1, 2, 3):
        N = 1 << d
        times = Counter()
        for order in permutations(range(N)):
            for q in range(1, N):
                unseen = {w & 1 for w in order[q:]}
                if len(unseen) == 1:
                    break
            assert q >= N//2
            times[q] += 1
        assert min(times) == N//2
        print("hidden first resolvable after", N, sorted(times.items()))


def comparators(s, d):
    """Actual proper clauses of the visible equality subcircuit. The
    operands represent w on candidates. A single existing pad name is
    used in both signs, so no free variable has been introduced."""
    for i in range(d):
        equal = d+1+i
        literal = (i+1) if s >> i & 1 else -(i+1)
        for sign in (1, -1):
            pad = sign*(2*d+1)
            yield (literal, -equal, pad)
            yield (-literal, equal, pad)


def leak():
    """The membership bound fails even if the observer sees no syntax
    but gains one intermediate bit of just one extra old witness."""
    tests = labels_examined = 0
    for d in (2, 3, 4, 5, 6, 12, 32, 100):
        full = []
        for s in (range(1 << d) if d <= 6 else (0, 1, 2, (1 << d)-1)):
            chart = make(1, d, lambda u, w: w == s)
            base, q = system(chart, 0, d)
            # First (ignored) program bit one, witness s, is a legal
            # changed answer. Recover s also from the real comparator signs.
            recovered = sum(1 << (v-1) for v, t, pad in comparators(s, d)
                            if t < 0 and pad > 0 and v > 0)
            assert recovered == s
            explicit = chart.region+(1 << d)+recovered
            assert matches(q, raw(chart, explicit))
            assert outputs(base, raw(chart, explicit)) == 1+2*s
            assert chart.activate(0, explicit)[1] == s & 1

            # Old query of the zero test word at its invalid label.
            y = 1 << (d+1)
            hit = chart.outside(0, y)
            if len(hit) == 1:
                assert s == 0
                from_gate = 0
            else:
                assert hit[1] == chart.region
                # Reconstruct the companion old bits on that very word.
                equality_bits = ((1 << d)-1) ^ s
                raw_gate = equality_bits << d
                assert all(any(((raw_gate >> (abs(j)-1)) & 1) ^ (j < 0)
                               for j in clause) for clause in comparators(s, d))
                from_gate = 1 ^ (equality_bits & 1)
            assert from_gate == s & 1
            tests += 1
            if d <= 4:
                full.append(chart)
        if full:
            for y in range(1, 1 << chart.m):
                responses = Counter(tuple(c.outside(0, y)) for c in full)
                # The full ordered rank answer, not just its length, singles
                # out at most one address from all the unknown equalities.
                assert max(responses.values()) >= (1 << d)-1
                labels_examined += 1
    print("signed equality comparisons", tests, "old nonzero label columns", labels_examined)


def printed():
    """Replay the unmodified 31-name comparison at one lost direction.
    Its V(u,w)=[u=w] flips the answer across the two copies. Complement
    the answer after the read, or toggle z separately."""
    cnf = tiny_formula()
    p = HashBody(31, cnf)
    shape = SimpleNamespace(n=p.n, old=p.old, mark=p.mark)
    inverse = {}
    for a in range(2):
        base = physical_masks(a)
        pair = (1 << 24) | (1 << (9 if not a else 5))
        new = tuple(2*pair if i == 1 else 2*b+int(i == 0) for i, b in enumerate(base))
        inverse[new] = a
    for original, z in product(range(2), repeat=2):
        base = physical_masks(original)
        new, = [q for q, a in inverse.items() if a == original]
        old = p.history(5, 4, [2*r for r in base]+[0]*(p.q-6), 1 << 31, z)
        h = p.history(5, 4, list(new)+[0]*(p.q-6), 1 << 31, z)
        diff = [i for i in range(p.prefix) if h[i] != old[i]]
        assert len(diff) == 3
        arms = public_rows(p, None, h)
        assert arms[0][p.mark:] == arms[1][p.mark:]
        assert set(cnf) == read_source(shape, arms[0])
        received = tuple(t-1 for _, t, _ in arms[0][:p.prefix])
        assert received == h
        for b in range(2):
            assert arms[b][:p.mark] == tuple((i, t+1, t+1) for i, t in enumerate((*h, b)))
        start = 2*p.width_bits
        rows = tuple(sum(received[start+i*32+j] << j for j in range(32)) for i in range(5))
        a = inverse[rows]
        assert original == a
        assert len({i for t in rows for i in range(31) if t & (2 << i)}) == 10
        assert binary_rank([t >> 1 for t in rows]) == 5
        assert set(labels(5, image(base, rows))) == {1, 3}
        keep = [r for r in range(42) if matches(rows, source_word(r))]
        assert keep == [31 if a else 34]
        w = source_word(keep[0])
        assert p.verified(w) and outputs(base, w) == (1 if a else 3)
        # Off-zero calls compared with the direct rule on the recovered
        # template. The old source hit is never queried.
        reply, calls = choose(TINY, base, rows,
                              lambda y: [source_word(r) for r in TINY.outside(a, y)],
                              flip=received[-1])
        direct = 1 ^ a ^ received[-1]
        assert calls == 1 and reply == direct
        assert direct == (w >> 30) ^ z
        for b in range(2):
            full = p.complete(h, b, [w])
            assert verify(p, h, b, arms[b], full) == (b == direct)
        print("signed", a, z, "changed pins", diff, "old label", outputs(base, w),
              "rank", keep[0], "reply", reply, "both full returns checked")
        del arms


if __name__ == "__main__":
    all_small()
    widths()
    transcripts()
    leak()
    printed()
