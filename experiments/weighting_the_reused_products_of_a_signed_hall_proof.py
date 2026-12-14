"""Reuse a signed cubic matching proof under one joint affine partition.

The parser, gate printer and formal degree-three verifier work on the
physical clauses. Each cell then replays every line on the old names,
normalizing Boolean squares after each operation. All product budgets
are checked before cancellation. No sampling or SAT search in replay.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations

from choosing_a_parity_branch_on_mixed_pigeonhole_guards import fixture
from compiling_a_hall_refutation_from_public_signed_choices import (
    Logged, ONE, acquire, alignment, bit, indicators, reject, times)
from matching_the_affine_syndromes_of_hidden_choice_blocks import read
from replay_a_printed_cubic_extension_trace import (
    additions, excluded, remap, verify)


class Split(Logged):
    """Every original product is a sum through the two arms of the same wire."""

    def gate(self, kind, a, b):
        gate = super().gate
        if kind == 'xor':
            return gate(kind, a, b)
        u = gate('and', self.wire, a)
        v = gate('and', -self.wire, a)
        left, right = gate('and', u, b), gate('and', v, b)
        z = gate('xor', left, right)
        # Two quadratic equations cancel to a linear one, which is reused.
        s = self.prove(bit(u) ^ bit(v) ^ bit(a),
                       bit(u) ^ times(bit(self.wire), bit(a)),
                       bit(v) ^ times(bit(-self.wire), bit(a)))
        self.prove(bit(z) ^ times(bit(a), bit(b)), (s, bit(b)),
                   bit(z) ^ bit(left) ^ bit(right),
                   bit(left) ^ times(bit(u), bit(b)),
                   bit(right) ^ times(bit(v), bit(b)))
        return z


def compile_trace(rows, r):
    ids, printed = remap(rows)
    n, F, *_ = acquire(printed)
    view = alignment(n, F)
    proof = Split(printed)
    X, _ = indicators(proof, printed, n, F, view)
    used = {abs(x) for _, a, b, _ in proof.gates for x in (a, b)}
    names = [i for i in range(1, len(ids)+1) if i not in used and i != abs(proof.pad)]
    assert len(names) >= r >= 2
    if r == 5:
        proof.wire = names[0]
        for j in names[1:r]:
            proof.wire = Logged.gate(proof, 'and', proof.wire, j)
    else:
        assert r % 2 == 0
        proof.wire = -Logged.gate(proof, 'and', names[0], names[1])
        for j in range(2, r, 2):
            half = Logged.gate(proof, 'and', proof.wire, names[j])
            proof.wire = -Logged.gate(proof, 'and', half, names[j+1])
    reject(proof, X, len(view[5]))
    data = proof.certificate(printed)
    stats = verify(printed, data)
    stats['AND'] = proof.kind['and']
    return data, stats


# Boolean ring on the old names only. Each monomial is a set of positions.
O, I = frozenset(), frozenset([0])


def add(terms):
    p = set()
    for t in terms:
        p.symmetric_difference_update(t)
    return frozenset(p)


def mul(p, q):
    out = set()
    for a in p:
        for b in q:
            out.symmetric_difference_update((a | b,))
    return frozenset(out)


def deg(p):
    return max(map(int.bit_count, p), default=0)


def variable(i):
    return frozenset([1 << i])


def reduce_form(p, pivots):
    assert deg(p) <= 1
    for i in sorted(pivots, reverse=True):
        if i in p:
            p = p ^ pivots[i]
    return p


def leaves(gates, n, both=False):
    """Greedily split one input, or both inputs for the cover guarantee."""
    def rec(pivots, weight):
        table = {i: variable(i) for i in range(1, n+1)}

        def lit(i):
            return table[abs(i)] ^ (I if i < 0 else O)

        for op, a, b, c in gates:
            x, y = lit(a), lit(b)
            if op == 'xor':
                table[c] = x ^ y
                continue
            u, v = reduce_form(x, pivots), reduce_form(y, pivots)
            if deg(u) == 0 or deg(v) == 0 or deg(u ^ v) == 0:
                table[c] = mul(u, v)
                assert deg(table[c]) <= 1
                continue

            def ask(args, chart, w):
                if not args:
                    yield from rec(chart, w)
                    return
                form = reduce_form(args[0], chart)
                assert deg(form) == 1
                for value in (O, I):
                    eq = form ^ value
                    child = chart | {max(eq): eq}
                    yield from ask(args[1:], child, mul(w, I ^ eq))

            yield from ask([u, v] if both else [u], pivots, weight)
            return
        assert weight and deg(weight) == len(pivots)
        yield weight, table

    yield from rec({}, I)


def formal(rows, data):
    ids, old, extra, h = additions(rows, data)
    lines = [frozenset()] + [frozenset(excluded(r)) for r in old + extra]
    lines.extend(frozenset(((i,), (i, i))) for i in range(1, len(h)))
    first = len(lines)
    for terms in data['steps']:
        lines.append(add(times(lines[i], q) for i, q in terms))
    assert lines[-1] == ONE
    return len(ids), len(old), lines, first


def one_cell(lines, steps, first, old, w, table):
    """Check every derived line against the images of its actual parents."""
    t = deg(w)
    cap = 3 + t

    @lru_cache(None)
    def mon(m):
        p = I
        for i in m:
            p = mul(p, table[i])
        return p

    def image(p):
        return mul(w, add(mon(m) for m in p))

    # Old equations are multiplied by the one weight. Every new clause
    # or field equation reduces to zero via the old field equations.
    out = [image(p) for p in lines[:first]]
    assert not any(out[old+1:])
    assert max(map(deg, out)) <= cap
    high = 0
    for k, terms in enumerate(steps):
        result = O
        for i, q in terms:
            # Ordinary formal pre-reduction cost of each individual product.
            for m in q:
                h = deg(out[i]) + len(m)
                assert h <= cap
                high = max(h, high)
                # Check one affine multiplication at a time, preserving labels.
                a = out[i]
                for j in m:
                    a = mul(a, table[j])
                result ^= a
        assert result == image(lines[k+first])
        out.append(result)
    assert out[-1] == w
    return high

def check_cover(c):
    """Coordinate subcubes suffice. Return cells by fixed bit mask and values."""
    h = 2*c
    def gates(x):
        f = 1
        forms = []
        for i in range(c):
            g = f & (x >> (2*i))
            f = 1 ^ (g & (x >> (2*i+1)))
            forms.extend((g, f))
        return tuple(forms)

    cells = set()
    for word in range(1 << h):
        mask = 0
        # At stage i the current F is identically one on its chosen
        # subcube, or 1+y_i with y_i free and currently set to one.
        one = True
        for i in range(c):
            x = 1 << (2*i)
            y = x << 1
            if not (word & x):
                mask |= x
                one = True
            elif not one:
                mask |= x >> 1
                one = True
            elif not (word & y):
                mask |= y
            else:
                mask |= x
                one = False
        assert mask.bit_count() == c
        assert one == bool(gates(word)[-1])
        cells.add((mask, word & mask))

    covered = Counter()
    for mask, start in cells:
        free = [1 << i for i in range(h) if not (mask >> i & 1)]
        base = gates(start)
        slope = [tuple(a ^ b for a, b in zip(base, gates(start | v))) for v in free]
        for y in range(1 << c):
            word = start | sum(v for i, v in enumerate(free) if y >> i & 1)
            observed = gates(word)
            for j, a in enumerate(base):
                assert observed[j] == a ^ (sum(s[j] for i, s in enumerate(slope)
                                               if y >> i & 1) % 2)
            covered[word] += 1
    assert len(covered) == 1 << h and max(covered.values()) > 1
    # Odd parity certifies the top coefficient. No weight of degree h-2
    # supported on an affine section can have odd pairing with this wire.
    weight = sum(gates(x)[-1] for x in covered)
    assert weight % 2 == 1
    print('cover', c, len(cells), max(covered.values()), weight)


def relational(sign):
    # The selector equations have a cheap contradiction, but are not
    # a total deterministic gate dictionary on arbitrary signed files.
    rows = fixture(2, 1, sign)[3]
    status, _, _ = read(rows)
    assert status == 'empty'
    n = max(abs(j) for row in rows for j in row)
    last = ONE
    for i, row in enumerate(rows, 1):
        s = bit(n+i)
        f = frozenset(excluded(row))
        equation = times(s, ONE ^ f)
        assert max(map(len, equation)) == 4
        last ^= equation ^ times(s, f) ^ s
    # Last retains one after canceling every term of 1+sum(s).
    assert last == ONE
    choices = sum(all(j < 0 for j in row) for row in rows)
    assert choices >= 2
    good = fixture(2, 0, sign)[3]
    status, word, _ = read(good)
    assert status == 'verified'
    assert not any(all(word[abs(j)] == int(j < 0) for j in row) for row in good)
    print('selectors at zero and on repaired word', sign, choices, 0)


def drop():
    def span(w):
        s = {0}
        for v in w:
            s |= {x ^ v for x in s}
        return s
    for n in [2, 3, 4]:
        s = range(1, 1 << n)
        planes = {frozenset(span(pair)) for pair in combinations(s, 2)}
        cells = {frozenset(span(xs)) for k in range(n+1) for xs in combinations(s, k)}
        nonempty = [(u, v) for u in planes for v in cells if (u & v) - {0}]
        assert all(len(span(u | v)) <= 2*len(v) for u, v in nonempty)
        print('rank drop', n, len(nonempty))


def run(sign, r):
    rows = fixture(2, 1, sign)[3]
    data, stats = compile_trace(rows, r)
    n, old, lines, first = formal(rows, data)
    full = {i: variable(i) for i in range(1, n+1)}
    for op, a, b, c in data['gates']:
        x, y = [full[abs(i)] ^ (I if i < 0 else O) for i in (a, b)]
        full[c] = x ^ y if op == 'xor' else mul(x, y)
    high = max(map(deg, full.values()))
    assert high == r + 2
    print(sign, r, stats, 'composed', high)
    print('two tests', sorted(Counter(deg(w) for w, _ in leaves(
        data['gates'], n, True)).items()))
    hist = Counter()
    result = O
    for w, table in leaves(data['gates'], n):
        h = one_cell(lines, data['steps'], first, old, w, table)
        hist[deg(w), h] += 1
        result ^= w
    assert result == I
    print('one test and replay', sorted(hist.items()))


if __name__ == '__main__':
    drop()
    for i in range(1, 7):
        check_cover(i)
    for s in (0, 1):
        relational(s)
        run(s, 5)
        run(s, 6)
