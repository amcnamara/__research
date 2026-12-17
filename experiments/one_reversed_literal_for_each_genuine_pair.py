"""A common signed ordering for 32 old formulas on the small protected walk.

The sign of one literal changes from an unsatisfiable reference. All 32
modified prints have actual pairs. This finite control has small fields
and short polynomials. It does not test the asymptotic concentration.
"""
from collections import Counter, defaultdict
from dataclasses import replace
from fractions import Fraction
from itertools import combinations, product
from random import Random

from checking_eight_equal_gains_on_the_signed_public_diagonal import (
    PAD, X, circuit, calibrated, relabel, rename,
    parity, satisfied,
)
from reading_a_free_suffix_after_the_hidden_odd_powers import (
    B, constraints, group, product_gate, ternary,
)
from an_excluded_address_on_one_signed_literal import printed, implied


START = 9 + B
BANKS = [range(START + i, START + j) for i, j in ((0, 4), (4, 8), (8, 10))]
CHOICES = tuple(product(*BANKS))


def indices(t):
    x, y, z = (u - b[0] for u, b in zip(t, BANKS, strict=True))
    return x + 4 * y + 16 * z


def old(t, substitute=None):
    """Return the unedited clauses and the solution after the edit at t.

    For a proposed substituted address, change the first answer in each
    five-share sum, then restore the physical answer name itself. A test
    of that name can use the second share instead, with the original
    first answer exposed and the same aggregate.
    """
    rows = list(group(9))
    flags = range(START + 10, START + 15)
    last = flags[-1]
    rng = Random(505)
    u = indices(t)
    z = u if substitute is None else substitute
    word = X[z & 7] | ((z >> 3) << 6) | sum(1 << (v - 1) for v in t)
    rows.extend((-a, -b, -c) for a, b, c in CHOICES)

    def value(i):
        return (word >> (abs(i) - 1) & 1) ^ (i < 0)

    def small(*clause):
        rows.extend(ternary(clause, PAD))

    def wire(kind, a, b=None):
        nonlocal last, word
        last += 1
        if kind == "xor":
            rows.extend((s * a, v * b, -s * v * last)
                        for s, v in product((1, -1), repeat=2))
            bit = value(a) ^ value(b)
        elif kind == "and":
            rows.extend(product_gate(last, a, b, PAD))
            bit = value(a) & value(b)
        elif kind == "copy":
            small(last, -a)
            small(-last, a)
            bit = value(a)
        else:
            assert kind == "constant"
            small(last if a else -last)
            bit = a
        word |= bit << (last - 1)
        return last

    def total(terms):
        first, *rest = terms
        for other in rest:
            first = wire("xor", first, other)
        return first

    for bank in BANKS:
        for a, b in combinations(bank, 2):
            small(-a, -b)
        # Exactly one. At most one is imposed separately, so use XOR.
        small(total(bank))
    for j, tap in enumerate((1, 2, 3, 7, 8)):
        small(-flags[j], 9)
        bit = (0, 1, 0, 1, 0)[j]
        bank = BANKS[j // 2]
        mask = sum(2 << (v - START) for v in bank if (v - bank[0]) >> bit & 1)
        shares = [rng.getrandbits(11) for _ in range(4)]
        for a in shares:
            mask ^= a
        shares.append(mask)
        ends = []
        for a in shares:
            p = wire("constant", a & 1)
            for i in range(10):
                p = (wire("xor", p, START + i) if a >> (i + 1) & 1
                     else wire("copy", p))
            ends.append(p)
        toggle = ((u ^ z) >> j & 1) << (ends[0] - 1)
        word ^= toggle
        out = total([flags[j], *ends])
        word ^= toggle
        assert value(out) == value(tap)
        small(-out, tap)
        small(out, -tap)

    pairs = {(a, b): wire("and", a, b) for a, b in combinations(range(1, 7), 2)}
    for row in constraints(6, X):
        assert (0, 0) not in row
        small(-total([b if not a else pairs[a, b] for a, b in row]))
    assert last <= PAD
    for v in range(last + 1, PAD + 1):
        small(-v)
    if substitute is None:
        assert [c for c in rows if not any(map(value, c))] == [tuple(-v for v in t)]
    return rows, word, z, last


def fixed():
    for seed in range(400, 500):
        case = circuit(seed, source=lambda: old(CHOICES[0]))
        if case is not None:
            return case[0]
    raise AssertionError



def recover(p):
    """Use the signs in singleton scopes directly. No generator data."""
    simple = {s: ((255 ^ b).bit_length() - 1)
              for s, b in p.tables.items() if b.bit_count() == 7}
    counts = Counter(c for s in simple for c in combinations(s, 2))
    block = {s: b for s, b in simple.items()
             if all(counts[c] > 1 for c in combinations(s, 2))}
    votes = Counter((i, b >> j & 1) for s, b in block.items()
                    for j, i in enumerate(s))
    selected = [s for s, b in block.items() if any(
        votes[i, b >> j & 1] < votes[i, 1 - (b >> j & 1)] for j, i in enumerate(s))]
    assert len(selected) == 1
    values = {i: int(votes[i, 1] > votes[i, 0]) ^ (i not in selected[0])
              for i in {v for s in block for v in s}}
    # Try signed pins in order of how many local consequences they have.
    # The scope tests work on the original public names in p's order.
    sides = (170, 204, 240)
    strength = Counter()
    adj = defaultdict(list)
    for scope, allowed in p.tables.items():
        for i, sh in zip(scope, sides, strict=True):
            adj[i].append(scope)
            if allowed.bit_count() != 6:
                continue
            for b in (0, 1):
                m = allowed & (sh if b else sh ^ 255)
                if m and m.bit_count() == 2:
                    strength[i, b] += 1
    for attempt, ((i, b), _) in enumerate(strength.most_common(), 1):
        if i in values:
            continue
        a = dict(values)
        a[i] = b
        pending = list(p.tables)
        while pending:
            scope = pending.pop()
            allowed = p.tables[scope]
            for t, sh in zip(scope, sides, strict=True):
                if t in a:
                    allowed &= sh if a[t] else sh ^ 255
            if not allowed:
                break
            for t, sh in zip(scope, sides, strict=True):
                if t not in a and (not allowed & sh or not allowed & (sh ^ 255)):
                    a[t] = int(bool(allowed & sh))
                    pending.extend(adj[t])
        else:
            if len(a) != len(p.names):
                continue
            x = sum(v << (t - 1) for t, v in a.items())
            u = sum(parity(x & c) << j for j, c in enumerate(p.projection))
            v, = [v for v, fibre in p.fibres.items() if u in fibre]
            return p.physical(v & -v), a, attempt
    raise ValueError("no completed early assignment")


def reverse(row, name):
    assert name in map(abs, row)
    return tuple(-i if abs(i) == name else i for i in row)


def check():
    f = fixed()
    n, rows = f.full()
    perm, clauses = rename(n, rows, Random(847))
    del rows
    index = {frozenset(abs(perm[v]) for v in t): t for t in CHOICES}
    places = {}
    for i, c in enumerate(clauses):
        t = index.get(frozenset(map(abs, c)))
        if t:
            assert t not in places and set(c) == {-perm[v] for v in t}
            places[t] = i
    assert len(places) == 32
    print("signed reference", n, len(clauses), "edits", len(places), flush=True)
    changes, actual = {}, {}
    # The full parser computes the same quotient as the calibration.
    # Renumbering the exterior before elimination only shrinks its workspace.
    first = CHOICES[0]
    row = places[first]
    clauses[row] = reverse(clauses[row], abs(perm[first[0]]))
    p = printed(n, clauses)
    clauses[row] = reverse(clauses[row], abs(perm[first[0]]))
    law = calibrated(p.groups, p.vectors, 2)
    assert law and len(p.groups) == 8  # the asymptotic size guard would decline
    print("public projection", len(p.names), p.vectors, flush=True)
    ids = {v: i for i, v in enumerate(p.names, 1)}
    observed = Counter()
    for t in CHOICES:
        k = places[t]
        c = clauses[k]
        clauses[k] = reverse(c, abs(perm[t[0]]))
        _, word, z, _ = old(t)
        a, b = (relabel(w, perm) for w in f.pair(word))
        assert satisfied(clauses, a, b)
        actual[z] = a.to_bytes((n + 7) // 8, "little")
        tables = p.tables.copy()
        for j in places.values():
            triple = sorted(clauses[j], key=abs)
            scope = tuple(ids[abs(v)] for v in triple)
            mask = 255 ^ (1 << sum((v < 0) << i for i, v in enumerate(triple)))
            before = tables[scope]
            assert mask.bit_count() == before.bit_count() == 7
            assert not implied(mask) and not implied(before)
            for sh in (170, 204, 240, 85, 51, 15):
                assert implied(mask & sh) == implied(before & sh)
            tables[scope] = mask
        assert sum(tables[s] != p.tables[s] for s in tables) == 2 * (t != first)
        mask, recovered, trial = recover(replace(p, tables=tables))
        assert parity((a ^ b) & mask)
        assert all(recovered[i] == at(actual[z], v) for v, i in ids.items())
        observed[trial] += 1
        changes[z] = sum(parity((a ^ b) & g) << r for r, g in enumerate(p.groups))
        clauses[k] = c
    print("actual pairs", sorted(Counter(changes.values()).items()), "full scan", observed, flush=True)
    assert set(changes) == set(range(32)) and set(changes.values()) == set(p.vectors)
    check_tables(p, perm, changes, law, actual, f)


def at(bits, v):
    return bits[(v - 1) // 8] >> ((v - 1) % 8) & 1


def check_tables(p, perm, changes, law, actual, f):
    prev = 0
    rates = Counter()
    for mask, a in enumerate(law.cdf):
        for v in p.vectors:
            rates[v] += (a - prev) * parity(v & mask)
        prev = a
    assert len(set(rates.values())) == 1
    size = 1 << law.width
    print("calibrated physical rate", Fraction(2 * rates[p.vectors[0]] + size - prev, 2 * size))
    raw = {abs(v): i for i, v in enumerate(perm[1:], 1)}
    # On the raw address chains only the first eight source columns
    # are used. All other exterior readings, except the source and
    # its direct copies, therefore equal those of the target variant.
    assert all(r < 512 for r in f.R)
    downstream = set(range(1, 9))
    for i, (op, args) in f.ops.items():
        if op == "fix" or all(abs(t) in downstream for t in args):
            downstream.add(i)
    reject = {}
    lengths = Counter()
    copies = 0
    for name in p.names:
        i = raw[name]
        if i <= PAD:
            u = i
        else:
            op, args = f.ops[i]
            u = args[0] if op == "copy" and 1 <= args[0] <= PAD else 0
            if u:
                copies += 1
            else:
                assert i in downstream
        for lit in (name, -name):
            out = set(p.exclusions(lit))
            lengths[len(out)] += 1
            if u:
                key = u, int(lit == perm[i])
                reject.setdefault(key, set()).update(out)
            for z, bits in actual.items():
                if at(bits, name) == (lit > 0):
                    assert changes[z] not in out
    print("literal trials by exclusions", sorted(lengths.items()), "copies", copies)
    count = 0
    for t, z in product(CHOICES, range(32)):
        word = old(t, z)[1]
        for i in range(1, PAD + 1):
            assert changes[z] not in reject[i, word >> (i - 1) & 1], (t, z, i)
            count += 1
    print("true-literal tests on sources", count, "all physical trials", len(p.names) * 32**2)


if __name__ == "__main__":
    check()
