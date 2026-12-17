"""Infer a forced switch and recover the pair from signed ternaries alone.

For every actual setting a free input can move along with arbitrarily many
AND outputs. Their unknown slopes are allowed to depend on the word. Rank
of the remaining constraints bounds all these simultaneous translations.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
from unittest.mock import patch

import a_short_public_key_for_the_genuine_signed_pair as scan
import charging_all_displacements_on_two_signed_power_words as control
from charging_all_displacements_on_two_signed_power_words import late
from lifting_a_hidden_flat_in_the_address_sign_test import insert, support


def literal(i, b):
    """Signed name whose truth requires the bit b."""
    return i if b else -i


def pair_info(m):
    pts = list(support(m))
    out = []
    for a, b in combinations(range(3), 2):
        pairs = {((z >> a) & 1, (z >> b) & 1) for z in pts}
        if len(pairs) == 3:
            (x, y), = set(product(range(2), repeat=2)) - pairs
            out.append((a, b, x, y))
    return out


PAIRS = [pair_info(m) for m in range(256)]


def exclusions(tables, only=None):
    # A pair (a,b) cannot be simultaneously true in the signed instance.
    for scope, m in tables.items():
        if only is not None and not any(t in only for t in scope):
            continue
        for j, k, x, y in PAIRS[m]:
            yield literal(scope[j], x), literal(scope[k], y)


def hints(tables):
    # Prioritise one common switch and its other high-degree partner.
    # A wrong guess can only cause a decline.
    degree = Counter(i for edge in exclusions(tables) for i in edge)
    anchors = {abs(a) for a, d in degree.items() if d >= 64}
    around = defaultdict(set)
    for a, b in exclusions(tables, anchors):
        if abs(a) in anchors:
            around[a].add(b)
        if abs(b) in anchors:
            around[b].add(a)
    candidates = set()
    for scope, m in tables.items():
        if m.bit_count() != 7 or not anchors.intersection(scope):
            continue
        bad = (255 ^ m).bit_length()-1
        row = tuple(literal(j, bad >> p & 1) for p, j in enumerate(scope))
        # y AND a = z is witnessed by y,a,not z forbidden and
        # the implications z -> y, z -> a. Count matching pairs first.
        for i, a in enumerate(row):
            if abs(a) in anchors:
                y, z = row[(i+1) % 3], row[(i+2) % 3]
                if -z in around[-a]:
                    candidates.add((a, y, -z))
                if -y in around[-a]:
                    candidates.add((a, z, -y))
    # Keep repetitions of the same two signed inputs with different outputs.
    outputs = defaultdict(set)
    for a, y, z in candidates:
        outputs[a, y].add(z)
    repeated = {key: outs for key, outs in outputs.items() if len(outs) >= 2}
    needles = {abs(y) for _, y in repeated}
    checks = set()
    for a, b in exclusions(tables, needles):
        checks.add((a, b))
        checks.add((b, a))
    partners = defaultdict(dict)
    for (a, y), outs in repeated.items():
        valid = {z for z in outs if (z, -y) in checks}
        if len(valid) >= 2:
            partners[a][y] = valid
    groups = []
    for a, rows in partners.items():
        if len(rows) < 32:
            continue
        for b in around:
            if abs(b) == abs(a):
                continue
            active = {y: outs for y, outs in rows.items() if y in around[b]}
            if len(active) >= 32:
                groups.append((len(active), -b, a, active))
    print("candidates", len(anchors), len(repeated), len(groups),
          sorted(q[:3] for q in groups)[-3:], flush=True)
    return sorted(groups, key=lambda q: (-q[0], q[1], q[2]))


def make():
    # Same original clauses, coefficient choices and polarities as fde560f68.
    stars = control.parity_core()
    old, _ = control.encode(stars[2], control.gram(*stars))
    _, masks = control.measurement()
    data = control.source(control.N, 0, [], [], masks, control.PAD)
    data[0].extend(tuple(i+control.OFFSET if i > 0 else i-control.OFFSET
                         for i in c) for c in old)
    return data


def periods(scope, m, owner, outputs, trigger, mask):
    """Universally check translations on a single conditional truth table.

    No mask value is given. Translate output z with its owner y exactly
    when the signed mask is true. Intersect the stabilizers over both
    values of that bit and all unchanged exterior assignments.
    """
    variables = sorted({owner[t] for t in scope if t in owner})
    extra = set(scope) | {abs(trigger), abs(mask)} | set(map(abs, variables))
    names = sorted(extra)
    changes = set(range(1 << len(variables)))
    for vals in product(range(2), repeat=len(names)):
        word = dict(zip(names, vals))

        def get(t):
            return word[abs(t)] ^ (t < 0)

        if not get(trigger):
            continue
        if any(get(outputs[t]) != get(mask)*get(owner[t]) for t in scope if t in outputs):
            continue
        base = sum(word[i] << j for j, i in enumerate(scope))
        if m >> base & 1:
            for d in list(changes):
                moved = base
                for j, t in enumerate(scope):
                    if t in owner and (t not in outputs or get(mask)):
                        moved ^= ((d >> variables.index(owner[t])) & 1) << j
                if not (m >> moved & 1):
                    changes.remove(d)
    assert 0 in changes and all(x ^ y in changes for x, y in product(changes, repeat=2))
    for e in range(1, 1 << len(variables)):
        if all(not scan.form(e, d) for d in changes):
            yield tuple(abs(variables[j]) for j in support(e))


def certify(tables, trial):
    count, trigger, mask, active = trial
    outputs = {abs(z): z for y in active for z in active[y]}
    owner = {abs(z): y for y, group in active.items() for z in (y, *group)}
    if (len(owner) != count + sum(map(len, active.values()))
            or abs(trigger) in owner or abs(mask) in owner):
        return None
    held = {abs(trigger), abs(mask)}
    local = []
    checked = 0
    for scope, m in tables.items():
        tag, essential, _ = scan.INFO[m]
        if tag == "lin":
            continue
        relevant = {scope[j] for j in essential}
        held.update(t for t in relevant if t not in owner)
        if relevant.intersection(owner):
            local.extend(periods(scope, m, owner, outputs, trigger, mask))
            checked += 1

    # Project homogeneous affine rows to the active inputs AND outputs.
    # As in c732d6876, eliminate other movable sites first. No rank cap
    # or assumption on the values in an actual solution enters this step.
    pivots, bank = {}, {}
    positions = {i: j for j, i in enumerate(sorted(owner))}

    def absorb(line):
        rem = set(line) - held
        while rem:
            i = max((t for t in rem if t not in owner), default=0)
            if not i:
                insert(bank, sum(1 << positions[t] for t in rem))
                return
            if i not in pivots:
                pivots[i] = rem
                return
            rem ^= pivots[i]
    for line in local:
        absorb(line)
    for r, m in tables.items():
        tag, v, _ = scan.INFO[m]
        if tag == "lin":
            absorb(r[i] for i in v)
    gap = count - len(bank)
    print("conditional periods", checked, "local restrictions", len(local),
          "interior pivots", len(pivots), "inputs", count, "outputs", len(outputs),
          "projected rank", len(bank), "lower dimension", gap, flush=True)
    # Every *actual* mask value gives a graph over all input bits. Its
    # intersection with the projected kernel loses at most len(bank).
    return -trigger if gap >= 2 else None


def finish(tables, n, forced):
    # Only actual signed clauses and the inferred literal. The small
    # guarded contradiction has a recognizable signature (c732d6876).
    options = scan.guard(tables)
    print("guard trials", options[:6], len(options), "forced", forced, flush=True)
    assert len(options) == 1
    entries, incident = scan.table_index(tables, n)
    dom = [(1, 1)] * (n+1)
    def pin(t):
        return (0, 1) if t > 0 else (1, 0)

    scan.close(dom, entries, incident, {abs(t): pin(t) for t in (forced, *options)}, True)
    free = [i for i in range(1, n+1) if dom[i] == (1, 1)]
    assert free
    pair = []
    for b in range(2):
        d = dom.copy()
        scan.close(d, entries, incident, {free[0]: (1-b, b)})
        assert all(p ^ q for p, q in d[1:])
        bits = bytearray((n+7)//8)
        for i in range(n):
            bits[i//8] |= d[i+1][1] << (i % 8)
        pair.append(int.from_bytes(bits, "little"))
    assert pair[0] != pair[1]
    return forced, free[0], pair


def read(n, clauses):
    tables = scan.old.tables(clauses)
    trials = hints(tables)
    forced = next(t for trial in trials if (t := certify(tables, trial)) is not None)
    return finish(tables, n, forced)


def signed():
    data = make()
    with patch.object(late, "PAD", control.PAD):
        f, actual = late.circuit(400, source=lambda: data)
    n, rows = f.full()
    truth = f.pair(actual)
    loops = [f.tags[i, i] for i in range(8)]
    del f
    perm, clauses = late.rename(n, rows, Random(847))
    del rows
    truth = [late.relabel(w, perm) for w in truth]
    print("signed", n, len(clauses), flush=True)
    forced, site, pair = read(n, clauses)
    assert set(pair) == set(truth) and late.satisfied(clauses, *pair)
    assert forced == -perm[control.OFFSET+1]
    assert (pair[0] ^ pair[1]) >> (site-1) & 1
    physical = late.packed(pair[0] ^ pair[1], [abs(perm[i]) for i in loops])
    options = [late.chord(late.high(late.H, late.X[z % 8])) for z in range(32)]
    assert physical == options[data[2]]
    print("separating site", site, "true", data[2], "true loop equality", 1,
          "fresh loop equalities", options.count(physical), "of", len(options), flush=True)


if __name__ == "__main__":
    signed()
