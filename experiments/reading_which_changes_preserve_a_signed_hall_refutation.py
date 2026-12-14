"""Replay the public Hall certificate using independent radix-four exponents."""

import json
from collections import defaultdict
from itertools import combinations


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def replay(rows, proof):
    require(
        all(
            len(row) == 3
            and all(type(x) is int and x != 0 for x in row)
            and len({abs(x) for x in row}) == 3
            for row in rows
        ),
        "clause",
    )
    names = sorted({abs(x) for row in rows for x in row})
    renumber = {k: (j + 1) for j, k in enumerate(names)}
    original = len(names)
    signed = [[renumber[abs(x)] * (1 if x > 0 else -1) for x in row] for row in rows]
    pad = proof["pad"]
    require(type(pad) is int and 0 < abs(pad) <= original, "pad")
    depth = [0] * (original + 1)
    for kind, x, y, z in proof["gates"]:
        require(
            all(type(q) is int for q in (x, y, z))
            and z == len(depth)
            and 0 < abs(x) < z
            and 0 < abs(y) < z
            and abs(x) != abs(y),
            "unordered gate",
        )
        dep = max(depth[abs(x)], depth[abs(y)])
        if kind == "xor":
            signed.extend([(x, y, -z), (x, -y, z), (-x, y, z), (-x, -y, -z)])
        else:
            require(kind == "and" and abs(pad) not in (abs(x), abs(y)), "and")
            signed.extend([(-x, -y, z), (x, -z, pad), (y, -z, pad)])
            dep += 1
        depth.append(dep)
    m = len(depth) - 1

    # Reverse the naming in the polynomial ring. Two bits per exponent.
    def name(x):
        require(type(x) is int and 0 < x <= m, "factor")
        return 1 << (2 * (m - x))

    polys = [set()]
    unit = {(0, 0)}
    for clause in signed:
        terms = unit
        for x in clause:
            a = name(abs(x))
            nxt = {(d + 1, w + a) for d, w in terms}
            terms = nxt ^ terms if x > 0 else nxt
        polys.append(terms)
    for x in range(1, m + 1):
        a = name(x)
        polys.append({(1, a), (2, 2 * a)})
    charged = 0
    actual = 0
    for i, line in enumerate(proof["steps"]):
        require(bool(line), "empty step")
        nxt = set()
        charged -= 1
        for j, mask in line:
            require(type(j) is int and 0 <= j < len(polys) and bool(mask), "reference")
            for mon in mask:
                z = len(mon)
                require(z <= 3, "multiplier")
                w = sum(name(x) for x in mon)
                charged += 1 + z
                for d, u in polys[j]:
                    require(d + z <= 3, ("degree", i, j))
                    actual = max(actual, d + z)
                    nxt ^= {(d + z, u + w)}
        polys.append(nxt)
    require(proof["steps"] and polys[-1] == unit, "conclusion")
    return (
        len(rows),
        original,
        len(signed) - len(rows),
        m,
        max(depth),
        len(proof["steps"]),
        charged,
        actual,
    )


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b


def echelon(rows):
    pivots = {}
    for word in rows:
        while word:
            k = word.bit_length()
            if k not in pivots:
                pivots[k] = word
                break
            word ^= pivots[k]
    return list(pivots.values())


def kernel(direction, stats, proof):
    """Constraint rows on an axiom edit. Discard only after charging overflows."""
    n, _, new, m, _, _, _, _ = stats
    lines = [{}] + direction + [{}] * (new + m)
    assert len(direction) == n
    touched = 0
    high = set()
    for line in proof["steps"]:
        acc = defaultdict(int)
        for j, mask in line:
            if 1 <= j <= n:
                touched |= 1 << (j - 1)
            for q in mask:
                for v, z in lines[j].items():
                    if len(v) + len(q) > 3:
                        high.add(z)
                    else:
                        acc[tuple(sorted((*v, *q)))] ^= z
        lines.append({v: z for v, z in acc.items() if z})
    return touched, echelon(high), echelon(high | set(lines[-1].values()))


def used(constraints):
    z = 0
    for w in constraints:
        z |= w
    return z


def shared(rows):
    names = sorted({abs(x) for r in rows for x in r})
    order = {a: i + 1 for i, a in enumerate(names)}
    tags = {}
    deltas = []
    for r in rows:
        cnt = defaultdict(int)
        for k in range(1, 4):
            for S in combinations(r, k):
                t = tuple(sorted(abs(x) for x in S))
                b = 1 << tags.setdefault(t, len(tags))
                terms = [()]
                for x in r:
                    if x in S:
                        continue
                    v = [(*mon, order[abs(x)]) for mon in terms]
                    terms = v if x < 0 else terms + v
                for mon in terms:
                    cnt[tuple(sorted(mon))] ^= b
        deltas.append(cnt)
    return deltas, list(tags)


def occurrence_rows(rows, st, tr, x):
    """All linear constraints on subsets of occurrences of physical name x."""
    ids = sorted({abs(j) for row in rows for j in row})
    ranks = {k: j + 1 for j, k in enumerate(ids)}
    positions = []
    changes = []
    for i, row in enumerate(rows):
        if x not in row and -x not in row:
            changes.append({})
            continue
        terms = [()]
        for j in row:
            if abs(j) == x:
                continue
            new = [(*a, ranks[abs(j)]) for a in terms]
            terms = new + terms if j > 0 else new
        changes.append({tuple(sorted(t)): 1 << len(positions) for t in terms})
        positions.append(i)
    _, early, every = kernel(changes, st, tr)
    return positions, early, every


def edit_report(rows, proof):
    """Return zero-based slots, but actual physical names. Verify first."""
    st = replay(rows, proof)
    result = {"stats": st}
    for d in (2, 3):
        # Formal dummy variable zero is not among the proof variables.
        changes = [{(0,) * d: 1 << i} for i in range(len(rows))]
        touched, high, all_rows = kernel(changes, st, proof)
        result[f"degree{d}"] = [len(high), len(all_rows)]
        relevant = used(all_rows)
        result[f"free{d}"] = [i for i in range(len(rows)) if not ((relevant >> i) & 1)]
    result["touched"] = touched.bit_count()

    # Let every old slot disappear independently by setting its polynomial
    # to zero. Test all correlated deletions that keep the numbering fixed.
    names = sorted({abs(x) for row in rows for x in row})
    ranks = {k: j + 1 for j, k in enumerate(names)}
    changes = []
    for i, row in enumerate(rows):
        terms = [()]
        for x in row:
            new = [(*a, ranks[abs(x)]) for a in terms]
            terms = new + terms if x > 0 else new
        changes.append({tuple(sorted(t)): 1 << i for t in terms})
    _, early, every = kernel(changes, st, proof)
    relevant = used(every)
    result["drop"] = [len(early), len(every), relevant.bit_count()]
    result["drop_free"] = [j for j in range(len(rows)) if not ((relevant >> j) & 1)]

    axes, tags = shared(rows)
    _, early, every = kernel(axes, st, proof)
    relevant = used(every)
    multi = sum(1 << i for i, t in enumerate(tags) if len(t) > 1)
    # Dimension of the intersection with purely linear equations.
    forced = len(every) - len(echelon([w & multi for w in every]))
    zeros = {S[0] for i, S in enumerate(tags) if len(S) == 1 and relevant >> i & 1}
    leftover = sum(1 for j in bits(relevant) if zeros.isdisjoint(tags[j]))
    result["polarity"] = [len(tags), len(early), len(every), forced, len(zeros), leftover]
    if len(zeros) == forced and not leftover:
        result["fixed"] = sorted(zeros)
    return result


def drop(proof, q, deleted):
    """Replace deleted axiom references by line zero, shift the rest."""
    remap = [0]
    remain = 0
    for j in range(q):
        if j in deleted:
            remap.append(0)
        else:
            remain += 1
            remap.append(remain)

    def shifted(i):
        return remap[i] if i <= q else i - len(deleted)

    return dict(proof, steps=[[[shifted(i), w] for i, w in step] for step in proof["steps"]])


if __name__ == "__main__":
    from argparse import ArgumentParser
    from pathlib import Path

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("clauses", type=Path)
    parser.add_argument("trace", type=Path)
    parser.add_argument("--edits", action="store_true")
    options = parser.parse_args()
    inputs = json.loads(options.clauses.read_text())
    trace = json.loads(options.trace.read_text())
    print(json.dumps((edit_report if options.edits else replay)(inputs, trace)))
