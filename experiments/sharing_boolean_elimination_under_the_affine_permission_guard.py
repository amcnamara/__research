"""A shared De Morgan circuit on the signed affine control, with both literal rails.

Sources and every operation are Boolean. XOR is compiled, and neither rank nor
a solver is an input to the resulting network. Truth sets use Python integers
only as a bit-parallel evaluator on the selected inputs.
"""

from collections import Counter, defaultdict
from functools import reduce
from hashlib import sha256
from itertools import product
from math import comb

from check_binary_rank_selectors_on_both_affine_sat_restrictions import (
    decode_corner,
    fixture,
    leaf,
    source_projection,
)


class Gates:
    """One interning table. Even gate names are AND, odd names the De Morgan dual."""

    def __init__(self, n):
        self.n = n
        self.offset = 2 * (n + 1)
        self.parents = []
        self.memo = {}
        self.parities = []
        self.merge = False

    def var(self, i):
        assert 0 <= i < self.n
        return 2 * (i + 1)

    def meet(self, a, b):
        if a > b:
            a, b = b, a
        if (a ^ b) == 1 or a == 0:
            return 0
        if a == 1 or a == b:
            return b
        p = (a, b)
        if p not in self.memo:
            self.memo[p] = self.offset + 2 * len(self.parents)
            self.parents.append(p)
        return self.memo[p]

    def join(self, a, b):
        return 1 ^ self.meet(a ^ 1, b ^ 1)

    def xor(self, a, b):
        if self.merge:
            return self.join(a, b)
        g = self.join(self.meet(a, b ^ 1), self.meet(a ^ 1, b))
        self.parities.append((a, b, g))
        return g

    def all(self, names):
        return reduce(self.meet, names, 1)

    def any(self, names):
        return reduce(self.join, names, 0)

    def args(self, g):
        a, b = self.parents[(g - self.offset) >> 1]
        return a ^ (g & 1), b ^ (g & 1)

    def cone(self, output):
        uses = Counter({output: 1})
        for g in range(self.offset + 2 * len(self.parents) - 1, self.offset - 1, -1):
            if uses[g]:
                uses.update(self.args(g))
        return uses

    def evaluate(self, inputs, universe):
        assert len(inputs) == self.n
        table = [0, universe]
        for x in inputs:
            table.extend((x, universe ^ x))
        for a, b in self.parents:
            y = table[a] & table[b]
            table.extend((y, universe ^ y))
        return table

    def stats(self, output):
        uses = self.cone(output)
        live = sorted(g for g in uses if g >= self.offset)
        counts = {}
        heights = {}
        for g in live:
            a, b = self.args(g)
            counts[g] = 1 + counts.get(a, 0) + counts.get(b, 0)
            heights[g] = 1 + max(heights.get(a, 0), heights.get(b, 0))
        return {
            "binary": len(live),
            "ands": sum(g % 2 == 0 for g in live),
            "input_pairs": len({g // 2 for g in uses if 2 <= g < self.offset}),
            "neg_input": sum(g % 2 for g in uses if 2 <= g < self.offset),
            "shared": sum(uses[g] > 1 for g in live),
            "max_use": max(uses[g] for g in live),
            "height": heights[output],
            "unfolded_bits": counts[output].bit_length(),
        }


def eliminate(d, names, rows):
    """Insert a masked row. Empty basis slots have all zeros. Pivots run high first."""
    basis = {}
    rhs = -1
    contradiction = 0
    for scope, parity, active in rows:
        row = {j: active for j in scope}
        if parity:
            row[rhs] = active
        while row and (i := max(row)) >= 0:
            flag = row[i]
            occupied = basis.get(i, {})
            take = d.meet(flag, occupied.get(i, 0) ^ 1)
            new = {i: d.join(occupied.get(i, 0), flag)}
            residual = {}
            for j in sorted((row.keys() | occupied.keys()) - {i}):
                a, b = row.get(j, 0), occupied.get(j, 0)
                # A new pivot consumes the whole row. An old pivot is reused.
                v = d.join(b, d.meet(take, a))
                r = d.meet(take ^ 1, d.xor(a, d.meet(flag, b)))
                if v:
                    new[j] = v
                if r:
                    residual[j] = r
            basis[i] = new
            row = residual
        contradiction = d.join(contradiction, row.get(rhs, 0))

    def solve(free):
        # The j-th seed bit is used precisely if j is free. Each solution then
        # has equally many seeds, regardless of the set of active rows.
        out = {-1: 1}
        for j in range(1, names + 1):
            p = basis.get(j, {})
            s = (free >> (j - 1)) & 1
            y = d.meet(p.get(j, 0) ^ 1, s)
            for k in sorted(p.keys() - {j}):
                y = d.xor(y, d.meet(p[k], out[k]))
            out[j] = y
        return out

    return 1 ^ contradiction, solve


def compile_packet_solver(names, layout, seeds, *, restore=False, merge=False):
    """Only the 4 bits per published packet are free. Each other bit is one.

    For total SAT on the wider array, conjoin the equality of all remaining
    entries to one. This condition is free only on the restricted array.
    """
    d = Gates(len(layout))
    d.merge = merge
    packets = defaultdict(list)
    clauses = []
    for i, pos in enumerate(layout):
        row = decode_corner(names, pos)
        signed = tuple(abs(lit) for lit in row)
        parity = 1 - (sum(x < 0 for x in row) % 2)
        packets[(signed, parity)].append(d.var(i))
        clauses.append((d.var(i), row))
    eqs = []
    for (scope, p), bits in sorted(packets.items()):
        assert len(bits) == 4
        flag = d.all(bits) ^ 1 if restore else d.any(bits) ^ 1
        eqs.append((scope, p, flag))
    feasible, solve = eliminate(d, names, eqs)
    outputs = []
    for r in seeds:
        word = solve(r)
        ok = d.all(
            d.join(bit, d.any(word[abs(z)] ^ (z < 0) for z in row))
            for bit, row in clauses
        )
        outputs.append((d.meet(feasible, ok), word))
    return d, feasible, outputs


def pattern(words):
    return sum(int(bool(v)) << j for j, v in enumerate(words))


def aligned(wiring, extra=()):
    return [
        pattern([i is not None and (x >> i) & 1 for x in range(1024)] + list(tail))
        for i, tail in zip(wiring, extra or ((),) * len(wiring), strict=True)
    ]


def traces(d, output, table):
    """Project 1496 physical inputs to the ten absence bits.

    For a positive x take maximal literal-consistent F_x. Gate g is accepted
    exactly when the negatives passing g have a match to x in every column.
    """
    U = (1 << 1024) - 1
    X = pattern(leaf(j) for j in range(1024))
    Y = X ^ U
    literals = aligned(range(10))
    for x, y in product(literals, repeat=2):
        if x != y:
            assert all(x1 & y1 & Y for x1, y1 in product((x, x ^ U), (y, y ^ U)))
    assert table[output] & U == X
    live = d.cone(output)
    memo = {}

    def accepted(truth):
        t = truth & Y
        if t not in memo:
            mask = X
            for v in literals:
                if not t & v:
                    mask &= U ^ v
                if not t & (U ^ v):
                    mask &= v
            memo[t] = mask
        return memo[t]

    lost = 0
    total = active = inactive = 0
    peak = (0, 0)
    family = {0}
    for g in sorted(live):
        if g < d.offset:
            assert not (X & table[g] & ~accepted(table[g]))
        elif g % 2 == 0:
            a, b = d.args(g)
            err = accepted(table[a]) & accepted(table[b]) & ~accepted(table[g])
            true_err = err & table[g]
            lost |= true_err
            if true_err:
                family.add(true_err)
            total += err != 0
            active += true_err != 0
            inactive += bool(err and not true_err)
            peak = max(peak, (true_err.bit_count(), g))
    assert lost == X and peak[0] > 0

    def minimum():
        layer = {0}
        for steps in range(len(family)):
            if X in layer:
                return steps
            layer = {u | v for u in layer for v in family}
        raise AssertionError("lost a positive")

    return {
        "active_cover": minimum(),
        "positive": X.bit_count(),
        "negatives": Y.bit_count(),
        "distinct_negative_traces": len(memo),
        "violating_ands": total,
        "true_violations": active,
        "false_only": inactive,
        "largest": peak,
    }


def check_layout():
    host = fixture(0).split_occurrences()
    mapping = source_projection(host)
    layout = sorted(mapping)
    width = 8 * comb(host.names, 3)
    assert (width, host.names, len(layout)) == (211119840, 542, 1496)
    edit = [p for p in layout if mapping[p] == 3]
    assert edit == [57118752, 57118755, 57118757, 57118758]
    tail = []
    for x, digest in [(496, "d182bef666defec5"), (504, "b7854c0d4f98af6e")]:
        image = host.permission_vector(x)
        assert sha256(image).hexdigest().startswith(digest)
        row = [image[i] for i in layout]
        assert image.count(0) == row.count(0)
        tail.append(row)
        del image
    assert [
        i
        for i, j in zip(layout, range(len(layout)), strict=True)
        if tail[0][j] != tail[1][j]
    ] == edit
    extra = [
        [s if p not in edit else (w >> edit.index(p)) & 1 for w in range(16)]
        for p, s in zip(layout, tail[0], strict=True)
    ]
    inputs = aligned([mapping[i] for i in layout], extra)
    assert all(
        (bits >> x) & 1 == r
        for x, row in zip((496, 504), tail, strict=True)
        for r, bits in zip(row, inputs, strict=True)
    )
    return (
        host.names,
        layout,
        width,
        inputs,
        tuple(next(i for i, p in enumerate(layout) if mapping[p] == j) for j in (0, 1)),
    )


def cancellation(d, table, output):
    live = d.cone(output)
    U = (1 << 1024) - 1
    cancel = changed = full = 0
    earliest = None
    reused = set()
    for a, b, g in d.parities:
        assert table[a] ^ table[b] == table[g]
        if min(a, b) <= 1 or g < d.offset or g not in live and g ^ 1 not in live:
            continue
        if g in reused:
            continue
        reused.add(g)
        overlap = table[a] & table[b] & U
        if overlap:
            cancel += 1
            if table[g] & U:
                changed += 1
                full += all(
                    table[a ^ i] & table[b ^ j] & U
                    for i, j in product(range(2), repeat=2)
                )
                if earliest is None:

                    def first(mask):
                        return (mask & -mask).bit_length() - 1

                    earliest = a, b, g, first(overlap), first(table[g] & U)
    return len(reused), cancel, changed, full, earliest


def literal_oracle(names, layout, inputs):
    import z3

    bits = [None] + [z3.Bool(f"b_{i}") for i in range(names)]
    req = []
    for p in layout:
        row = decode_corner(names, p)
        req.append(z3.Or([bits[z] if z > 0 else z3.Not(bits[-z]) for z in row]))
    solver = z3.Solver()
    flags = []
    for m in range(16):
        status = solver.check(
            [c for v, c in zip(inputs, req, strict=True) if not (v >> (1024 + m)) & 1]
        )
        assert status in (z3.sat, z3.unsat)
        flags.append(status == z3.sat)
    return pattern(flags)


def run():
    names, layout, width, inputs, tags = check_layout()
    U = (1 << 1040) - 1
    sat = pattern(leaf(i) for i in range(1024))
    edits = literal_oracle(names, layout, inputs)
    assert edits == 0xCCCC
    print("actual edits", format(edits, "04x"))
    # The seed is fixed in advance. Every computed bit is checked on all 1040 tests.
    for restore in (True, False):
        seed = (1 << names) - 1
        d, feasible, out = compile_packet_solver(
            names, layout, [0, seed], restore=restore
        )
        cover = out[0][0]
        b = d.xor(d.var(tags[0]), d.var(tags[1]))
        top = d.meet(d.join(cover, b), d.join(cover, b ^ 1))
        table = d.evaluate(inputs, U)
        assert table[top] == table[cover]
        assert cancellation(d, table, cover)[:4] == (6207, 312, 99, 38)
        assert (table[feasible] >> 1024) == (0x8000 if restore else 0xFFFE)
        print(
            "restore" if restore else "loosen",
            "XOR gates, cancel, nonconstant, all inputs, example",
            cancellation(d, table, out[0][0]),
            "guard AND count",
            width - len(layout),
        )
        for ok, word in out:
            assert table[ok] & ((1 << 1024) - 1) == sat
            assert table[ok] >> 1024 == (0x8000 if restore else edits)
            for i, pos in enumerate(layout):
                clause = decode_corner(names, pos)
                truth = inputs[i]
                for z in clause:
                    truth |= table[word[abs(z)]] ^ (U if z < 0 else 0)
                assert table[ok] & ~truth == 0
            print("verified", format(table[ok] >> 1024, "04x"), d.stats(ok))
        basic = traces(d, cover, table)
        wrapped = traces(d, top, table)
        extra_gates = d.stats(top)["binary"] - d.stats(cover)["binary"]
        assert (basic["active_cover"], wrapped["active_cover"], extra_gates) == (
            8,
            1,
            9,
        )
        assert basic["largest"][0] == 132 and wrapped["largest"][0] == 362
        print("feasible", format(table[feasible] >> 1024, "04x"), "trace", basic)
        print("one-sided wrapping", extra_gates, wrapped)
        del d, table, out
    d, feasible, [(ok, _)] = compile_packet_solver(names, layout, [0], merge=True)
    table = d.evaluate(inputs, U)
    assert table[feasible] & ((1 << 1024) - 1) == (1 << 1024) - 1
    assert table[ok] & ((1 << 1024) - 1) == 0
    print(
        "union relaxation errors",
        ((table[feasible] ^ sat) & ((1 << 1024) - 1)).bit_count(),
        ((table[ok] ^ sat) & ((1 << 1024) - 1)).bit_count(),
    )


if __name__ == "__main__":
    run()
