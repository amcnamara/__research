"""One coded CNF at a time. The reader sees only bounded joint probabilities."""
from fractions import Fraction as F
from itertools import product
from math import sqrt
from random import Random
import sys

from weak_literal_advice import Field, interpolate, polynomial_roots
from controlled_sweeps_across_mounted_copy_cycles import CASES, source, words, bad
from sampling_a_prefix_through_shared_coherent_memory import original_scores
from quantum_source_fingerprint import fwht


def parity(v):
    return v.bit_count() & 1


def compile_tags(rows, field, k):
    """Fresh tag sites and uniquely pinned wires. Preserve every old clause."""
    clauses, gates = [], []
    pins = k+1, k+2, k+3
    for x in product((0, 1), repeat=3):
        if any(x):
            clauses.append(tuple((v, 1-b) for v, b in zip(pins, x)))
    for row in rows:
        keep = tuple(dict.fromkeys(row))
        if len(set(v for v, _ in keep)) < len(keep):
            # The only such case in the fixture is a tautology.
            continue
        clauses.append(keep+tuple((p, 1) for p in pins[:3-len(keep)]))

    def xor(u, v):
        c = pins[-1]+1+len(gates)
        gates.append((u, v))
        for i, j in product((0, 1), repeat=2):
            clauses.append(((u, 1-i), (v, 1-j), (c, i ^ j)))
        return c

    tags = []
    for x in range(field.q):
        for mask in range(field.q):
            c = pins[0]
            for j in range(k):
                if parity(mask & field.power(x, j)):
                    c = xor(c, j+1)
            tags.append(xor(c, pins[1]))
    assert all(len(set(u for u, _ in row)) == len(row) == 3 for row in clauses)

    def extend(coefs):
        reg = [0, *coefs, 0, 0, 0]
        for u, v in gates:
            reg.append(reg[u] ^ reg[v])
        assert all(reg[name] == parity(a & field.evaluate(coefs, x))
                   for name, (x, a) in zip(tags, product(range(field.q), repeat=2)))
        return reg
    return clauses, tags, extend


class Marginals:
    """Finitely supported output laws, with consistent adverse additive errors."""
    def __init__(self, regs, limit, error):
        self.limit, self.error = limit, error
        self.n, self.calls, self.width = len(regs), 0, 0
        self.masks = [sum(row[j] << i for i, row in enumerate(regs))
                      for j in range(len(regs[0]))]

    def __call__(self, event):
        self.calls += 1
        pairs = sorted(set(event))
        width = len(set(i for i, _ in pairs))
        self.width = max(self.width, width)
        assert width <= self.limit
        mask = (1 << self.n)-1
        for i, b in pairs:
            mask &= self.masks[i] if b else ~self.masks[i]
        sign = (-1)**(sum(i+b for i, b in pairs) % 2)
        return max(0, min(1, F(mask.bit_count(), self.n)+sign*self.error))


def recover(field, k, tags, query, schedule, p, scale=1):
    """Try all binary prefixes of one scheduled sequence, without the target.

    Finite case uses scale one. The general choice and error bound are in the
    proof. Always require the exact multiplicity score of each returned root.
    """
    q = field.q
    answer, widths, seen = set(), [], {}
    for j in range(len(schedule)):
        for w in product((0, 1), repeat=j):
            prefix = tuple(zip(schedule[:j], w))
            weight = query(prefix)
            if weight < p/2:
                continue
            signs = []
            for tag in tags:
                r = 1-2*F(query(prefix+((tag, 1),)), weight)
                signs.append(min(1, max(-1, r)))
            table = []
            for offset in range(0, len(tags), q):
                spectrum = fwht(signs[offset:offset+q])
                vals = [int(max(0, F(z*scale, q))) for z in spectrum]
                table.append({i: m for i, m in enumerate(vals) if m})
            key = tuple(tuple(row.items()) for row in table)
            if key not in seen:
                degree, poly = interpolate(table, k, field)
                seen[key] = {coefs for coefs in polynomial_roots(poly, k, field)
                             if max(coefs) <= 1 and
                             sum(row.get(field.evaluate(coefs, x), 0)
                                 for x, row in enumerate(table)) > degree}
            answer.update(seen[key])
        widths.append(len(answer))
    return answer, widths


def trials(physical):
    k, field, goal = 6, Field(19), 35
    q = field.q
    coefs = tuple(goal >> j & 1 for j in range(k))
    ref = [field.evaluate(coefs, x) for x in range(q)]
    scores = []
    ys = [[c ^ a ^ field.table[x][b] for x, c in enumerate(ref)]
          for a, b in product(range(q), repeat=2)]
    for j in range(3):
        sub = [y for y in ys if y[:j] == ref[:j]]
        prob = [F(sum(y[x] == ref[x] for y in sub), len(sub)) for x in range(q)]
        score = sum(sqrt(v/q) for v in prob)
        assert (score > sqrt(k-1)) == (j == 2)
        scores.append((len(sub), sum(prob)/q, score))
    print("true prefix against sqrt(5)", scores)
    p, width = F(1, 256), 9
    for mode in CASES:
        rows = source(3, mode)
        clauses, tags, extend = compile_tags(rows, field, k)
        def passes(reg):
            return all(any(reg[i] == b for i, b in row) for row in clauses)
        actual = original_scores(rows, mode, k) if physical else None
        for x in words(k):
            assert passes(extend(x)) == (not bad(rows, x))
            if physical:
                assert passes(extend(x)) == (not actual[x])
        regs = []
        for idx, y in enumerate(ys):
            # The non-tag registers see each old word four times. Every
            # old bit is fair, and the gate values are recomputed from it.
            old = goal ^ (idx % 64)
            reg = extend(tuple(old >> j & 1 for j in range(k)))
            for tag, (x, a) in zip(tags, product(range(q), repeat=2)):
                reg[tag] = parity(a & y[x])
            regs.append(reg)
        assert sum(map(passes, regs)) == int(mode != "none")
        assert all(sum(reg[i] for reg in regs) == 128 for i in range(1, k+1))
        # Both full symbols at two distinct points span the entire error.
        fixed = [tags[x*q+(1 << bit)] for x in range(2) for bit in range(4)]
        draws = [fixed+[fixed[0]]]
        rng = Random(61)
        draws.extend(rng.choices(tags, k=width) for _ in range(8))
        calls, all_hits = 0, []
        for i, schedule in enumerate(draws):
            query = Marginals(regs, width, p/(128*width))
            found, widths = recover(field, k, tags, query, schedule, p, scale=2)
            assert query.width <= width
            calls += query.calls
            if not i:
                assert {sum(b << j for j, b in enumerate(x)) for x in found} == set(range(32, 36))
                assert not any(widths[:-1])
            verified = {x for x in found if passes(extend(x))}
            if mode == "none":
                assert not verified
            elif verified:
                assert verified == {coefs}
            all_hits.append(coefs in found)
        print(mode, "sites/clauses", len(regs[0])-1, len(clauses),
              "fixed/random", int(all_hits[0]), sum(all_hits[1:]), "calls", calls)
        assert any(all_hits[1:])


if __name__ == "__main__":
    trials("--physical" in sys.argv)
