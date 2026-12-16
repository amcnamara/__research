"""Exact common-table challenge, with the real words retained as a control.

The grid is deliberately too small for the asymptotic union estimate.
Verify directly every moment and incidence law used in these finite tests.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random

from adding_a_local_correction_to_a_public_parity import Cut
from guarding_each_old_clause_against_a_certified_key import (
    Grid, Print, affine_sum, formal_check, inputs,
)


class Stars:
    """Canonical cut coordinates. A bit in position zero negates a sign."""

    def __init__(self, g):
        self.edges = g.edges
        self.vertices = len(g.stars)
        self.rows = {}
        for i, star in enumerate(g.stars):
            row, used = self.reduce(sum(2 << j for j in star), 1 << i)
            if row:
                self.rows[row.bit_length()] = row, used
            else:
                assert i == self.vertices-1 and used == (1 << self.vertices)-1
        assert len(self.rows) == self.vertices-1

    def reduce(self, mask, used=0):
        for pivot in sorted(self.rows, reverse=True):
            if mask >> (pivot-1) & 1:
                row, witness = self.rows[pivot]
                mask ^= row
                used ^= witness
        return mask, used

    def cut_sign(self, mask):
        """Called on the difference of forms in a common residual class."""
        r, a = self.reduce(mask & ~1)
        assert r == 0 and (mask >> 1).bit_count() <= 3
        if a.bit_count() * 2 > self.vertices:
            a ^= (1 << self.vertices)-1
        assert a.bit_count() <= 1
        return (-1)**((a ^ mask) & 1)

    def gram(self, masks):
        """Exact block signatures over the whole dictionary, no eigentolerance."""
        classes = defaultdict(list)
        table = {}
        checks = 0
        for f in sorted(set(masks)):
            r = self.reduce(f & ~1)[0]
            block = classes[r]
            sign = self.cut_sign(f ^ block[0]) if block else 1
            for other in block:
                assert self.cut_sign(f ^ other) == sign * table[other][1]
                checks += 1
            table[f] = r, sign
            block.append(f)
        return table, checks


def spectrum(cut, names):
    """Sign on the tag as a sum of characters, with the common scale 2^h."""
    h = len(cut.nonlinear)
    center = affine_sum(cut.linear, names)
    out = Counter()
    for u in range(1 << h):
        a = sum((-1)**(((u & x).bit_count() + (cut.table >> x)) & 1)
                for x in range(1 << h))
        if a:
            term = center
            for j, i in enumerate(cut.nonlinear):
                if u >> j & 1:
                    term ^= names[i+1]
            out[term] += a
    return {s: c for s, c in out.items() if c}


def vector(spec, gram):
    total = Counter()
    for form, amplitude in spec.items():
        r, sign = gram[form]
        total[r] += sign*amplitude
    return {r: a for r, a in total.items() if a}


def dot(a, b):
    return sum(x * b.get(r, 0) for r, x in a.items())


def check_leaf():
    """Separate local lottery. Do not assume independent legs of a clause."""
    free = [0]*3
    cases = 0
    for s, y in product(product(range(2), repeat=3), repeat=2):
        diff = [j for j, v in enumerate(s) if v]
        for block in diff or [-1]:
            if not any(y) and not diff:
                continue
            choices = set(diff)-{block}
            for zfree in product((0, 1), repeat=len(choices)):
                fixed = dict(zip(sorted(choices), zfree, strict=True))
                z = [fixed.get(j, int(j != block)) for j in range(3)] if diff else [1-r for r in y]
                assert not all(z) and all(s[j] or y[j] or z[j] for j in range(3))
                cases += 1
            if not any(y):
                for i in choices:
                    free[i] += Fraction(1, 8*len(diff))
    assert cases == 223 and free == [Fraction(5,24)]*3
    print("leaf checks", cases, "free probability", free[0])


def control(rng, p, grid):
    tags = [1 + (v << 3) for v in (0, 1, 6, 9, 13, 22, 28, 31)]
    q = p.blocks[0]
    assert all(next(p.coordinates(t))[1] for t in tags)
    active = p.active(rng)
    # Include both data entries at one address. One is always free.
    n = p.n
    mask = rng.getrandbits(n)
    for v in q.data[0]:
        mask |= 1 << (v-1)
    # The first correction reads a tag and a wire pinned on all chosen labels.
    bank = [Cut(mask, (0, p.blocks[1].start), 8)]
    for _ in range(3):
        bank.append(Cut(rng.getrandbits(n), tuple(rng.sample(range(n), 2)), 8))

    free = active[q.data[0][1-active[q.selector[0]]]]
    assert free.bit_length() > grid.edges+1
    masks = {0}
    spectra = []
    realized = Counter()
    for t in tags:
        names = p.substitute(t, active)
        heavy = bank[0]
        assert not any(names[i+1] > 1 for i in heavy.nonlinear)
        correction = names[heavy.nonlinear[0]+1] & names[heavy.nonlinear[1]+1]
        whole = affine_sum(heavy.linear, names) ^ correction
        assert whole & free
        # Replace the one free letter at this tag, on every occurrence.
        adjusted = [None]+[v ^ whole if v & free else v for v in names[1:]]
        assert affine_sum(heavy.linear, adjusted) == correction
        realized[t] = formal_check(p, t, adjusted)
        masks.update(adjusted[1:])
        row = [spectrum(cut, adjusted) for cut in bank]
        for s in row:
            masks.update(s)
        spectra.append(row)
    gram, checks = Stars(grid).gram(masks)
    vs = [[vector(spec, gram) for spec in row] for row in spectra]
    assert all(row[0] == {0:4} for row in vs)
    assert all(dot(v,v) == 16 for row in vs for v in row)
    assert all(sum(dot(a[i], b[i]) for a in vs for b in vs) >= 0 for i in range(4))

    # Every pair used the same signed moment classes. Charge each term once.
    values = [Fraction(sum(dot(x,y) for x,y in zip(a,b,strict=True)),64)
              for a,b in combinations(vs,2)]
    assert max(values) > Fraction(1,8)
    actual = [p.real(t) for t in (0, 255)]
    hits = sum(c(actual[0]) ^ c(actual[1]) for c in bank)
    return hits, len(gram), checks, max(values), sum(realized.values())


def main():
    check_leaf()
    g = Grid.build(3)
    p = Print(8, list(inputs(8)), g)
    results = [control(Random(seed), p, g) for seed in range(30,38)]
    print("bank checks (real hits of four, forms, within-class pairs, maximum correlation, copies)")
    print(*results, sep="\n")
    assert max(x[0] for x in results) >= 3
    assert min(x[0] for x in results) <= 1


if __name__ == "__main__":
    main()
