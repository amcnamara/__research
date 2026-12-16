"""Proper clauses and a simultaneous sign substitution for a key test.

A label is an assignment on the original positions, before attaching a
private contradictory formula to each old clause. A genuinely satisfying
label has exactly one extension. For the certificate test there is also a
formal substitution at other labels. It is not an assignment.
"""

from collections import Counter
from dataclasses import dataclass
from functools import reduce
from itertools import product
from operator import xor
from random import Random

from choosing_a_corrected_cut_from_small_clause_tables import proposal
from forced_public_choices_in_two_activation_halves import ternary
from recovering_a_witness_from_an_unsigned_public_duration import ok, product_gate


@dataclass
class Grid:
    side: int
    stars: tuple
    edges: int

    @classmethod
    def build(cls, r):
        if r < 3:
            raise ValueError("three or more rows")
        # Each cell has a horizontal and a vertical vertex and a rung.
        def edge(i, j, t):
            return 3*((i % r)*r+j % r)+t
        stars = []
        for i, j in product(range(r), repeat=2):
            a, b, c = [edge(i, j, t) for t in range(3)]
            stars.extend(((a, edge(i, j-1, 0), c), (b, edge(i-1, j, 1), c)))
        assert Counter(v for star in stars for v in star) == {e: 2 for e in range(3*r*r)}
        return cls(r, tuple(stars), 3*r*r)

    def bad(self):
        for v, star in enumerate(self.stars):
            for b in product((0, 1), repeat=3):
                if sum(b) % 2 != (v == 0):
                    yield star, b


def inputs(n):
    """A directed implication cycle. Its real words are zero and all ones."""
    assert n >= 3
    for i in range(n):
        for s in (1, -1):
            yield (-i-1, (i+1) % n+1, s*((i+2) % n+1))


def avoid(name, value):
    return -name if value else name


@dataclass
class Block:
    clause: tuple
    start: int
    selector: tuple
    data: tuple
    arms: list


class Print:
    def __init__(self, n, clauses, grid):
        self.tags = n
        self.n = n
        self.grid = grid
        self.rows = []
        self.blocks = []
        for row in clauses:
            self.add(tuple(row))

    def bit(self):
        self.n += 1
        return self.n

    def add(self, row):
        assert len(row) == len(set(map(abs, row))) == 3 and min(map(abs, row)) > 0
        assert max(map(abs, row)) <= self.tags
        u, beta = self.bit(), self.bit()
        self.rows.extend(product_gate(u, -row[0], -row[1], self.n))
        self.rows.extend(product_gate(beta, u, -row[2], self.n))

        def guarded(positive):
            v = self.bit()
            self.rows.extend(ternary((beta, v if positive else -v), self.n))
            return v

        s = tuple(guarded(False) for _ in range(self.grid.edges))
        data = tuple((guarded(False), guarded(False)) for _ in s)
        arms = []
        for star, b in self.grid.bad():
            for a in product((0, 1), repeat=3):
                z = tuple(guarded(True) for _ in range(3))
                for j, e in enumerate(star):
                    self.rows.append((avoid(s[e], a[j]), avoid(data[e][a[j]], b[j]), z[j]))
                t = self.bit()
                self.rows.extend(product_gate(t, beta, z[0], self.n))
                self.rows.append((-t, -z[1], -z[2]))
                arms.append((star, b, a, z, t))
        self.blocks.append(Block(row, u, s, data, arms))

    def coordinates(self, tag):
        for block in self.blocks:
            l, r, s = ((tag >> (abs(v)-1) & 1) ^ (v < 0) for v in block.clause)
            u = int(not (l or r))
            yield u, u * (1-s)

    def real(self, tag):
        """Use the pinned values when the label obeys every old clause."""
        word = bytearray(self.n)
        for i in range(self.tags):
            word[i] = tag >> i & 1
        for q, (u, beta) in zip(self.blocks, self.coordinates(tag), strict=True):
            if beta:
                return None
            word[q.start-1] = u
            for _, _, _, z, _ in q.arms:
                for v in z:
                    word[v-1] = 1
        return int.from_bytes(bytes(sum(b << j for j, b in enumerate(word[i:i+8]))
                                    for i in range(0, len(word), 8)), "little")

    def active(self, rng):
        """One common list of restrictions. Bit zero of a form is its constant.
        Bits 1..edges are hard letters, higher bits are distinct free letters.
        """
        names = [None] * (self.n+1)
        next_letter = self.grid.edges
        def fresh():
            nonlocal next_letter
            next_letter += 1
            return 1 << next_letter
        for q in self.blocks:
            for e, (s, pair) in enumerate(zip(q.selector, q.data, strict=True)):
                a = names[s] = rng.getrandbits(1)
                names[pair[a]] = 1 << (1+e)
                names[pair[1-a]] = fresh()
            for star, b, a, z, t in q.arms:
                diff = [j for j in range(3) if names[q.selector[star[j]]] != a[j]]
                if not diff:
                    for j, e in enumerate(star):
                        names[z[j]] = (1 << (1+e)) | (1-b[j])
                else:
                    block = rng.choice(diff)
                    for j in range(3):
                        names[z[j]] = 0 if j == block else fresh() if j in diff else 1
                names[t] = names[z[0]]
        return names

    def substitute(self, tag, active):
        names = active.copy()
        for i in range(self.tags):
            names[i+1] = tag >> i & 1
        for q, (u, beta) in zip(self.blocks, self.coordinates(tag), strict=True):
            names[q.start] = u
            names[q.start+1] = beta
            if not beta:
                for v in q.selector:
                    names[v] = 0
                for a, b in q.data:
                    names[a] = names[b] = 0
                for _, _, _, z, t in q.arms:
                    for v in z:
                        names[v] = 1
                    names[t] = 0
        assert None not in names[1:]
        return names


def affine_sum(mask, images):
    """The parities are explicit. images has a placeholder in position 0."""
    bits = mask.to_bytes((len(images)+7)//8, "little")
    return reduce(xor, (v for i, v in enumerate(images[1:]) if bits[i//8] >> (i%8) & 1), 0)


def formal_check(p, tag, names):
    """Every nonzero unsatisfied indicator is a forbidden original star."""
    residues = Counter()
    for clause in p.rows:
        a, b, c = (names[abs(v)] ^ (v < 0) for v in clause)
        if 1 in (a, b, c, a^b, b^c, a^c, a^b^c):
            continue  # no common zero
        residues[a,b,c] += 1
    hits = sum(beta for _, beta in p.coordinates(tag))
    expected = Counter({tuple((1 << (e+1)) | y for e,y in zip(star,b,strict=True)): hits
                        for star,b in p.grid.bad()})
    assert residues == expected
    return hits


def canonical(clauses):
    return {tuple(sorted(row, key=abs)) for row in clauses}


def strip(n, clauses):
    """Recognize this numbering by reading the gate clauses and regenerating.

    A successful return exposes the old input and proves a bijective
    projection, without a call to any SAT algorithm.
    """
    pool = canonical(clauses)
    first = {}
    second = {}
    for a, b, c in pool:
        if c > 0:
            first.setdefault(c, set()).add((a, b))
            if b == 1-c:
                second.setdefault(c, set()).add(a)
    for r in range(3, n):
        size = 265*r*r+2
        if size > n-3:
            break
        for count in range(1, (n-3)//size+1):
            # Three outer clauses and one central clause per private arm
            # remain distinct even after canonicalizing all short gates.
            if count * 256*r*r > len(pool) or count * (978*r*r+10) < len(pool):
                continue
            tags = n-count*size
            raw = []
            for u in range(tags+1, n, size):
                left = [(a,b) for a,b in first.get(u, ()) if abs(b) <= tags]
                right = [c for c in second.get(u+1, ()) if abs(c) <= tags]
                if len(left) != 1 or len(right) != 1:
                    break
                row = (*left[0], right[0])
                if len(set(map(abs, row))) != 3:
                    break
                raw.append(row)
            else:
                if canonical(Print(tags, raw, Grid.build(r)).rows) == pool:
                    return tags, raw
    return None


def main():
    grid = Grid.build(3)
    n = 8
    p = Print(n, list(inputs(n)), grid)
    assert all(len(row) == len(set(map(abs, row))) == 3 for row in p.rows)
    words = {t: w for t in range(1 << n) if (w := p.real(t)) is not None}
    assert set(words) == {0, (1 << n) - 1}
    assert all(ok(p.rows, w) for w in words.values())
    rows = list(canonical(p.rows))
    Random(102).shuffle(rows)
    key = proposal(p.n, rows)
    assert key.width() > n and len({key.value(w) for w in words.values()}) == 2
    print("public", p.n, len(rows), "tags", n, "real", len(words), "key width", key.width())
    # A known escape. Jointly reassemble each switched contradiction,
    # using incidence and charge. No truth-table certificate required.
    for vertex, star in enumerate(grid.stars):
        assert sum(v == star for v, _ in grid.bad()) == 4
    assert sum(v == 0 for v in range(len(grid.stars))) % 2
    old, short = strip(p.n, rows)
    assert old == n and canonical(short) == canonical(inputs(n))
    assert strip(p.n, rows[1:]) is None
    assert {w & 1 for w in words.values()} == {0, 1}
    print("recognized cycle", old, "compressed key", proposal(old, short).width())
    # Reordering names also retains exactly two words. This particular
    # syntactic recognition needs the old allocation.
    swap = {1: p.n, p.n: 1}
    moved = [tuple((1 if x>0 else -1)*swap.get(abs(x), abs(x)) for x in row)
             for row in rows]
    assert strip(p.n, moved) is None
    for w in words.values():
        if (w ^ (w >> (p.n-1))) & 1:
            w ^= 1 | (1 << (p.n-1))
        assert ok(moved, w)
    print("new numbering, key width", proposal(p.n, moved).width())

    rng = Random(306)
    a = p.active(rng)
    checks = [formal_check(p, t, p.substitute(t, a)) for t in (0, 255, 1, 212, 42, 85)]
    print("active copies", checks, "star obligations", sum(checks)*8*grid.side**2)


if __name__ == "__main__":
    main()
