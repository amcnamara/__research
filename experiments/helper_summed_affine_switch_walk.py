"""One-site heat baths after exact helper elimination in a conditioned XOR-path reference."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random, SystemRandom

from affine_path_uniform_filter import guarded
from reading_one_affine_path_syndrome import (
    column_degree_and_rank, evidence, loss, parity_odds, syndrome_word, truth,
)


def coin(probability, rng):
    return int(rng.randrange(probability.denominator) < probability.numerator)


class CollapsedLaw:
    """Ordered signed old triples with one switch and one eliminated guard helper per row."""

    def __init__(self, rows, epsilon, calibration=None):
        self.rows = list(rows)
        if not self.rows or any(len(r) != 3 or len(set(map(abs, r))) != 3 or 0 in r for r in self.rows):
            raise ValueError("expected a nonempty list of proper old triples")
        self.usage = defaultdict(list)
        for row in self.rows:
            for lit in row:
                self.usage[abs(lit)].append(row)
        self.sites = sorted(self.usage)
        self.epsilon = F(epsilon)
        if not 0 < self.epsilon < 1:
            raise ValueError("expected a strictly positive failure penalty below one")
        if calibration is None and len(self.rows) % 32:
            raise ValueError("the registered guarded frontend has 32 dividing its old row count")
        self.r = len(self.rows)//32 if calibration is None else calibration
        self.a = (1+self.epsilon)/2

    def counts(self, word):
        h = c = v = 0
        for first, b, d in self.rows:
            head = not truth(first, word)
            tail = not (truth(b, word) or truth(d, word))
            h += head
            c += tail
            v += head and tail
        return h, c, v

    def factor(self, row, word, switch):
        h, b, c = row
        return (self.epsilon if switch and not truth(h, word) else 1) + (
            self.epsilon if not (truth(b, word) or truth(c, word)) else 1)

    def weight(self, word, switch):
        h, c, v = self.counts(word)
        if switch:
            return 2**len(self.rows)*self.epsilon**v*self.a**(h+c-2*v)
        return 2**len(self.rows)*self.epsilon**self.r*self.a**c

    def switch_one(self, word):
        h, _, v = self.counts(word)
        odds = self.epsilon**(v-self.r)*self.a**(h-2*v)
        return odds/(1+odds)

    def bit_one(self, site, word, switch):
        if site not in self.usage:
            raise ValueError("site is not an old variable")
        mask = 1 << (site-1)
        w0, w1 = (prod(self.factor(row, x, switch) for row in self.usage[site])
                  for x in (word & ~mask, word | mask))
        return F(w1, w0+w1)

    def run(self, cap, rng=None):
        """Start independently fair on each old site with switch zero and check at every visit."""
        rng = SystemRandom() if rng is None else rng
        word = sum(rng.randrange(2) << (v-1) for v in self.sites)
        switch = 0
        for step in range(cap+1):
            v = loss(self.rows, word)
            if 16*v < len(self.rows) or step == cap:
                return word, switch, v, step
            j = rng.randrange(len(self.sites)+1)
            if j == len(self.sites):
                switch = coin(self.switch_one(word), rng)
            else:
                site = self.sites[j]
                mask = 1 << (site-1)
                word = (word & ~mask) | (coin(self.bit_one(site, word, switch), rng) << (site-1))


def quartet_rows(n, reordered=0):
    if n < 3 or not 0 <= reordered <= n:
        raise ValueError("expected a cycle and a valid count of reordered quartets")
    rows = []
    for i in range(n):
        x, b, c = i+1, n+i+1, n+(i+1) % n+1
        for sb, sc in product((-1, 1), repeat=2):
            row = (x, sb*b, sc*c)
            rows.append((row[1], row[0], row[2]) if i < reordered else row)
    return rows


def quartet_masses(n, reordered, epsilon):
    a = (1+epsilon)/2
    theta = a*a*epsilon
    normal = n-reordered
    return (epsilon**(n//8)*2**normal*(1+a*a)**reordered,
            a**(2*reordered)*(1+theta)**normal*(1+epsilon)**reordered)


def reference_draw(n, reordered, epsilon, rng):
    """Exact complete compatible syndrome of the selected homogeneous reference."""
    if n % 8:
        raise ValueError("registered quartet sizes are multiples of eight")
    rows = quartet_rows(n, reordered)
    a = (1+epsilon)/2
    z0, z1 = quartet_masses(n, reordered, epsilon)
    switch = coin(z1/(z0+z1), rng)
    word = rng.getrandbits(n) << n
    for j in range(n):
        if j < reordered:
            odds = epsilon if switch else a*a
        else:
            odds = a*a*epsilon if switch else F(1)
        word |= (1-coin(odds/(1+odds), rng)) << j
    word |= switch << (2*n)
    for j, (head, b, c) in enumerate(rows):
        zero = epsilon if switch and not truth(head, word) else 1
        one = epsilon if not (truth(b, word) or truth(c, word)) else 1
        word |= coin(F(one, zero+one), rng) << (2*n+1+j)
    native = guarded(rows, 2*n, n//8)
    return word, syndrome_word(native, word)


def local_tables():
    atoms = checks = 0
    for s in product((-1, 1), repeat=3):
        rows = [tuple((i+1)*b for i, b in enumerate(s)), (-2, 3, -1)]
        native = guarded(rows, 3, 1)
        for epsilon in (F(1, 16), F(2, 7)):
            model = CollapsedLaw(rows, epsilon, 1)
            for w, y in product(range(8), range(2)):
                direct = 0
                for helpers in range(4):
                    full = w | (y << 3) | (helpers << 4)
                    score = loss(native, full)
                    code = syndrome_word(native, full)
                    assert code.bit_count() == 3*len(native)+4*score
                    direct += epsilon**score
                    atoms += 1
                assert model.weight(w, y) == direct
                assert model.switch_one(w) == model.weight(w, 1)/(model.weight(w, 0)+model.weight(w, 1))
                for site in model.sites:
                    mask = 1 << (site-1)
                    m0, m1 = model.weight(w & ~mask, y), model.weight(w | mask, y)
                    assert model.bit_one(site, w, y) == m1/(m0+m1)
                    checks += 1
    return atoms, checks


def main():
    atoms, changes = local_tables()
    rng = Random(513729)
    compared = 0
    n = 8
    for reordered in (0, 3, n):
        rows = quartet_rows(n, reordered)
        e = F(1, 32)
        a = (1+e)/2
        model = CollapsedLaw(rows, e)
        direct = [0, 0]
        for h in range(1 << n):
            w = h | (rng.getrandbits(n) << n)
            db = reordered-(h & ((1 << reordered)-1)).bit_count()
            da = n-reordered-(h >> reordered).bit_count()
            assert model.counts(w) == (4*da+2*reordered, n-reordered+2*db, da+db)
            for y in range(2):
                direct[y] += model.weight(w, y)/(2**(4*n)*a**(n-reordered))
                compared += 1
        assert direct == list(quartet_masses(n, reordered, e))
        native = guarded(rows, 2*n, n//8)
        constraints = evidence(native)
        assert column_degree_and_rank(constraints, 7*len(native)) == 7*len(native)-(6*n+1)
        for _ in range(12):
            w, code = reference_draw(n, reordered, e, rng)
            assert all((code & row).bit_count() % 2 == rhs for row, rhs in constraints)
            assert code.bit_count() == 3*len(native)+4*loss(native, w)
    for sector in (0, 1):
        epsilon = parity_odds(F(1, 2**96), sector)**4
        model = CollapsedLaw(quartet_rows(8), epsilon)
        w = 255 ^ 3
        assert model.counts(w)[2] == 2 and model.switch_one(w) <= epsilon**(8//8)
        assert model.bit_one(1, w, 0) == F(1, 2)
    runs = []
    for reordered in (0, 64):
        rows = quartet_rows(64, reordered)
        assert max(Counter(abs(v) for r in rows for v in r).values()) == 8
        model = CollapsedLaw(rows, F(1, 2**356))
        w, y, v, step = model.run(1000, rng)
        assert loss(rows, w) == v
        runs.append((reordered, v, step))
    print(f"{atoms} guarded syndrome atoms, {changes} literal old-site conditionals, "
          f"{compared} collapsed quartet cells and 36 compatible full-reference draws")
    print("Seeded 64-quartet results (reordered, final native loss, updates)", runs)


if __name__ == "__main__":
    main()
