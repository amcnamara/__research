"""Finite checks for two binary quadratic outputs under arbitrary affine couplings."""

from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, product
from random import Random


def parity(x):
    return x.bit_count() % 2


def bits(mask):
    while mask:
        term = mask & -mask
        yield term.bit_length()-1
        mask ^= term


def rank(rows):
    basis = {}
    for v in rows:
        while v:
            i = v.bit_length()-1
            if i not in basis:
                basis[i] = v
                break
            v ^= basis[i]
    return len(basis)


class Forms:
    def __init__(self, n):
        self.n = n
        self.pairs = list(combinations(range(n), 2))
        self.fours = list(combinations(range(n), 4))
        self.unit = {p: 1 << i for i, p in enumerate(self.pairs)}
        self.quad = {p: 1 << i for i, p in enumerate(self.fours)}

    def edge(self, i, j):
        return self.unit.get(tuple(sorted((i, j))), 0)

    def value(self, form, x):
        return sum(((x >> i) & (x >> j) & 1) for i, j in
                   (self.pairs[k] for k in bits(form))) % 2

    def wedge_columns(self, b):
        columns = []
        for i, j in self.pairs:
            col = 0
            for u in bits(b):
                k, l = self.pairs[u]
                if i not in (k, l) and j not in (k, l):
                    col |= self.quad[tuple(sorted((i, j, k, l)))]
            columns.append(col)
        return columns

    def transpose_vars(self, form, i, j):
        # Pull back along the transvection x_i -> x_i + x_j, on polar forms.
        result = form
        for k in range(self.n):
            if form & self.edge(i, k):
                result ^= self.edge(j, k)
        return result

    @lru_cache(None)
    def polar_rows(self, form):
        rows = [0]*self.n
        for k in bits(form):
            i, j = self.pairs[k]
            rows[i] |= 1 << j
            rows[j] |= 1 << i
        return tuple(rows)


def image(columns, x):
    result = 0
    for j in bits(x):
        result ^= columns[j]
    return result


def orbits(space):
    """Classify ordered polar pairs by GL(input) and GL(output) generator orbits."""
    n = space.n
    count = 1 << len(space.pairs)
    generators = [[space.transpose_vars(b, i, j) for b in range(count)]
                  for i in range(n) for j in range(n) if i != j]
    templates = {'affine': (0, 0)}
    if n >= 2:
        templates['dependent-2'] = (space.edge(0, 1), 0)
    if n >= 3:
        templates['common-factor'] = (space.edge(0, 1), space.edge(0, 2))
    if n >= 4:
        xy, zw = space.edge(0, 1), space.edge(2, 3)
        xz, yw = space.edge(0, 2), space.edge(1, 3)
        xw, yz = space.edge(0, 3), space.edge(1, 2)
        templates.update({'dependent-4': (xy ^ zw, 0), 'dual': (xy, xz ^ yw),
                          'split': (xy, zw), 'field': (xz ^ yw, xw ^ yz ^ yw)})
    names = {}
    for name, template in templates.items():
        assert template not in names
        names[template] = name
        queue = deque([template])
        while queue:
            b, c = queue.popleft()
            neighbors = [(c, b), (b, b ^ c)]
            neighbors.extend((g[b], g[c]) for g in generators)
            for bc in neighbors:
                if bc not in names:
                    names[bc] = name
                    queue.append(bc)
                else:
                    assert names[bc] == name
    return names


def check_small(n):
    s = Forms(n)
    count = 1 << len(s.pairs)
    points = range(1 << n)
    full = (1 << (1 << n))-1
    names = orbits(s)
    assert len(names) == count**2
    linear = [sum(parity(v & x) << x for x in points) for v in points]
    tables = [[sum(s.value(b, x) << x for x in points) ^ l for l in linear] for b in range(count)]
    ranks = [rank(s.polar_rows(b)) for b in range(count)]
    bad_cases = field_operators = variants = 0
    for b in range(count):
        wedge = s.wedge_columns(b)
        for c in range(count):
            nonzero = bool(image(wedge, c))
            label = names[b, c]
            triple = sorted((ranks[b], ranks[c], ranks[b ^ c]))
            assert nonzero == (label in ('split', 'field'))
            if nonzero:
                assert triple == ([2, 2, 4] if label == 'split' else [4, 4, 4])
            if label == 'dual':
                assert triple == [2, 4, 4]
            if label == 'common-factor':
                assert triple == [2, 2, 2]
            if label == 'field':
                bcols, ccols = s.polar_rows(b), s.polar_rows(c)
                inverse = {image(bcols, x): x for x in points}
                t = [inverse[col] for col in ccols]
                assert all(image(t, image(t, x)) ^ image(t, x) ^ x == 0 for x in points)
                field_operators += 1
            missed = False
            for g, h in product(tables[b], tables[c]):
                fibers = (g & h, (full ^ g) & h, g & (full ^ h), full ^ (g | h))
                if nonzero:
                    assert all(parity(m) for m in fibers)
                elif 0 in fibers:
                    missed = True
                variants += 1
            assert missed != nonzero
            bad_cases += missed
    return Counter(names.values()), variants, bad_cases, field_operators


def check_general(rng):
    """Compute the entire kernel of C -> B wedge C, also for sampled changes of basis."""
    checks = 0
    by_rank = Counter()
    for n in range(4, 15):
        s = Forms(n)
        for r in range(2, n+1, 2):
            initial = sum(s.edge(i, i+1) for i in range(0, r, 2))
            for trial in range(4):
                b = initial
                for _ in range(3*n if trial else 0):
                    i, j = rng.sample(range(n), 2)
                    b = s.transpose_vars(b, i, j)
                assert rank(s.polar_rows(b)) == r
                wedge = s.wedge_columns(b)
                nullity = len(s.pairs)-rank(wedge)
                assert nullity == (2*n-3 if r == 2 else 5 if r == 4 else 1)
                assert image(wedge, b) == 0
                by_rank[r] += 1
                checks += 1
    return checks, by_rank


def solve_columns(cols, target):
    pivots = {}
    for j, v in enumerate(cols):
        x = 1 << j
        while v:
            k = v.bit_length()-1
            if k not in pivots:
                pivots[k] = (v, x)
                break
            w, y = pivots[k]
            v, x = v ^ w, x ^ y
    assert len(pivots) == len(cols)
    x = 0
    while target:
        w, y = pivots[target.bit_length()-1]
        target, x = target ^ w, x ^ y
    return x


def check_witness(rng):
    """Choose common isotropic planes, build affine-coupled block charts and lift solutions."""
    space = Forms(4)
    positive = [(b, c) for b in range(64) for c in range(64) if image(space.wedge_columns(b), c)]
    frames = {}
    for b, c in positive:
        first = 1
        second = next(x for x in range(2, 16)
                      if not parity(space.polar_rows(b)[0] & x)
                      and not parity(space.polar_rows(c)[0] & x))
        basis = [first, second]
        for x in (1, 2, 4, 8):
            if rank(basis + [x]) > len(basis):
                basis.append(x)
        inputs = [image(basis, x) for x in range(16)]
        q = [space.value(b, x) | (space.value(c, x) << 1) for x in inputs]
        for d in range(16):
            parity_sum = 0
            for x in range(4):
                xy = x << 2
                col1 = q[xy] ^ q[xy | 1] ^ (d & 3)
                col2 = q[xy] ^ q[xy | 2] ^ (d >> 2)
                assert q[xy] ^ q[xy | 1] ^ q[xy | 2] ^ q[xy | 3] == 0
                parity_sum ^= rank((col1, col2)) == 2
            assert parity_sum == 1
        frames[b, c] = q
    systems = 0
    for n in range(1, 12):
        for _ in range(12):
            q = [frames[rng.choice(positive)] for _ in range(n)]
            lin = [rng.randrange(1 << (2*n)) for _ in range(4*n)]
            target = rng.randrange(1 << (2*n))
            def evaluate(words):
                result = target
                for j, word in enumerate(words):
                    result ^= (q[j][word] << (2*j)) ^ image(lin[4*j:4*j+4], word)
                return result
            cols, words = [], []
            for i in range(n):
                mask = (1 << (2*i+2))-1
                for x in range(0, 16, 4):
                    new = [(q[i][x] ^ q[i][x | (1 << j)]) << (2*i) ^ lin[4*i+j]
                           for j in range(2)]
                    if rank([col & mask for col in cols + new]) == 2*i+2:
                        words.append(x)
                        cols.extend(new)
                        break
                assert len(words) == i+1
            u = solve_columns(cols, evaluate(words))
            answer = [x | ((u >> (2*j)) & 3) for j, x in enumerate(words)]
            assert evaluate(answer) == 0
            systems += 1
    return len(frames), systems


if __name__ == '__main__':
    rng = Random(62318)
    stats = [check_small(n) for n in range(5)]
    counts = sum((r[0] for r in stats), Counter())
    kernels, by_rank = check_general(rng)
    frames, systems = check_witness(rng)
    print(sum(counts.values()), 'ordered polar pairs in dimensions 0..4;', dict(counts))
    print(sum(r[1] for r in stats), 'linear perturbations, all targets tested;',
          sum(r[2] for r in stats), 'pairs with holes;', sum(r[3] for r in stats), 'field operators')
    print(kernels, 'complete wedge kernels in dimensions 4..14 with rank profile', dict(by_rank))
    print(frames, 'four-space isotropic pivot frames, 16 offsets each;', systems, 'coupled systems solved')
