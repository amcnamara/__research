"""Native two-plus-one Fano stars, their exact winding draw, and an independent edge proposal."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, prod
from random import Random

from check_thermal_fano_released_ports import native_probability, native_star
from gram_on_a_linear_nae_core import copy
from perfect_fano_winding import (
    coherent_endpoint_counts, corrected_boundary, correction_weights, grid_row, half_words, integer_weights,
)
from shared_fano_nae_exteriors import fails, wire_packets
from thermal_fano_released_ports import BITS, ReleasedPortLaw, TableLaw, ternary_products


def loss(p, q, r, exterior):
    x, y, z, w = exterior
    rows = ((p, x, y), (p, z, w), (q, x, z), (q, y, w), (r, x, w), (r, y, z))
    return sum(a == b == c for a, b, c in rows)


def factors(t, contacts):
    """Enumerate all sibling values, choices of contacts and partial private pins."""
    tables, profiles = set(), 0
    for chosen in combinations(range(4), contacts):
        private = sorted(set(range(4))-set(chosen))
        for q, r in product(BITS, repeat=2):
            for pins in product((None, 0, 1), repeat=len(private)):
                fields = []
                for p in BITS:
                    weights = []
                    for wire in product(BITS, repeat=contacts):
                        weight = 0
                        for bits in product(BITS, repeat=len(private)):
                            if all(pin is None or val == pin for val, pin in zip(bits, pins)):
                                ext = dict(zip(chosen, wire)) | dict(zip(private, bits))
                                n = loss(p, q, r, [ext[j] for j in range(4)])
                                weight += t.numerator**n*t.denominator**(6-n)
                        weights.append(weight)
                    divisor = gcd(*weights)
                    fields.append(tuple(w//divisor for w in weights))
                tables.add(tuple(fields))
                profiles += 1
    return tables, profiles


def all_field_controls():
    profiles = inequalities = products_checked = 0
    for t in (F(1, 256), F(1, 8), F(1, 2), F(3, 5), F(7, 8)):
        double, n = factors(t, 2)
        single, m = factors(t, 1)
        profiles += n*m
        bound = t
        for _ in range(3):
            bound = (1+bound)**2/4
        for (a, b), (c, d) in product(double, single):
            low = [a[i//2]*c[i%2] for i in range(8)]
            high = [b[i//2]*d[i%2] for i in range(8)]
            def quadratic(i, j):
                return low[i]*low[j], low[i]*high[j]+high[i]*low[j], high[i]*high[j]
            columns = [quadratic(i, 7-i) for i in range(4)]
            for values in zip(*columns):
                assert 2*max(values) <= sum(values)
                inequalities += 4
            for z in BITS:
                diagonal, off = quadratic(z, 6+z), quadratic(2+z, 4+z)
                c0, c1, c2 = (bound.numerator*o-bound.denominator*v for v, o in zip(diagonal, off))
                # Exact nonnegativity of c0+c1*lambda+c2*lambda² on every positive field.
                assert min(c0, c2) >= 0 and (c1 >= 0 or c1*c1 <= 4*c0*c2)
                products_checked += 1
    return profiles, inequalities, products_checked


def wired(k, signs=None):
    edges = [((i, 4), ((i+1)%k, 4)) for i in range(k)]
    edges += [((i, 5), (i+k//2, 5)) for i in range(k//2)]
    signs = [1]*len(edges) if signs is None else signs
    return wire_packets(k, [(v, w, s) for (v, w), s in zip(edges, signs)]), {137*i+copy(1, 0) for i in range(k)}


def homogeneous(k):
    rows, release = wired(k)
    groups, touches, degree, body = native_star(rows, release)
    fixed, pins = dict.fromkeys(body-release, 0), {}
    for i in range(k):
        p = 137*i+copy(1, 0)
        for v in (copy(3, 0), copy(4, 0), copy(1, 2), copy(1, 3)):
            fixed[137*i+v] = 1
        assert all(not fails(row, fixed | {p: b}) for b in BITS for row in touches[p])
        for packet in groups[p]:
            private = [v for v in packet.outside if degree[v] == 1]
            values = (0, 0, 1, 1) if len(private) == 4 else (0, 1)
            pins.update(zip(private, values))
    return rows, ReleasedPortLaw(rows, fixed, pins, F(1, 8))


def transfer(h, r):
    states = tuple(product(BITS, repeat=2))
    return [[sum((h[4*a+2*c+z]*h[4*b+2*d+z])**r for z in BITS) for c, d in states] for a, b in states]


def twisted(g, half):
    def multiply(a, b):
        return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]
    value = [[int(i == j) for j in range(4)] for i in range(4)]
    while half:
        if half % 2:
            value = multiply(value, g)
        g = multiply(g, g)
        half //= 2
    return sum(value[i][j] for i, j in enumerate((0, 2, 1, 3)))


def native_costs():
    expected = (137, 88, 200, 200, 200, 200, 88, 137)
    matrices = [transfer(expected, r) for r in (1, 2)]
    bounds = []
    for g in matrices:
        (a, b), (c, d) = [(g[j][0]+g[j][3], g[j][1]+g[j][2]) for j in (0, 1)]
        scale = 1 << 48
        root = isqrt(scale**2*((a-d)**2+4*b*c))
        bounds.append(tuple(F(a+d, 2)+F(root+i, 2*scale) for i in BITS))
    (a, b), (c, d) = bounds
    assert F(109073, 100000)**2 < 8*c/b**2 <= 8*d/a**2 < F(109074, 100000)**2
    configs = literals = 0
    for k in (4, 6, 8):
        rows, law = homogeneous(k)
        recorded = []
        for star in law.stars:
            x, y = next(q for q in star.contacts if len(q) == 2)
            z, = next(q for q in star.contacts if len(q) == 1)
            table = [star.table[tuple(dict(zip((x, y, z), word))[v] for v in star.scope)]
                     for word in product(BITS, repeat=3)]
            integers = integer_weights(table)
            assert tuple(x//gcd(*integers) for x in integers) == expected
            selected = [row for row in rows if star.port in tuple(map(abs, row)) or
                        any(len(set(p.outside).intersection(map(abs, row))) == 2 for p in star.group)]
            assert len(selected) == 26
            free = ({v for p in star.group for v in p.outside}-{x, y, z}-law.pins.keys()) | {star.port}
            for word, weight in zip(product(BITS, repeat=3), table):
                exterior = law.fixed | law.pins | dict(zip((x, y, z), word))
                total = 0
                for hidden in product(BITS, repeat=len(free)):
                    full = exterior | dict(zip(sorted(free), hidden))
                    total += law.t**sum(fails(row, full) for row in selected)
                    literals += 1
                assert total == weight
            recorded.append((x, y, z))
        edges = law.boundary.sites
        inputs = [[edges.index(v) for v in triple] for triple in recorded]
        masses = [prod(expected[4*((w >> i) & 1)+2*((w >> j) & 1)+((w >> z) & 1)] for i, j, z in inputs)
                  for w in range(1 << len(edges))]
        for i in range(len(edges)):
            assert 2*sum(v for w, v in enumerate(masses) if (w >> i) & 1) == sum(masses)
        partition, square = (twisted(g, k//2) for g in matrices)
        assert sum(masses) == partition and sum(v*v for v in masses) == square
        moment = F(len(masses)*square, partition**2)
        if k == 4:
            assert moment == F(536614396080081299488, 363316352260451370561)
        configs += len(masses)
    moment = F(8**64*twisted(matrices[1], 64), twisted(matrices[0], 64)**2)
    assert 67284 < moment < 67285
    return configs, literals, float(moment)


def signed_controls():
    rng = Random(61399)
    atoms = interiors = pairs = defects = 0
    for k in (4, 6):
        for t in (F(1, 8), F(3, 5)):
            rows, released = wired(k, [rng.choice((-1, 1)) for _ in range(3*k//2)])
            groups, _, degree, body = native_star(rows, released)
            flips = {v: rng.randrange(2) for v in body | degree.keys()}
            transformed = [tuple((-v if flips[abs(v)] else v) for v in row) for row in rows]
            rng.shuffle(transformed)
            fixed = {v: rng.randrange(2) for v in body-released}
            pins = {v: rng.randrange(2) for v in degree if degree[v] == 1 and rng.randrange(3) == 0}
            z, = [v for p in groups[min(released)] if sum(degree[v] == 2 for v in p.outside) == 1
                  for v in p.outside if degree[v] == 2]
            if k == 6:
                pins[z] = rng.randrange(2)
            law = ReleasedPortLaw(transformed, fixed, pins, t)
            partition = law.relative_partition(F(1, 8), F(1, 32), rng)
            for method in (lambda: law.sample_exact(rng), lambda: law.sample(F(1, 8), rng)):
                for _ in range(3):
                    word = method()
                    assert all(word[v] == b for v, b in (fixed | pins).items())
                    assert native_probability(law, word, partition) == t**sum(fails(r, word) for r in transformed)/partition
                    atoms += 1
            for star in law.stars:
                if len(star.scope) == 3:
                    complementary = ternary_products(star.table)
                    assert 2*max(complementary) <= sum(complementary)
                s = {v for p in star.group for v in p.outside}
                raw = [r for r in transformed if star.port in tuple(map(abs, r)) or
                       any(len(set(p.outside).intersection(map(abs, r))) == 2 for p in star.group)]
                assert len(raw) == 26
                free = sorted((s-set(star.scope)-pins.keys()) | {star.port})
                boundary = {v: rng.randrange(2) for v in star.scope}
                total = 0
                for bits in product(BITS, repeat=len(free)):
                    word = fixed | pins | boundary | dict(zip(free, bits))
                    total += t**sum(fails(r, word) for r in raw)
                    interiors += 1
                assert total == star.table[tuple(boundary[v] for v in star.scope)]
            law_b = law.boundary
            for _ in range(16):
                state = law_b.coherent_mask(rng.randrange(1 << len(law_b.sites)))
                w = law_b.weight(state)
                for i, j in combinations(range(len(law_b.sites)), 2):
                    changed = state ^ (1 << (2*i)) ^ (1 << (2*j))
                    assert law_b.weight(changed)*t**6 <= w
                    defects += 1
            for star in law.stars:
                if len(star.scope) != 3:
                    continue
                a, b = next(q for q in star.contacts if len(q) == 2)
                i, j = (law_b.sites.index(v) for v in (a, b))
                r = t
                for _ in range(3):
                    r = (1+r)**2/4
                ext = rng.randrange(1 << len(law_b.sites)) & ~((1 << i) | (1 << j))
                weights = [law_b.weight(law_b.coherent_mask(ext | (x << i) | (y << j))) for x, y in product(BITS, repeat=2)]
                cross = weights[0]*weights[3]/(weights[1]*weights[2])
                assert min(cross, 1/cross) <= r
                pairs += 1
    return atoms, interiors, pairs, defects


def finite_correction():
    # Small nonproduct boundary, with the same two-endpoint and rounding implementation.
    tab = {(0, 0): F(2), (0, 1): F(3), (1, 0): F(4), (1, 1): F(2)}
    law = TableLaw([((1, 2), tab), ((1,), {(0,): F(2), (1,): F(1)}),
                    ((2,), {(0,): F(1), (1,): F(3)})], {}, F(1, 8), 3)
    class Tape:
        def __init__(self, sequence):
            self.tape = iter(sequence)
        def getrandbits(self, n):
            return next(self.tape)
    tapes = 0
    three = TableLaw(law.tables+[((3,), {(0,): F(4), (1,): F(3)})], {}, F(1, 8), 4)
    for model, width in ((law, 2), (three, 3)):
        n, grid = 2*len(model.sites), 1 << width
        index_counts = Counter(raw*n//grid for raw in range(grid))
        for state in half_words(model):
            counts = Counter(model.step(state, width, Tape(tape)) for tape in product(range(grid), repeat=3))
            direct = grid_row(model, state, width, [index_counts[i] for i in range(n)])
            assert counts == Counter({s: m for s, m in direct.items() if m})
            tapes += grid**3
    double_step = Counter()
    for tape in product(range(4), repeat=6):
        state = law.step(0, 2, Tape(tape[:3]))
        double_step[law.step(state, 2, Tape(tape[3:]))] += 1
    assert coherent_endpoint_counts(law, 2, 2) == [double_step[law.coherent_mask(i)] for i in range(4)]
    # At finer precision the correction is genuine, nonconstant and positive.
    endpoint = coherent_endpoint_counts(law, 150, 9)
    bits = 4
    residual = correction_weights(law, endpoint, bits)
    target = [law.weight(law.coherent_mask(u)) for u in range(4)]
    for i in range(4):
        identity = F(2**bits-1, 2**bits)*F(endpoint[i], sum(endpoint))+F(1, 2**bits)*F(residual[i], sum(residual))
        assert identity == target[i]/sum(target)
    assert all(residual) and len(set(residual)) > 1
    class Branch(Random):
        def __init__(self, rare):
            super().__init__(141+rare)
            self.first = int(not rare)
        def getrandbits(self, k):
            if self.first is not None:
                assert k == bits
                choice, self.first = self.first, None
                return choice
            return super().getrandbits(k)
    for rare in BITS:
        out = corrected_boundary(law, 150, 9, bits, Branch(rare))
        assert out.keys() == {1, 2}
    rows, physical = homogeneous(4)
    kept = next(c for c in physical.stars[0].contacts if len(c) == 2)
    frozen = {v: 0 for v in physical.boundary.sites if v not in kept}
    model = physical.boundary.repin(frozen)
    counts = coherent_endpoint_counts(model, 150, 12)
    residual = correction_weights(model, counts, bits)
    partition = model.relative_partition(F(1, 8), F(1, 16), Random(8))
    for word in range(4):
        true = model.weight(model.coherent_mask(word))/partition
        identity = F(2**bits-1, 2**bits)*F(counts[word], sum(counts))+F(1, 2**bits)*F(residual[word], sum(residual))
        assert 0 < true == identity
    for rare in BITS:
        boundary = corrected_boundary(model, 150, 12, bits, Branch(rare))
        full = physical.complete(boundary, None, Random(38+rare))
        assert all(full[v] == b for v, b in frozen.items())
        assert native_probability(physical, full, partition) == physical.t**sum(fails(row, full) for row in rows)/partition
    return tapes, 4**6, 8, 4


if __name__ == "__main__":
    print("Raw profile pairs, all-field winding inequalities and cross-odds quadratics", all_field_controls(), flush=True)
    print("Enumerated boundary words, literal hidden fillings and moment at 128 blocks", native_costs(), flush=True)
    print("Named full words, signed hidden fillings, conditional pairs and defect repairs", signed_controls(), flush=True)
    print("Padded step tapes, two-step tapes, residual identities and forced draws", finite_correction(), flush=True)
