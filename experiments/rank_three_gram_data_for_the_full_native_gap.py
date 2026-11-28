"""Exact native Boolean boundary costs and rational Gram data for the NAE compiler."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


SIGNS = (-1, 1)
WIRE = ((2, -3, -4), (1, -3, -6), (1, -2, 5), (1, -4, -5), (1, -2, 6))


def vector(entries, denominator=1):
    return tuple(Fraction(x, denominator) for x in entries)


FRAME = tuple(vector(v, 3) for v in (
    (3, 0, 0), (1, 2, 2), (1, 2, -2), (1, -2, 2), (0, 3, 0), (0, 0, 3)))
E = FRAME[0]
LAST = tuple(vector(row, 3) for row in ((1, -2, -2), (2, -1, 2), (-2, -2, 1)))
SHORT_LAST = tuple(vector(row, 15) for row in ((5, -2, -14), (-10, -11, -2), (-10, 10, -5)))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def diagonal(y, z):
    return ((1, 0, 0), (0, y, 0), (0, 0, z))


def apply(matrix, v):
    return tuple(dot(row, v) for row in matrix)


def fail(row, assignment):
    signs = {assignment[abs(lit)]*(1 if lit > 0 else -1) for lit in row}
    return int(len(signs) == 1)


class Compiler:
    def __init__(self, source_sites):
        self.vectors = {i: E for i in range(1, source_sites+1)}
        self.rows = []
        self.wire_interior = []
        self.ports = []
        self.negative_hubs = []

    def fresh(self, v):
        site = len(self.vectors)+1
        self.vectors[site] = v
        return site

    def wire(self, start, matrix):
        frame = tuple(apply(matrix, v) for v in FRAME)
        assert self.vectors[start] == frame[0]
        end = self.fresh(frame[1])
        internal = [self.fresh(v) for v in frame[2:]]
        sites = [start, end, *internal]
        self.rows.extend(tuple(sites[abs(lit)-1]*(1 if lit > 0 else -1) for lit in row)
                         for row in WIRE)
        self.wire_interior.extend(internal)
        self.ports.append(end)
        return end

    def work(self, a, b, c):
        w1 = self.wire(a, diagonal(-1, -1))
        w2 = self.wire(b, diagonal(-1, 1))
        middle = self.wire(c, diagonal(1, -1))
        w3 = self.wire(middle, LAST)
        assert [self.vectors[v] for v in (w1, w2, middle, w3)] == [
            vector(row, 9) for row in ((3, -6, -6), (3, -6, 6), (3, 6, -6), (-7, 4, -4))]
        self.rows.append((w1, w2, w3))

    def signed_row(self, row):
        hubs = []
        for lit in row:
            if lit > 0:
                hubs.append(lit)
            else:
                y = self.fresh(E)
                self.negative_hubs.append(y)
                self.work(-lit, -lit, y)
                hubs.append(y)
        self.work(*hubs)

    def direct_row(self, row, short_uniform=False):
        signs = tuple(1 if lit > 0 else -1 for lit in row)
        if len(set(signs)) == 1:
            a, b, c = map(abs, row)
            if short_uniform:
                second = self.wire(b, diagonal(1, 1))
                middle = self.wire(c, diagonal(-1, -1))
                last = self.wire(middle, SHORT_LAST)
                assert self.vectors[last] == vector((-3, -4, 0), 5)
                self.rows.append((a, second, last))
            else:
                self.work(a, b, c)
            return
        majority = max(SIGNS, key=signs.count)
        a, b = [abs(lit) for lit, sign in zip(row, signs) if sign == majority]
        c, = [abs(lit) for lit, sign in zip(row, signs) if sign != majority]
        first = self.wire(a, diagonal(1, 1))
        second = self.wire(b, diagonal(-1, -1))
        last = self.wire(c, diagonal(1, -1))
        self.rows.append((first, second, -last))

    def projected_costs(self, public):
        # Eliminate actual native row tables, without replacing a wire by its intended truth table.
        return project(self.rows, self.wire_interior+self.ports+self.negative_hubs, public)


def project(rows, elimination_order, public):
    factors = []
    for row in rows:
        scope = tuple(sorted({abs(lit) for lit in row}))
        factors.append((scope, {vals: fail(row, dict(zip(scope, vals)))
                                for vals in product(SIGNS, repeat=len(scope))}))
    for v in elimination_order:
        incident = [(scope, table) for scope, table in factors if v in scope]
        assert incident
        factors = [(scope, table) for scope, table in factors if v not in scope]
        boundary = sorted({j for scope, _ in incident for j in scope if j != v})
        sums = {}
        for vals in product(SIGNS, repeat=len(boundary)):
            word = dict(zip(boundary, vals))
            costs = []
            for sign in SIGNS:
                word[v] = sign
                costs.append(sum(table[tuple(word[i] for i in scope)] for scope, table in incident))
            sums[vals] = min(costs)
        factors.append((boundary, sums))
    assert {j for scope, _ in factors for j in scope} == set(public)
    result = {}
    for vals in product(SIGNS, repeat=len(public)):
        word = dict(zip(public, vals))
        result[vals] = sum(table[tuple(word[i] for i in scope)] for scope, table in factors)
    return result


def check_gram(rows, vectors):
    """Recover each fair six-word law and check it reproduces the signed Gram exactly."""
    assert all(dot(v, v) == 1 for v in vectors.values())
    min_mass = 1
    min_det = 1
    for row in rows:
        literal_vectors = [tuple(x if lit > 0 else -x for x in vectors[abs(lit)]) for lit in row]
        correlations = {(i, j): dot(literal_vectors[i], literal_vectors[j])
                        for i, j in combinations(range(3), 2)}
        law = {}
        for word in product(SIGNS, repeat=3):
            if len(set(word)) != 1:
                pair, = (ij for ij in correlations if word[ij[0]] == word[ij[1]])
                law[word] = (1+correlations[pair])/4
        assert sum(law.values()) == 1 and min(law.values()) >= Fraction(1, 27)
        for i in range(3):
            assert sum(mass*word[i] for word, mass in law.items()) == 0
        for (i, j), corr in correlations.items():
            assert sum(mass*word[i]*word[j] for word, mass in law.items()) == corr
        a, b, c = correlations.values()
        determinant = 1+2*a*b*c-a*a-b*b-c*c
        assert determinant == 2*(1+a)*(1+b)*(1+c) and determinant > 0
        min_mass = min(min_mass, min(law.values()))
        min_det = min(min_det, determinant)
    return min_mass, min_det


def check_image(source, site_count):
    compiler = Compiler(site_count)
    for row in source:
        compiler.signed_row(row)
    public = tuple(range(1, site_count+1))
    k = sum(lit < 0 for row in source for lit in row)
    work_count = len(source)+k
    assert len(compiler.rows) == 21*work_count
    assert len(compiler.vectors) == site_count+k+20*work_count
    scopes = [frozenset(map(abs, row)) for row in compiler.rows]
    assert all(len(scope) == 3 for scope in scopes)
    assert len(set(scopes)) == len(scopes)
    degree = Counter(i for scope in scopes for i in scope)
    assert all(degree[i] == 4*sum(lit == i for row in source for lit in row)
               +8*sum(lit == -i for row in source for lit in row) for i in public)
    assert all(degree[i] == 8 for i in compiler.negative_hubs)
    assert Counter(degree[i] for i in compiler.ports) == {4: 3*work_count, 7: work_count}
    assert all(degree[i] == 2 for i in compiler.wire_interior)
    projection = compiler.projected_costs(public)
    for vals, loss in projection.items():
        assignment = dict(zip(public, vals))
        assert loss == sum(fail(row, assignment) for row in source)
    mass, det = check_gram(compiler.rows, compiler.vectors)
    assert mass == Fraction(1, 27)
    return (len(compiler.rows), len(degree), max(degree.values()), len(projection),
            min(projection.values()), max(projection.values()), mass, det)


def conditional_mono_mean(source, switches):
    total = Fraction()
    for row in source:
        unknown = tuple(abs(lit) for lit in row if abs(lit) not in switches)
        count = 0
        for values in product(SIGNS, repeat=len(unknown)):
            assignment = switches | dict(zip(unknown, values))
            count += fail(row, assignment)
        total += Fraction(count, 2**len(unknown))
    return total


def check_direct(source, site_count, switch):
    public = tuple(range(1, site_count+1))
    switches = {}
    old_mean = conditional_mono_mean(source, switches)
    assert old_mean == Fraction(len(source), 4)
    for site in public:
        choices = [(conditional_mono_mean(source, switches | {site: value}), value)
                   for value in SIGNS]
        assert sum(mean for mean, _ in choices)/2 == old_mean
        old_mean, switches[site] = min(choices) if switch else choices[1]
    changed = [tuple(lit*switches[abs(lit)] for lit in row) for row in source]
    same = sum(len({lit > 0 for lit in row}) == 1 for row in changed)
    mixed = len(source)-same
    assert same == old_mean
    if switch:
        assert 4*same <= len(source)
    compiler = Compiler(site_count)
    for row in changed:
        compiler.direct_row(row)
    assert len(compiler.rows) == 21*same+16*mixed
    assert len(compiler.vectors) == site_count+20*same+15*mixed
    degrees = Counter(abs(lit) for row in compiler.rows for lit in row)
    old_degrees = Counter(abs(lit) for row in source for lit in row)
    assert all(degrees[i] == 4*old_degrees[i] for i in public)
    assert max(degrees[i] for i in degrees if i not in public) == (7 if same else 4)
    scopes = {frozenset(map(abs, row)) for row in compiler.rows}
    assert len(scopes) == len(compiler.rows) and all(len(scope) == 3 for scope in scopes)
    mass, det = check_gram(compiler.rows, compiler.vectors)
    assert mass == (Fraction(1, 27) if same else Fraction(1, 18))
    for values, cost in compiler.projected_costs(public).items():
        old = {site: value*switches[site] for site, value in zip(public, values)}
        assert cost == sum(fail(row, old) for row in source)
    return same, len(compiler.rows), len(degrees), max(degrees.values()), mass, det


def check_sixteen(source, site_count):
    public = tuple(range(1, site_count+1))
    compiler = Compiler(site_count)
    expected = Counter()
    uniform = 0
    for row in source:
        compiler.direct_row(row, short_uniform=True)
        same = len({lit > 0 for lit in row}) == 1
        uniform += same
        for i, lit in enumerate(row):
            expected[abs(lit)] += 1 if same and i == 0 else 4
    m = len(source)
    assert len(compiler.rows) == 16*m and len(compiler.vectors) == site_count+15*m
    scopes = {frozenset(map(abs, row)) for row in compiler.rows}
    assert len(scopes) == 16*m and all(len(scope) == 3 for scope in scopes)
    degrees = Counter(i for scope in scopes for i in scope)
    assert all(degrees[i] == expected[i] for i in public)
    mass, det = check_gram(compiler.rows, compiler.vectors)
    assert mass == Fraction(1, 18)
    assert det == (Fraction(64, 225) if uniform else Fraction(256, 729))
    for values, cost in compiler.projected_costs(public).items():
        assignment = dict(zip(public, values))
        assert cost == sum(fail(row, assignment) for row in source)
    return uniform, len(compiler.rows), len(degrees), max(degrees.values()), mass, det


def main():
    wire_cost = project(WIRE, (3, 4, 5, 6), (1, 2))
    assert all(cost == int(a != b) for (a, b), cost in wire_cost.items())
    mass, det = check_gram(WIRE, dict(enumerate(FRAME, 1)))
    print(f"Wire: four endpoint costs agree with inequality, least sign-word mass {mass}, "
          f"least clause Gram determinant {det}.")
    fixtures = (
        ("single hub", ((1, 1, 1),), 1, (1, 1)),
        ("three public hubs", ((1, 2, 3),), 3, (0, 1)),
        ("four conflicting signs", tuple((1, s*2, t*3) for s, t in product(SIGNS, repeat=2)),
         3, (1, 1)),
        ("signed overlapping rows", ((-1, -2, -3), (1, 2, 4), (1, 2, 4)), 4, (0, 3)),
    )
    for name, source, sites, expected_range in fixtures:
        rows, size, degree, words, low, high, mass, det = check_image(source, sites)
        assert (low, high) == expected_range
        print(f"{name}: {rows} distinct proper rows, {size} sites, maximum degree {degree}, "
              f"{words} public words, loss range [{low}, {high}], "
              f"least sign-word mass {mass}, least clause Gram determinant {det}.")
    # Without switching, all six orderings/polarities of a mixed row exercise the direct work.
    for signs in product(SIGNS, repeat=3):
        if len(set(signs)) == 2:
            one_row = [tuple(i*value for i, value in enumerate(signs, 1))]
            assert check_direct(one_row, 3, False)[:4] == (0, 16, 18, 4)
    for name, source, sites, _ in fixtures[1:]:
        same, rows, size, degree, mass, det = check_direct(source, sites, True)
        assert 4*rows <= 69*len(source)
        print(f"Direct {name}: {same} uniform-sign source rows, {rows} native rows, {size} sites, "
              f"maximum degree {degree}, least sign-word mass {mass}, least determinant {det}.")
    for i, row in enumerate(SHORT_LAST):
        for j, other in enumerate(SHORT_LAST):
            assert dot(row, other) == int(i == j)
    for name, source, sites, _ in fixtures:
        uniform, rows, size, degree, mass, det = check_sixteen(source, sites)
        print(f"Sixteen-row {name}: {uniform} uniform-sign source rows, {rows} native rows, "
              f"{size} sites, maximum degree {degree}, least sign-word mass {mass}, "
              f"least determinant {det}.")


if __name__ == "__main__":
    main()
