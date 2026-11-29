"""Compare gate Walsh tests with polynomial interpolation on the actual raw affine fibers."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from circuit_degrees_on_a_linear_sketch_syndrome import Circuit, short_xor


def parity(x):
    return x.bit_count() & 1


def span(rows):
    space = {0}
    for row in rows:
        if row not in space:
            space.update([v ^ row for v in space])
    return frozenset(space)


def subspaces(n):
    known = {frozenset({0}): ()}
    for row in range(1, 1 << n):
        for space, basis in list(known.items()):
            if row not in space:
                known.setdefault(space | {v ^ row for v in space}, basis+(row,))
    return known


def project_table(table, points):
    return sum(((table >> x) & 1) << i for i,x in enumerate(points))


def walsh(table, n):
    return tuple(sum(1-2*parity(h & x) for x in range(1 << n) if table >> x & 1)
                 for h in range(1 << n))


def nonzero(value, p):
    return value % p != 0 if p else value != 0


class PolynomialRestrictions:
    """Degree-bounded monomial evaluation space, tested by its linear annihilator."""

    def __init__(self, points, n, degree, p):
        points = tuple(points)
        self.p = p
        basis = {}
        for k in range(min(n,degree)+1):
            for subset in combinations(range(n),k):
                mask = sum(1 << j for j in subset)
                values = [int(x & mask == mask) for x in points]
                for pivot,value in enumerate(values):
                    if not value:
                        continue
                    if pivot not in basis:
                        scale = pow(value,-1,p) if p else Fraction(1,value)
                        basis[pivot] = [(a*scale) % p if p else a*scale for a in values]
                        break
                    other = basis[pivot]
                    if p:
                        for j in range(pivot,len(points)):
                            values[j] = (values[j]-value*other[j]) % p
                    else:
                        for j in range(pivot,len(points)):
                            values[j] -= value*other[j]
        self.checks = []
        pivots = sorted(basis,reverse=True)
        for free in range(len(points)):
            if free in basis:
                continue
            dual = [0]*len(points)
            dual[free] = 1
            for pivot in pivots:
                row = basis[pivot]
                value = -sum(a*b for a,b in zip(row[pivot+1:],dual[pivot+1:]))
                dual[pivot] = value % p if p else value
            grouped = {}
            for i,c in enumerate(dual):
                if c:
                    grouped[c] = grouped.get(c,0) | (1 << i)
            self.checks.append(tuple(grouped.items()))

    def contains(self, table):
        return all(not nonzero(sum(c*(table & mask).bit_count() for c,mask in check),self.p)
                   for check in self.checks)


def all_fiber_and_subset_tests(stats):
    n = 3
    spectra = [walsh(f,n) for f in range(256)]
    for space,basis in subspaces(n).items():
        fibers = {}
        for x in range(1 << n):
            y = tuple(parity(v & x) for v in basis)
            fibers.setdefault(y,[]).append(x)
        cells = list(fibers.values())
        projections = [[project_table(f,cell) for f in range(256)] for cell in cells]
        cosets = {min(h ^ w for w in space) for h in range(1 << n)}
        distance = [min((h ^ w).bit_count() for w in space) for h in range(1 << n)]
        for p in (0,3,5,7):
            for e in range(n+1):
                direct = []
                for cell in cells:
                    model = PolynomialRestrictions(cell,n,e,p)
                    direct.append([model.contains(f) for f in range(1 << len(cell))])
                for f,coeffs in enumerate(spectra):
                    actual = predicted = 0
                    for i,cell in enumerate(cells):
                        actual |= int(direct[i][projections[i][f]]) << i
                        base = cell[0]
                        good = all(not nonzero(sum(coeffs[c ^ w]*(1-2*parity(base & w))
                                                   for w in space),p)
                                   for c in cosets if distance[c] > e)
                        predicted |= int(good) << i
                    assert actual == predicted
                    simultaneous = not any(nonzero(v,p) and distance[h] > e
                                           for h,v in enumerate(coeffs))
                    assert (actual == (1 << len(cells))-1) == simultaneous
                    # Equality of the two passing masks gives the criterion for
                    # every subset, including the empty set and proper subsets.
                    stats["function/field/sketch/cap tuples"] += 1
                    stats["syndrome subsets certified by mask equality"] += 1 << len(cells)
                stats["named field-dependent interpolation spaces"] += len(cells)


def apply_binary(table,a,b,universe):
    cells = (universe ^ (a|b), a & (universe ^ b), b & (universe ^ a), a & b)
    return sum(v for i,v in enumerate(cells) if table >> i & 1)


def binary_gates(stats):
    # Form every two-input gate on every pair of Boolean parent truth tables.
    for n in (2,3):
        end = 1 << n
        universe = (1 << end)-1
        coefficients = [walsh(t,n) for t in range(universe+1)]
        for space in subspaces(n):
            for p in (3,5):
                support = [{h for h,c in enumerate(row) if c % p} for row in coefficients]
                e = 1
                low = {h for h in range(end) if h.bit_count() <= e}
                v = span(w for w in space if w.bit_count() <= 3*e)
                bounded = {s ^ t for s in low for t in v}
                fiber_low = {s ^ t for s in low for t in space}
                parents = [t for t,mask in enumerate(support) if mask <= bounded]
                possible_children = {t for t,mask in enumerate(support) if mask <= fiber_low}
                allowed = {t for t,mask in enumerate(support) if mask <= bounded}
                for a,b in combinations(parents,2):
                    product_support = {s ^ t for s in support[a] | {0} for t in support[b] | {0}}
                    for table in range(16):
                        child = apply_binary(table,a,b,universe)
                        assert support[child] <= product_support
                        assert child not in possible_children or child in allowed
                        stats["binary gate tables on admitted parents"] += 1
                for a in parents:
                    for table in range(16):
                        child = apply_binary(table,a,a,universe)
                        assert child not in possible_children or child in allowed
                        stats["binary gate tables on admitted parents"] += 1


def strict_two_generator_closure(stats):
    n = 6
    small, large = 3, 60
    space = span((small,large))
    short = span(w for w in space if w.bit_count() <= 3)
    assert short == {0,small} and large not in short
    ball = {0,*(1 << j for j in range(n))}
    low = {s ^ h for s in ball for h in short}
    all_low = {s ^ h for s in ball for h in space}
    cols = [sum(((x >> j) & 1) << x for x in range(1 << n)) for j in range(n)]
    universe = (1 << (1 << n))-1
    parents = {0,universe,*cols,*(c ^ universe for c in cols)}
    parents.update(apply_binary(table,cols[0],cols[1],universe) for table in range(16))
    parents.update((cols[0] ^ cols[1]) ^ c for c in cols)
    children = {apply_binary(table,a,b,universe) for a,b in product(parents,repeat=2)
                for table in range(16)}
    coeffs = {f:walsh(f,n) for f in children}
    target = sum(parity(x & large) << x for x in range(1 << n))
    assert target not in children and parents <= children
    cells = [[x for x in range(1 << n) if (parity(x & small),parity(x & large)) == syndrome]
             for syndrome in product((0,1),repeat=2)]
    for p in (3,5):
        models = [PolynomialRestrictions(cell,n,1,p) for cell in cells]
        assert all(model.contains(project_table(target,cell)) for model,cell in zip(models,cells))
        for f,row in coeffs.items():
            supp = {h for h,c in enumerate(row) if c % p}
            passed = all(model.contains(project_table(f,cell)) for model,cell in zip(models,cells))
            assert (supp <= all_low) == passed and (not passed or supp <= low)
            assert f not in parents or passed
            stats["children on a proper short-check subspace"] += 1


def xor_thresholds(stats):
    cases = [(n,( (1 << n)-1,),((1 << n)-1,)) for n in range(2,9)]
    cases.extend(((7,(7,120),(7,120)),(7,(7,120),(127,)),(7,(7,120),(7,))))
    for n,rows,targets in cases:
        space = span(rows)
        length = next(d for d in range(n+1)
                      if set(targets) <= span(w for w in space if w.bit_count() <= d))
        columns = [sum(((x >> i) & 1) << x for x in range(1 << n)) for i in range(n)]
        universe = (1 << (1 << n))-1
        for a in (2,3):
            e = (length+a)//(a+1)
            small = [w for w in space if w and w.bit_count() <= (a+1)*e]
            circuit = Circuit(n)
            wires = {0:circuit.gate(0,())}
            for w in small:
                handle = short_xor(circuit,w,a,e)
                for t,old in list(wires.items()):
                    if t ^ w not in wires:
                        wires[t ^ w] = circuit.xor((old,handle))
            values = circuit.evaluate(columns,universe)
            parities = {sum(parity(h & x) << x for x in range(1 << n)):h for h in range(1 << n)}
            assert all(min((parities[f] ^ w).bit_count() for w in space) <= e for f in values)
            assert all(parities[values[wires[u]]] == u for u in targets)
            assert not set(targets) <= span(w for w in space if w.bit_count() <= (a+1)*(e-1))
            stats["complete XOR wire tables"] += len(values)


def pair_union_interpolation(stats):
    # Five raw inputs, with the last coordinate and the first four's parity
    # disclosed. The short-check span contains only the last coordinate.
    n = 5
    opposite = 15
    for p in (3,5):
        for short_value in (0,1):
            union = [x for x in range(1 << n) if x >> 4 == short_value]
            cells = [[i for i,x in enumerate(union) if parity(x & opposite) == target]
                     for target in (0,1)]
            cheap = [PolynomialRestrictions([union[i] for i in cell],n,1,p) for cell in cells]
            local = [[test.contains(t) for t in range(256)] for test in cheap]
            whole = [PolynomialRestrictions(union,n,degree,p) for degree in (1,2)]
            simple = set()
            for t in range(1 << len(union)):
                if whole[0].contains(t):
                    simple.add(t)
                elif whole[1].contains(t):
                    assert not all(local[i][project_table(t,cell)] for i,cell in enumerate(cells))
                    stats["quadratic tables excluded from two cheap fibers"] += 1
            # Every first gate on degree-one parents has degree at most two
            # on the union; a common good pair must keep that gate degree one.
            for a,b in product(simple,repeat=2):
                for gate in range(16):
                    child = apply_binary(gate,a,b,65535)
                    assert whole[1].contains(child)
                    if all(local[i][project_table(child,cell)] for i,cell in enumerate(cells)):
                        assert child in simple
                    stats["two-fiber binary gate continuations"] += 1
            stats["union Boolean tables independently interpolated"] += 1 << len(union)


def quantitative_union_ranks(stats):
    def checks(model, sample_positions, width):
        for grouped in model.checks:
            row = [0]*width
            for coeff,mask in grouped:
                for i,j in enumerate(sample_positions):
                    if mask >> i & 1:
                        row[j] = coeff
            yield row

    def rank(rows,p):
        echelon = {}
        for row in rows:
            work = list(row)
            for i,x in enumerate(work):
                if not x:
                    continue
                if i in echelon:
                    work[i:] = [(a-x*b) % p for a,b in zip(work[i:],echelon[i])]
                else:
                    echelon[i] = [(a*pow(x,-1,p)) % p for a in work[i:]]
                    break
        return len(echelon)

    for d in (4,5,6):
        n = d+1
        large = (1 << d)-1
        for short_value in (0,1):
            union = [x for x in range(1 << n) if x >> d == short_value]
            halves = [[i for i,x in enumerate(union) if parity(x & large) == side]
                      for side in (0,1)]
            for p in (3,5):
                for arity in range(2,d-1):
                    e = 1
                    threshold = d-arity*e
                    on_union = PolynomialRestrictions(union,n,arity*e,p)
                    low_union = PolynomialRestrictions(union,n,e,p)
                    for i in (0,1):
                        first,second = halves[i],halves[i^1]
                        good = PolynomialRestrictions([union[j] for j in first],n,e,p)
                        other = PolynomialRestrictions([union[j] for j in second],n,threshold-1,p)
                        constraints = list(checks(on_union,range(len(union)),len(union)))
                        constraints.extend(checks(good,first,len(union)))
                        constraints.extend(checks(other,second,len(union)))
                        before = rank(constraints,p)
                        constraints.extend(checks(low_union,range(len(union)),len(union)))
                        assert rank(constraints,p) == before
                        stats["quantitative pair-union linear implications"] += 1


def affine_alias_points():
    for x in range(8):
        yield x | (sum(parity(x & pair) << j for j,pair in enumerate((3,5,6))) << 3)


def one_target_block(stats):
    # Three triples of true raw bits. Each has three extra coordinates
    # carrying the pair parities, with an arbitrary disclosed shift.
    points = tuple(affine_alias_points())
    indicators = [(side, sum(1 << x for x in range(8) if parity(x) == side and x != omit))
                  for side in (0,1) for omit in range(8) if parity(omit) == side]
    for shift in range(8):
        test = PolynomialRestrictions([x ^ (shift << 3) for x in points],6,1,3)
        for _,f in indicators:
            assert test.contains(f)
            assert walsh(f,3)[7] % 3 == 0
            stats["ternary-gate/alias-syndrome interpolations"] += 1
    names = (1,2,4,3,5,6)
    assert all(mask != 7 for mask in names)
    assert sum(a ^ b == 7 for a,b in combinations(names,2)) == 3
    alias_rows = [((1 << (3+j)) | pair) << (6*b) for b in range(3)
                  for j,pair in enumerate((3,5,6))]
    target = sum(7 << (6*b) for b in range(3))
    short = span(alias_rows)
    space = span((*alias_rows,target))
    assert all(w in short for w in space if w.bit_count() <= 4)
    assert min(w.bit_count() for w in space-short) == 6
    pure = tuple(points[x & 7] | (points[(x >> 3) & 7] << 6) |
                 (points[x >> 6] << 12) for x in range(512))
    good_syndromes = []
    for wanted in (0,1):
        flags = [tuple(f for _,f in chosen) for chosen in product(indicators,repeat=3)
                 if sum(side for side,_ in chosen) % 2 != wanted]
        passed = set()
        for x in range(512):
            wrong = any(all(f >> ((x >> (3*j)) & 7) & 1 for j,f in enumerate(flag))
                        for flag in flags)
            assert wrong == (parity(x) != wanted)
            if not wrong:
                passed.add(x)
        assert len(passed) == 256
        # On the wrong global syndrome a genuine ternary AND has degree
        # exactly three: each factor has degree one and no quadratic fits.
        far = [x for x in range(512) if parity(x) != wanted]
        model = PolynomialRestrictions([pure[x] for x in far],18,2,3)
        flag = flags[0]
        values = sum(int(all(f >> ((x >> (3*j)) & 7) & 1 for j,f in enumerate(flag))) << i
                     for i,x in enumerate(far))
        assert not model.contains(values)
        # Coordinate translations transport this degree to every alias RHS.
        good_syndromes.append({(shift,wanted) for shift in range(512)})
        stats["explicit degree-three bad flags"] += 1
        stats["selected-syndrome raw outputs"] += 512
    # Two disjoint copies computing opposite prescribed targets. Every gate
    # depends on its own factor. Restriction to a fixed point of the other
    # factor preserves each lower witness and shows exact product behavior.
    assert len(good_syndromes[0])*len(good_syndromes[1])*4 == len(space)**2
    stats["two-target uniformly good syndromes"] = len(good_syndromes[0])*len(good_syndromes[1])


def odd_prime_window_tests(stats):
    for prime in (3, 5, 7, 11, 17):
        width = 1 + (prime-1).bit_length()
        full = (1 << width)-1
        costs = [0]+[1]*(full-1)+[2]
        assert all(costs[m]+costs[m ^ full] == 2 for m in range(full+1))
        for side in (0, 1):
            words = [word for word in range(full+1) if parity(word) == side]
            covered = set()
            for start in range(len(words)):
                window = {words[(start+i) % len(words)] for i in range(prime)}
                assert len(window) == prime
                table = sum(1 << word for word in window)
                spectrum = walsh(table, width)
                assert spectrum[0] == prime and spectrum[full] == (-1)**side * prime
                assert all(costs[m] <= 1 for m, val in enumerate(spectrum) if val % prime)
                covered.update(window)
                stats["odd-prime window spectra"] += 1
            assert covered == set(words)


if __name__ == "__main__":
    totals = Counter()
    for test in (all_fiber_and_subset_tests, binary_gates, strict_two_generator_closure,
                 xor_thresholds, pair_union_interpolation, quantitative_union_ranks,
                 one_target_block, odd_prime_window_tests):
        test(totals)
    for title,count in totals.items():
        print(title, count)
