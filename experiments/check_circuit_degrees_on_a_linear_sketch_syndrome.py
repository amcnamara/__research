"""Independent finite tests of sketch-fiber degrees, Boolean gate definitions and native clauses."""

from collections import Counter
from itertools import product
from math import comb
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from circuit_degrees_on_a_linear_sketch_syndrome import (
    Circuit, generation_weight, middle_parity, positions, short_xor, span,
)


def parity(word):
    return word.bit_count() & 1


def insert(vector, basis, prime):
    vector = [v % prime for v in vector]
    for pivot, entry in enumerate(vector):
        if not entry:
            continue
        if pivot not in basis:
            inverse = pow(entry, -1, prime)
            basis[pivot] = [v*inverse % prime for v in vector]
            return True
        other = basis[pivot]
        for j in range(pivot, len(vector)):
            vector[j] = (vector[j]-entry*other[j]) % prime
    return False


def mask_table(bits):
    size = 1 << bits
    universe = (1 << size)-1
    columns = []
    for site in range(bits):
        run = 1 << site
        repeats = universe // ((1 << (2*run))-1)
        columns.append((((1 << run)-1) << run)*repeats)
    return columns, universe


def small_fibers(stats):
    rng = Random(7113)
    for n in range(2, 7):
        for _ in range(17):
            rows = rng.sample(range(1, 1 << n), rng.randrange(1, n))
            space = span(rows)
            weights = [min((v ^ w).bit_count() for w in space) for v in range(1 << n)]
            distance = min(w.bit_count() for w in space if w)
            shortest = next(w for w in space if w.bit_count() == distance)
            for base in (0, rng.randrange(1 << n)):
                cell = [x for x in range(1 << n) if all(not parity(w & (x ^ base)) for w in rows)]
                dim = len(cell).bit_length()-1
                monomials = [[int(x & s == s) for x in cell] for s in range(1 << n)]
                for prime in (2, 3, 5, 7):
                    basis = {}
                    first_kernel = None
                    for d in range(n+1):
                        for s in range(1 << n):
                            if s.bit_count() == d:
                                if not insert(monomials[s], basis, prime) and first_kernel is None:
                                    first_kernel = d
                        expected = sum(comb(dim, j) for j in range(min(dim, d)+1))
                        if prime != 2:
                            low = [s for s in range(1 << n) if weights[s] <= d]
                            expected = len(low)//len(space)
                            for s in range(1 << n):
                                character = [1-2*parity(x&s) for x in cell]
                                assert (not insert(character, dict(basis), prime)) == (weights[s] <= d)
                                stats["coset character interpolation tests"] += 1
                        assert len(basis) == expected
                        stats["independent monomial ranks"] += 1
                    assert first_kernel == (1 if prime == 2 else (distance+1)//2)

                coords = positions(shortest)
                for r in (1, 2, 3):
                    equations = []
                    target_sign = -(1-2*parity(shortest & base))
                    for j in range(0, distance, 2*r):
                        block = coords[j:j+2*r]
                        split = (len(block)+1)//2
                        left, right = (sum(1 << s for s in group) for group in (block[:split], block[split:]))
                        equations.append((left, right, target_sign if j == 0 else 1))
                    assert sum(max(a.bit_count(), b.bit_count()) for a,b,_ in equations) == (distance+1)//2
                    assert len(equations) == (distance+2*r-1)//(2*r)
                    for prime in (3, 5):
                        failures = []
                        for x in range(1 << n):
                            false = all(((1-2*parity(x&a))+sign*(1-2*parity(x&b))) % prime
                                        for a,b,sign in equations)
                            if false:
                                failures.append(x)
                            stats["sharp polynomial-clause word checks"] += 1
                        assert len(failures) == (1 << (n-len(equations)))
                        assert set(failures).isdisjoint(cell)


def closure_on_four(stats):
    cell = [x for x in range(16) if not parity(x)]
    samples = cell + [1]
    whole = (1 << len(samples))-1
    inside = (1 << len(cell))-1
    columns = [sum(((x>>j)&1) << i for i, x in enumerate(samples)) for j in range(4)]
    high = [[1-2*parity(s&x) for x in cell] for s in (3, 5, 6)]
    for prime in (0, 3, 5, 7):
        allowed = set()
        for f in range(1 << len(cell)):
            coefficients = [sum(v for i, v in enumerate(c) if f >> i & 1) for c in high]
            if all((z == 0 if prime == 0 else z % prime == 0) for z in coefficients):
                allowed.add(f)
        seen, old = {0, whole, *columns}, set()
        while seen != old:
            new = set()
            for a in seen-old:
                for b in seen:
                    atoms = (whole^(a|b), a & (whole^b), b & (whole^a), a&b)
                    functions = [0]
                    for atom in atoms:
                        functions += [v | atom for v in functions]
                    new.update(h for h in functions if (h & inside) in allowed)
                    stats["binary truth-table continuations"] += len(functions)
            old, seen = seen, seen | new
        assert len(allowed) == 18 and len(seen) == 10 and 1 << len(cell) not in seen


def compact_degree(table, support, prime):
    lifted = [0]
    for site in positions(support):
        lifted += [w | (1 << site) for w in lifted]
    coeff = [(table >> w) & 1 for w in lifted]
    for j in range(support.bit_count()):
        for mask in range(len(coeff)):
            if mask >> j & 1:
                coeff[mask] -= coeff[mask ^ (1 << j)]
    return max((j.bit_count() for j,c in enumerate(coeff) if c % prime), default=0)


def clause_value(row, wires, universe):
    result = 0
    for lit in row:
        value = wires[abs(lit)-1]
        result |= value if lit > 0 else universe ^ value
    return result


def native_sections(circuit, output, syndrome, stats):
    n = 16
    source = [tuple(-(i+j+1) if mask >> j & 1 else i+j+1 for j in range(3))
              for i in range(n-2) for mask in range(8)]
    rng = Random(901+syndrome)
    for mode in ("source", "bare", "decorated"):
        if mode == "source":
            total, clauses, selected = n, source, list(range(n))
        else:
            anchor, total, blocks = print_native(source, mode == "decorated")
            clauses = [c for block in blocks for c in block]
            selected = [0, n-1, anchor-1] + [abs(blocks[7*j][0][1])-1 for j in range(13)]
        assert len(set(selected)) == n
        sample_count = 320
        universe = (1 << sample_count)-1
        physical = [rng.getrandbits(sample_count) for _ in range(total)]
        values = circuit.evaluate([physical[j] for j in selected], universe)
        projected = 0
        for j in selected:
            projected ^= physical[j]
        assert values[output] == projected
        # Give every named gate its own physical address after the original layout.
        extended = physical+values[n:]
        address = selected+list(range(total, len(extended)))
        for row in circuit.definition_rows():
            placed = [(address[abs(v)-1]+1)*(1 if v>0 else -1) for v in row]
            assert clause_value(placed, extended, universe) == universe
            stats["integer-addressed defining-row evaluations"] += sample_count
        if mode == "source":
            blocks = [[c] for c in clauses]
        for original, block in zip(source, blocks):
            pass_source = clause_value(original, physical, universe)
            all_pass = universe
            for clause in block:
                all_pass &= clause_value(clause, physical, universe)
                stats["independent raw or native literal rows"] += sample_count
            assert not (all_pass & (universe ^ pass_source))


def parity_compilers(stats):
    n = 16
    columns, universe = mask_table(n)
    honest = 0
    for raw in columns:
        honest ^= raw
    for syndrome in range(2):
        circuit = Circuit(n)
        output, flags, parent_sets = middle_parity(circuit, range(n), 2, 2, 2, syndrome)
        values = circuit.evaluate(columns, universe)
        assert values[output] == honest
        for row in circuit.definition_rows():
            assert clause_value(row, values, universe) == universe
            stats["complete-cube truth-table clause evaluations"] += 1 << n
        inside = honest if syndrome else universe ^ honest
        assert all(not (values[f] & inside) for f in flags)
        classified = {v for parents in parent_sets for v,_ in parents}
        supports = [1 << i for i in range(n)]
        degrees = []
        for i, (_, parents) in enumerate(circuit.gates, n):
            support = 0
            for parent in parents:
                support |= supports[parent]
            supports.append(support)
            if support.bit_count() <= 4:
                degree = compact_degree(values[i], support, 3)
            elif i in classified:
                degree = compact_degree(values[i], support, 3)
                assert degree == 4
            else:
                assert values[i] & inside in (0, inside)
                degree = 0
            degrees.append(degree)
        assert max(degrees) == 4
        stats["complete 16-bit outputs"] += 1 << n
        stats["all named gates at the ternary-field budget"] += len(degrees)
        stats["actual bit-sliced gate values"] += len(degrees)*(1 << n)
        native_sections(circuit, output, syndrome, stats)

    for n, generators in [(8, (7, 248)), (11, (7, 2040)), (9, (31, 124, 465))]:
        space = span(generators)
        for requested in ((generators[0],), tuple(generators), (max(space),)):
            g = generation_weight(space, requested)
            for arity in (2, 3):
                e = (g+arity)//(arity+1)
                small = sorted(w for w in space if w and w.bit_count() <= g)
                circ = Circuit(n)
                outputs = [short_xor(circ, w, arity, e) for w in small]
                for u in requested:
                    mask = next(s for s in range(1 << len(small)) if xor_all(
                        small[j] for j in positions(s)) == u)
                    out = circ.fold(6, (outputs[j] for j in positions(mask)), 0)
                    labels = [1 << j for j in range(n)]
                    for table, parents in circ.gates:
                        assert table == sum(parity(j) << j for j in range(1 << len(parents)))
                        labels.append(xor_all(labels[j] for j in parents))
                    assert labels[out] == u
                    assert max(min((v ^ w).bit_count() for w in space) for v in labels) <= e
                    cols, universe = mask_table(n)
                    assert circ.evaluate(cols, universe)[out] == xor_all(cols[j] for j in positions(u))
                    stats["globally checked XOR circuit outputs"] += 1 << n
                assert not set(requested) <= span(w for w in space if w.bit_count() <= (arity+1)*(e-1))
    assert generation_weight(span([7, 2040]), (7, 2040)) == 8


def xor_all(values):
    value = 0
    for term in values:
        value ^= term
    return value


def arithmetic_controls(stats):
    for prime, j in product((3, 5, 7), (1, 2, 3)):
        layer = prime**j-1
        for weight in range(2*layer+1):
            assert comb(weight, layer) % prime == int(weight == layer)
            stats["exact prime-power layer coefficients"] += 1
        rng = Random(prime**j)
        for _ in range(100):
            word = rng.getrandbits(2*layer)
            hit = next(t for t in range(2*layer+1) if (word ^ ((1 << t)-1)).bit_count() == layer)
            assert (hit+layer) % 2 == parity(word)
            stats["constructive prefix crossings"] += 1
    for n, a, p in product(range(1, 1800), (2,3,5), (3,5,7)):
        base = (n+2*a-1)//(2*a)
        upper = max(2*(p-1), (p-1)*((n+2*a*(p-1)-1)//(2*a*(p-1))))
        assert n <= 2*a*upper and upper <= max(2*(p-1), base+p-2)
        stats["generating-weight rounding bounds"] += 1


def main():
    stats = Counter()
    for test in (small_fibers, closure_on_four, parity_compilers, arithmetic_controls):
        test(stats)
    for name, count in stats.items():
        print(count, name)


if __name__ == "__main__":
    main()
