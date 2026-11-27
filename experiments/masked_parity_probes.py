"""Check every recurrent output and masked partial wire of a binary BCH scan."""

from collections import Counter
from functools import reduce
from itertools import combinations, product
from math import comb
from operator import xor

from weak_literal_advice import Field
from witness_pencils import rank


def cyclic_roots(field, odd):
    order = field.q - 1
    g = next(g for g in range(2, field.q) if len({field.power(g, i) for i in range(order)}) == order)
    orbit_list = []
    for e in odd:
        orbit = {field.power(g, e)}
        x = next(iter(orbit))
        while (x := field.table[x][x]) not in orbit:
            orbit.add(x)
        if orbit not in orbit_list:
            orbit_list.append(orbit)
    polynomial = [1]
    for orbit in orbit_list:
        minimal = [1]
        for root in sorted(orbit):
            updated = [0]*(len(minimal)+1)
            for i, v in enumerate(minimal):
                updated[i] ^= field.table[root][v]
                updated[i+1] ^= v
            minimal = updated
        assert set(minimal) <= {0, 1}
        assert all(field.evaluate(minimal, root) == 0 for root in orbit)
        combined = [0]*(len(polynomial)+len(minimal)-1)
        for i, v in enumerate(polynomial):
            for j, w in enumerate(minimal):
                combined[i+j] ^= v & w
        polynomial = combined
    degree = len(polynomial)-1
    lags = sorted(degree-i for i in range(degree) if polynomial[i])
    assert degree <= (order.bit_length())*len(odd)
    assert all(field.evaluate(polynomial, field.power(g, e)) == 0 for e in odd)
    return g, degree, lags


def select_mask(field, g, odd, lags):
    order = field.q-1
    for r in range(1, order):
        if r in lags:
            continue
        mult = [field.power(g, (-r*e) % order) for e in odd]
        starts = mult.copy()
        prefixes = []
        for h in lags:
            mult = [v ^ field.power(g, (-h*e) % order) for e, v in zip(odd, mult)]
            prefixes.append(tuple(mult))
        # The final raw sum over H is the actual unmasked output.
        assert all((a ^ b) == 1 for a, b in zip(starts, mult))
        if all(all(row) for row in prefixes):
            return r, prefixes
    raise AssertionError("No mask lag in this field for this fold order")


def trace_columns(field, g, odd, multipliers):
    order = field.q-1
    bits = order.bit_length()
    traces = [reduce(xor, (field.power(x, 1 << j) for j in range(bits)), 0)
              for x in range(field.q)]
    assert set(traces) == {0, 1}
    columns = []
    for i in range(order):
        column = 0
        for j, (e, factor) in enumerate(zip(odd, multipliers)):
            probe = field.table[factor][field.power(g, (i*e) % order)]
            for b in range(bits):
                column |= traces[field.table[probe][1 << b]] << (j*bits + b)
        columns.append(column)
    return columns


def all_short_projections(columns, t):
    # Distinct sums of up to t columns are equivalent to the absence of every
    # nonempty dependence of size <=2t, by partitioning its terms in two.
    seen = set()
    for size in range(t+1):
        for subset in combinations(columns, size):
            value = reduce(xor, subset, 0)
            assert value not in seen
            seen.add(value)
    return sum(comb(len(columns), size) for size in range(1, 2*t+1))


class Circuit:
    def __init__(self, bits):
        self.columns = [1 << i for i in range(bits)]
        self.roles = ["seed"]*bits
        self.rows = []

    def add(self, role, a, b=None):
        # Wires are 1-based. A copy is used only for a one-tap startup value.
        index = len(self.columns)+1
        value = self.columns[a-1]
        if b is None:
            # Pad the binary equality with both signs of another input bit.
            # The third bit remains free and receives no independent wire.
            guard = 2 if a == 1 else 1
            assert guard < index and guard != a
            for x, y in ((-a, index), (a, -index)):
                self.rows.extend([(x, y, guard), (x, y, -guard)])
        else:
            assert a != b
            value ^= self.columns[b-1]
            for x, y in product((0, 1), repeat=2):
                z = 1 ^ x ^ y
                self.rows.append(tuple(-w if v else w for w, v in zip((a, b, index), (x, y, z))))
        self.roles.append(role)
        self.columns.append(value)
        return index


def build_scan(field, g, odd, lags, r, prefixes):
    width = (field.q-1).bit_length()*len(odd)
    circuit = Circuit(width)
    output_columns = trace_columns(field, g, odd, [1]*len(odd))
    partial_columns = [trace_columns(field, g, odd, m) for m in prefixes]
    start = max(r, max(lags))
    outputs = []
    for col in output_columns[:start]:
        bits = [i+1 for i in range(width) if col >> i & 1]
        assert bits
        current = bits[0]
        if len(bits) == 1:
            current = circuit.add("startup", current)
        for b in bits[1:]:
            current = circuit.add("startup", current, b)
        outputs.append(current)
    nuisance = len(circuit.columns)
    for i in range(start, field.q-1):
        mask = outputs[i-r]
        current = mask
        for j, h in enumerate(lags):
            current = circuit.add(("fold", j), current, outputs[i-h])
            assert circuit.columns[current-1] == partial_columns[j][i]
        outputs.append(circuit.add("output", current, mask))
    assert [circuit.columns[w-1] for w in outputs] == output_columns
    assert nuisance <= width + start*width
    for i in range(start, field.q-1):
        assert reduce(xor, (output_columns[i-h] for h in lags), 0) == output_columns[i]
    tested = sum(all_short_projections(columns, len(odd))
                 for columns in [output_columns]+partial_columns)
    printed = (1+len(lags))*sum(comb(field.q-1-start, i) for i in range(1, 2*len(odd)+1))
    return circuit, nuisance, tested, printed


def clone_cnf(circuit):
    # Every cursor consumes one original clause slot. Allocate identical sizes
    # to all timesteps of a good role, even at the nonperiodic scan endpoints.
    counts = Counter(abs(literal) for row in circuit.rows for literal in row)
    levels = Counter()
    for w, role in enumerate(circuit.roles, 1):
        levels[role] = max(levels[role], counts[w])
    cols = []
    role_counts = Counter()
    rings = {}
    occurrences = Counter()
    rows = []
    for w, role in enumerate(circuit.roles, 1):
        # Startup/seed may use individual ring sizes; good roles have fixed size.
        need = counts[w] if role in ("startup", "seed") else levels[role]
        size = max(3, need)
        rings[w] = list(range(len(cols)+1, len(cols)+size+1))
        cols.extend([circuit.columns[w-1]]*size)
        role_counts[role] += size
        for j, x in enumerate(rings[w]):
            y, z = rings[w][(j+1) % size], rings[w][(j+2) % size]
            rows.extend([(-x, y, z), (-x, y, -z)])
    for row in circuit.rows:
        lifted = []
        for lit in row:
            w = abs(lit)
            clone = rings[w][occurrences[w]]
            occurrences[w] += 1
            lifted.append(clone if lit > 0 else -clone)
        rows.append(tuple(lifted))
    degree = Counter(abs(lit) for row in rows for lit in row)
    assert all(len(row) == len({abs(lit) for lit in row}) == 3 for row in rows)
    assert max(degree.values()) <= 7
    # Check every lifted clause simultaneously for ALL seed assignments.
    # A clause's bad corner on three binary linear forms is excluded iff an
    # affine combination of its three equations produces 0=1.
    for row in rows:
        local = [cols[abs(lit)-1] for lit in row]
        rhs = [int(lit < 0) for lit in row]
        assert rank([2*v+s for v, s in zip(local, rhs)]) > rank(local)
    return len(cols), role_counts["startup"]+role_counts["seed"], len(rows), max(degree.values())


def clone_controls():
    checked = 0
    for size in range(3, 10):
        for bits in product(range(2), repeat=size):
            accepts = all((not bits[j] or bits[(j+1) % size] or bits[(j+2) % size] == b)
                          for j in range(size) for b in range(2))
            assert accepts == (len(set(bits)) == 1)
            checked += 1
    example = Circuit(3)
    x = example.add("startup", 1)
    example.add("output", x, 3)
    clone_cnf(example)
    return checked


def run(modulus, t):
    field = Field(modulus)
    odd = list(range(1, 2*t, 2))
    g, d, lags = cyclic_roots(field, odd)
    r, prefixes = select_mask(field, g, odd, lags)
    circuit, nuisance, projections, tail = build_scan(field, g, odd, lags, r, prefixes)
    clones, cloned_nuisance, rows, degree = clone_cnf(circuit)
    gate_degree = max(Counter(abs(lit) for row in circuit.rows for lit in row).values())
    assert clones > cloned_nuisance and len(circuit.columns) > nuisance
    return (field.q, t, d, lags, r, len(circuit.columns), nuisance, gate_degree,
            projections, tail, clones, cloned_nuisance, rows, degree)


if __name__ == "__main__":
    print("strict clone-ring assignments:", clone_controls())
    print("field, t, recurrence width, taps, mask lag, wires, startup/seed wires, raw occurrence, "
          "full-period and printed-tail rank cases, cloned bits, cloned nuisance bits, "
          "proper clauses, cloned maximum occurrence")
    for basis in (0b100101, 0b1000011):
        for moment_order in (2, 3):
            print(run(basis, moment_order))
