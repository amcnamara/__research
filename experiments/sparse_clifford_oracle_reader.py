"""Deterministic adaptive decisions for total repeated-table Clifford circuits.

The real oracle occurs only as read(address) in decide(). All simulated
circuits use a finite list of positives and the prescribed public gates.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache


def positions(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low


def affine_solution(variables, equations):
    """Low bit is the constant. Express old variables in fresh free bits."""
    pivots = {}
    for row in equations:
        while row > 1:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
        if row == 1:
            return None
    forms = [1]
    free = 0
    for i in range(1, variables + 1):
        if i in pivots:
            forms.append(substitute(pivots[i] ^ (1 << i), forms))
        else:
            free += 1
            forms.append(1 << free)
    return free, forms


def substitute(mask, forms):
    value = 0
    for j in positions(mask):
        value ^= forms[j]
    return value


def binary_sum(variables, products, equations):
    """Sum (-1)^Q on an affine slice by eliminating coupled variable pairs."""
    solution = affine_solution(variables, equations)
    if solution is None:
        return 0
    free, forms = solution
    adjacency = [0] * free
    linear = constant = 0

    def add_product(a, b):
        nonlocal linear, constant
        x, y = a >> 1, b >> 1
        constant ^= a & b & 1
        linear ^= x & y
        if a & 1:
            linear ^= y
        if b & 1:
            linear ^= x
        for i in positions(x):
            adjacency[i] ^= y & ~(1 << i)
        for i in positions(y):
            adjacency[i] ^= x & ~(1 << i)

    for a, b in products:
        add_product(substitute(a, forms), substitute(b, forms))
    live = (1 << free) - 1
    pairs = 0
    while True:
        i = next((k for k in positions(live) if adjacency[k] & live), None)
        if i is None:
            break
        j = next(positions(adjacency[i] & live))
        live ^= (1 << i) | (1 << j)
        a = ((adjacency[i] & live) << 1) | (linear >> i & 1)
        b = ((adjacency[j] & live) << 1) | (linear >> j & 1)
        add_product(a, b)
        pairs += 1
    if linear & live:
        return 0
    return (1 - 2 * constant) << (free - pairs)


@dataclass(frozen=True)
class Gaussian:
    """Gaussian integer with exact products even on long Hadamard circuits."""

    real: int
    imag: int = 0

    def __add__(self, other):
        return Gaussian(self.real + other.real, self.imag + other.imag)

    def __sub__(self, other):
        return Gaussian(self.real - other.real, self.imag - other.imag)

    def __mul__(self, other):
        return Gaussian(self.real * other.real - self.imag * other.imag,
                        self.imag * other.real + self.real * other.imag)

    def conjugate(self):
        return Gaussian(self.real, -self.imag)

    def squared(self):
        return self.real ** 2 + self.imag ** 2


ZERO, ONE = Gaussian(0), Gaussian(1)
CLIFFORD = {"H", "S", "X", "CX"}


class Kernels:
    """Unnormalized Clifford matrix elements with a phaseful path convention."""

    def __init__(self, qubits, gates):
        self.qubits = qubits
        self.gates = tuple(g for g in gates if g[0] in CLIFFORD)
        self.hadamards = [0]
        for gate in self.gates:
            self.hadamards.append(self.hadamards[-1] + int(gate[0] == "H"))
        # Instance-owned caches bound the memory of successive input circuits.
        self.paths = lru_cache(maxsize=4096)(self._paths)
        self.amplitude = lru_cache(maxsize=16384)(self._amplitude)
        self.overlap = lru_cache(maxsize=16384)(self._overlap)
        self.support = lru_cache(maxsize=4096)(self._support)

    def _paths(self, source, stop):
        start, basis = source
        wires = [basis >> i & 1 for i in range(self.qubits)]
        variables = low = 0
        products = []
        for op, i, *args in self.gates[start:stop]:
            if op == "H":
                variables += 1
                fresh = 1 << variables
                products.append((wires[i], fresh))
                wires[i] = fresh
            elif op == "S":
                products.append((low, wires[i]))
                low ^= wires[i]
            elif op == "X":
                wires[i] ^= 1
            else:
                wires[args[0]] ^= wires[i]
        return variables, wires, low, products

    @staticmethod
    def evaluate(variables, products, equations, low):
        return Gaussian(binary_sum(variables, products, equations + [low]),
                        binary_sum(variables, products, equations + [low ^ 1]))

    def _amplitude(self, source, stop, basis):
        variables, wires, low, products = self.paths(source, stop)
        equations = [wire ^ (basis >> i & 1) for i, wire in enumerate(wires)]
        return self.evaluate(variables, products, equations, low)

    def _overlap(self, left, right, stop, mask, value):
        n, a, u, left_terms = self.paths(left, stop)
        m, b, v, right_terms = self.paths(right, stop)

        def shift(expr):
            return ((expr & ~1) << n) | (expr & 1)

        shifted = shift(v)
        terms = left_terms + [(shift(x), shift(y)) for x, y in right_terms]
        # Conjugating i^u adds (-1)^u; multiplying i^u i^v adds (-1)^(uv).
        terms.extend(((1, u), (u, shifted)))
        equations = [x ^ shift(y) for x, y in zip(a, b)]
        equations.extend(a[i] ^ (value >> i & 1) for i in positions(mask))
        return self.evaluate(n + m, terms, equations, u ^ shifted)

    def _support(self, source, stop):
        """Affine basis of the support of one propagated computational state."""
        start, basis = source
        generators = {}
        equations = []
        for site in range(self.qubits):
            x, z, phase = 0, 1 << site, 2 * (basis >> site & 1)
            for op, i, *args in self.gates[start:stop]:
                bit = 1 << i
                if op == "H":
                    if x & z & bit:
                        phase += 2
                    if (x ^ z) & bit:
                        x ^= bit
                        z ^= bit
                elif op == "S":
                    if x & bit:
                        phase += 1
                        z ^= bit
                elif op == "X":
                    if z & bit:
                        phase += 2
                else:
                    other = 1 << args[0]
                    if x & bit:
                        x ^= other
                    if z & other:
                        z ^= bit
            while x:
                pivot = x.bit_length() - 1
                if pivot not in generators:
                    generators[pivot] = (x, z, phase % 4)
                    break
                y, w, p = generators[pivot]
                phase += p + 2 * ((z & y).bit_count() & 1)
                x ^= y
                z ^= w
            else:
                assert phase % 2 == 0
                equations.append((z << 1) | (phase // 2 & 1))
        free, forms = affine_solution(self.qubits, equations)
        assert free == len(generators)
        seed = sum((form & 1) << i for i, form in enumerate(forms[1:]))
        return seed, tuple(row[0] for row in generators.values())


class SparseExecution:
    def __init__(self, circuit, positives):
        self.circuit = circuit
        self.views = []
        positives = frozenset(positives)
        if any(not 0 <= z < (1 << circuit.address_bits) for z in positives):
            raise ValueError("Positive reference address outside the table")
        depth = 0
        terms = {(0, 0): ONE}
        for gate in circuit.gates:
            op = gate[0]
            if op in CLIFFORD:
                depth += 1
                continue
            if op in ("phase", "bit"):
                self.views.append((depth, tuple(terms.items())))
                marked = positives
            elif op == "mark":
                marked = (gate[1],)
            else:
                raise ValueError(f"Unknown operation {op}")
            incoming = tuple(terms.items())
            for address in marked:
                fiber = [address | (w << circuit.address_bits)
                         for w in range(1 << circuit.work_bits)]
                amplitudes = {
                    y: sum((c * circuit.kernels.amplitude(s, depth, y)
                            for s, c in incoming), ZERO) for y in fiber
                }
                for y, current in amplitudes.items():
                    delta = (amplitudes[y ^ (1 << gate[1])] - current
                             if op == "bit" else Gaussian(-2) * current)
                    key = depth, y
                    total = terms.get(key, ZERO) + delta
                    if total == ZERO:
                        terms.pop(key, None)
                    else:
                        terms[key] = total
        self.final = depth, tuple(terms.items())

    def probability(self, view, mask, value):
        depth, terms = view
        kernels = self.circuit.kernels
        total = 0
        for j, (s, c) in enumerate(terms):
            diagonal = kernels.overlap(s, s, depth, mask, value)
            assert diagonal.imag == 0 and diagonal.real >= 0
            total += c.squared() * diagonal.real
            for t, b in terms[:j]:
                cross = b.conjugate() * c * kernels.overlap(t, s, depth, mask, value)
                total += 2 * cross.real
        denominator = 1 << kernels.hadamards[depth]
        assert 0 <= total <= denominator
        return Fraction(total, denominator)

    def query_mass(self, mask, value):
        return sum((self.probability(v, mask, value) for v in self.views), Fraction())

    def acceptance(self):
        bit = 1 << self.circuit.output
        return self.probability(self.final, bit, bit)

    def heavy(self, threshold):
        circuit = self.circuit
        mask = (1 << circuit.address_bits) - 1
        workspace = 1 << circuit.work_bits
        possible = set()
        for depth, terms in self.views:
            for s, c in terms:
                seed, steps = circuit.kernels.support(s, depth)
                size = 1 << len(steps)
                scale = 1 << circuit.kernels.hadamards[s[0]]
                if (c.squared() * len(self.views) * workspace * len(terms) ** 2
                        < threshold * size * scale):
                    continue
                points = [seed]
                for shift in steps:
                    points.extend([p ^ shift for p in points])
                possible.update(p & mask for p in points)
        return [p for p in sorted(possible) if self.query_mass(mask, p) >= threshold]


class Circuit:
    def __init__(self, address_bits, work_bits, gates, output):
        qubits = address_bits + work_bits
        if min(address_bits, work_bits) < 0 or not 0 <= output < qubits:
            raise ValueError("Invalid register or output wire")
        self.address_bits = address_bits
        self.work_bits = work_bits
        self.gates = tuple(gates)
        self.output = output
        for gate in self.gates:
            op, *args = gate
            if op in CLIFFORD:
                valid = (len(args) == (2 if op == "CX" else 1)
                         and len(set(args)) == len(args)
                         and all(0 <= i < qubits for i in args))
            elif op == "bit":
                valid = len(args) == 1 and address_bits <= args[0] < qubits
            elif op == "mark":
                valid = len(args) == 1 and 0 <= args[0] < (1 << address_bits)
            else:
                valid = op == "phase" and not args
            if not valid:
                raise ValueError(f"Invalid gate {gate}")
        self.kernels = Kernels(qubits, self.gates)


def decide(circuit, read, log=None):
    """Only sparse completed tables are simulated. No promise checker is needed."""
    count = sum(g[0] in ("bit", "phase") for g in circuit.gates)
    cells = 1 << circuit.address_bits
    certificate = min(cells, (36 * count ** 2) ** 2)
    known = {}
    positives = set()
    votes = []
    for _ in range(2 * certificate + 1):
        run = SparseExecution(circuit, positives)
        probability = run.acceptance()
        if Fraction(1, 3) < probability < Fraction(2, 3):
            raise ValueError("A sparse completion violates the all-table gap")
        answer = int(probability >= Fraction(2, 3))
        votes.append(answer)
        if not count or len(known) == cells:
            if log is not None:
                log.append((answer, ()))
            return answer
        threshold = Fraction(1, 36 * count * certificate)
        new = [p for p in run.heavy(threshold) if p not in known]
        if log is not None:
            log.append((answer, tuple(new)))
        increased = False
        for p in new:
            known[p] = read(p)
            if known[p]:
                positives.add(p)
                increased = True
        if not increased:
            return answer
    return int(2 * sum(votes) > len(votes))
