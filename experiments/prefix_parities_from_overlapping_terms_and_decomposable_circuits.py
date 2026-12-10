"""Acquire cumulative swap parity from the supplied predicate description."""

from collections import Counter
from functools import lru_cache

from addressing_every_field_of_a_public_hall_candidate import CandidateBits
from physical_clause_queries_on_a_two_lane_hall_clock import TwoLaneBoard


def prefix_cylinders(width, stop):
    """Disjoint fixed-prefix cubes of the lexicographic interval [0, stop)."""
    if width < 0 or not 0 <= stop <= (1 << width):
        raise ValueError("Invalid prefix length")
    if stop == 1 << width:
        yield 0, 0
        return
    full = (1 << width)-1
    for i in range(width-1, -1, -1):
        bit = 1 << i
        if stop & bit:
            fixed = full ^ (bit-1)
            yield fixed, stop & (full ^ (2*bit-1))


def intersection(a, b):
    fixed, values = a
    more, target = b
    if (values ^ target) & fixed & more:
        return None
    return fixed | more, values | target


class TermUnion:
    """Terms are pairs of masks (fixed coordinates, values) on the time address."""

    def __init__(self, width, terms, *, overlap_cap):
        if width < 0 or overlap_cap < 0:
            raise ValueError("Invalid width or overlap bound")
        self.width = width
        self.full = (1 << width)-1
        self.terms = tuple(terms)
        if any(f < 0 or f > self.full or v < 0 or v & ~f for f, v in self.terms):
            raise ValueError("Malformed literal term")
        odd = set()
        self.consistent = Counter()
        pending = [(0, (0, 0), 0)]
        while pending:
            first, cube, arity = pending.pop()
            for j in range(first, len(self.terms)):
                merged = intersection(cube, self.terms[j])
                if merged is None:
                    continue
                if arity+1 > overlap_cap:
                    raise ValueError("The described terms exceed the supplied simultaneous overlap")
                self.consistent[arity+1] += 1
                if merged in odd:
                    odd.remove(merged)
                else:
                    odd.add(merged)
                pending.append((j+1, merged, arity+1))
        self.odd = tuple(sorted(odd))

    def value(self, address):
        return int(any(address & fixed == values for fixed, values in self.terms))

    def prefix(self, stop):
        return cube_prefix(self.width, self.odd, stop)


def cube_prefix(width, cubes, stop):
    full = (1 << width)-1
    total = 0
    for prefix in prefix_cylinders(width, stop):
        for cube in cubes:
            merged = intersection(cube, prefix)
            if merged is not None and merged[0] == full:
                total ^= 1
    return total


class ArithmeticSelector:
    """XOR and product DAG with constants and indexed leaves over the two-element field."""

    def __init__(self, width):
        self.width = width
        self.nodes = []
        self.support = []
        self.overlaps = []
        self.zero = self._put("constant", 0, 0, 0)
        self.one = self._put("constant", 1, 0, 0)
        self.variables = tuple(self._put("input", i, 0, 1 << i) for i in range(width))

    def _put(self, op, a, b, scope):
        index = len(self.nodes)
        self.nodes.append((op, a, b))
        self.support.append(scope)
        return index

    def join(self, op, a, b):
        if op not in ("xor", "and") or not (0 <= a < len(self.nodes) and 0 <= b < len(self.nodes)):
            raise ValueError("Invalid circuit gate")
        scope = self.support[a] | self.support[b]
        index = self._put(op, a, b, scope)
        if op == "and" and self.support[a] & self.support[b]:
            self.overlaps.append(index)
        return index

    def evaluate(self, word):
        result = []
        for op, a, b in self.nodes:
            if op == "input":
                value = (word >> a) & 1
            elif op == "constant":
                value = a
            elif op == "xor":
                value = result[a] ^ result[b]
            else:
                value = result[a] & result[b]
            result.append(value)
        return result[-1]

    def boundary(self, root):
        shared = 0
        for node in self.overlaps:
            if node <= root:
                _, a, b = self.nodes[node]
                shared |= self.support[a] & self.support[b]
        return shared

    def prefix(self, stop, *, root=None, boundary_cap=0):
        root = len(self.nodes)-1 if root is None else root
        if not 0 <= root < len(self.nodes):
            raise ValueError("Invalid output wire")
        shared = self.boundary(root)
        if shared.bit_count() > boundary_cap:
            raise ValueError("The product boundary exceeds the given cap")
        full = (1 << self.width)-1
        answer = 0
        for pinned, values in prefix_cylinders(self.width, stop):
            if (full ^ pinned) & ~self.support[root]:
                continue  # An unused free input duplicates every assignment.
            more = shared & ~pinned
            submask = more
            while True:
                answer ^= self._restricted(root, pinned | more, values | submask)
                if submask == 0:
                    break
                submask = (submask-1) & more
        return answer

    def _restricted(self, root, pinned, values):
        free = ((1 << self.width)-1) ^ pinned
        counts = []
        for i, (op, a, b) in enumerate(self.nodes[:root+1]):
            if op == "input":
                value = (values >> a) & 1 if pinned & (1 << a) else 1
            elif op == "constant":
                value = a
            elif op == "and":
                value = counts[a] & counts[b]
            else:
                needed = self.support[i] & free
                left = counts[a] if not needed & ~self.support[a] else 0
                right = counts[b] if not needed & ~self.support[b] else 0
                value = left ^ right
            counts.append(value)
        return counts[-1]


def fold(circuit, op, wires):
    it = iter(wires)
    result = next(it, circuit.one if op == "and" else circuit.zero)
    for item in it:
        result = circuit.join(op, result, item)
    return result


def relation(circuit, sites, accept):
    """Disjoint satisfying minterms of a relation of arity at most three."""
    terms = []
    for pattern in range(1 << len(sites)):
        bits = tuple((pattern >> j) & 1 for j in range(len(sites)))
        if accept(bits):
            literals = [circuit.variables[s] if bit else
                        circuit.join("xor", circuit.one, circuit.variables[s])
                        for s, bit in zip(sites, bits)]
            terms.append(fold(circuit, "and", literals))
    return fold(circuit, "xor", terms)


def product_of_clause_and_equality_layers(width, clauses):
    """Count-preserving compiler, including declared variables with zero original uses."""
    clauses = [tuple(row) for row in clauses]
    if any(len(row) > 3 or any(not 1 <= abs(v) <= width for v in row) for row in clauses):
        raise ValueError("Expected clauses of width at most three")
    original = set(range(1, width+1))
    used = {abs(v) for row in clauses for v in row}
    for v in sorted(original-used):
        width += 1
        # A fresh copy gives a unique extension at either value of the unused original.
        clauses += [(-v, width), (v, -width)]
    clones = [[] for _ in range(width+1)]
    split = []
    next_id = 1
    for row in clauses:
        new_row = []
        for lit in row:
            clones[abs(lit)].append(next_id)
            new_row.append(next_id if lit > 0 else -next_id)
            next_id += 1
        split.append(tuple(new_row))
    for cycle in clones:
        if len(cycle) > 1:
            split.extend((-a, b) for a, b in zip(cycle, cycle[1:]+cycle[:1]))

    incidence = [[] for _ in range(next_id)]
    total = sum(map(len, split))
    circuit = ArithmeticSelector(total)
    clause_gates = []
    i = 0
    for row in split:
        sites = list(range(i, i+len(row)))
        i += len(row)
        for lit, site in zip(row, sites):
            incidence[abs(lit)].append(site)
        clause_gates.append(relation(circuit, sites, lambda bits:
                                     any(x ^ (lit < 0) for x, lit in zip(bits, row))))
    clause_gate = fold(circuit, "and", clause_gates)
    eq_gates = [relation(circuit, sites, lambda bits: len(set(bits)) <= 1)
                for sites in incidence[1:]]
    equal_gate = fold(circuit, "and", eq_gates)
    circuit.join("and", clause_gate, equal_gate)
    return circuit, split, incidence[1:]


def named_word(width, predicate, prefix, *, extra=None):
    board = TwoLaneBoard(1 << width, predicate, extra=extra)
    # The bound keeps a sequence of unrelated named reads within polynomial space.
    primitive = lru_cache(maxsize=256)(prefix)
    return board, CandidateBits(board.side, lambda i: board.witness_prefix(i, primitive))


def word_from_terms(width, terms, *, overlap_cap, extra=None):
    source = TermUnion(width, terms, overlap_cap=overlap_cap)
    return named_word(width, source.value, source.prefix, extra=extra)


def word_from_circuit(circuit, *, extra=None, boundary_cap=0):
    if circuit.boundary(len(circuit.nodes)-1).bit_count() > boundary_cap:
        raise ValueError("The product boundary exceeds the given cap")
    return named_word(circuit.width, circuit.evaluate,
                      lambda k: circuit.prefix(k, boundary_cap=boundary_cap), extra=extra)
