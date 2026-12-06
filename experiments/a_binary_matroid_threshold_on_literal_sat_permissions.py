"""Represent binary matrix column rank by the first balanced cubic SAT-rank comparison."""

from functools import lru_cache
from itertools import combinations, islice
from math import comb

from pinned_gate_sign_cnf import PinnedGateCNF
from sat_witness_inversions_on_permissions_and_binary_addresses import false_polynomials, rank_of
from witness_probe_isolation import BinaryField


class EvaluationField(BinaryField):
    """Use the existing field operations with an irreducible polynomial at any bit width."""
    def __init__(self, bits):
        if bits < 1:
            raise ValueError("a binary field must have positive degree")
        if bits <= 5:
            super().__init__(bits)
            return
        self.bits = bits
        self.size = 1 << bits
        for polynomial in range(self.size+1, 2*self.size, 2):
            for divisor in range(3, 1 << (bits//2+1), 2):
                rest = polynomial
                while rest.bit_length() >= divisor.bit_length():
                    rest ^= divisor << (rest.bit_length()-divisor.bit_length())
                if not rest:
                    break
            else:
                self.modulus = polynomial
                return
        raise ArithmeticError("no irreducible binary polynomial of the requested degree")


@lru_cache(maxsize=8)
def local_monomials(signs):
    row = tuple((i+1)*s for i,s in enumerate(signs))
    terms,vectors = false_polynomials(3,[row])
    return [tuple(i-1 for i in term) for j,term in enumerate(terms) if vectors[0] >> j & 1]


def sparse_clause_vectors(rows):
    """Use only monomials occurring in the actual received rows."""
    terms = {}
    vectors = []
    for row in rows:
        names = tuple(map(abs,row))
        signs = tuple(1 if v > 0 else -1 for v in row)
        vector = 0
        for local in local_monomials(signs):
            term = tuple(sorted(names[j] for j in local))
            if term not in terms:
                terms[term] = len(terms)
            vector |= 1 << terms[term]
        vectors.append(vector)
    return terms,vectors


class LinearClauseProgram(PinnedGateCNF):
    """Record an F2 form at each parity wire, with the existing proper signed gate printer."""
    def __init__(self, dimension):
        super().__init__(dimension,0,pin_inputs=False)
        self.dimension = dimension
        self.values[1:dimension+1] = [1 << i for i in range(dimension)]
        self.shared = {}

    def add(self, a, b):
        if a == b:
            return self.pad
        if a == self.pad:
            return b
        if b == self.pad:
            return a
        key = tuple(sorted((a,b)))
        if key not in self.shared:
            self.shared[key] = self.xor(*key)
        return self.shared[key]

    def sum_wires(self, terms):
        output = self.pad
        for term in terms:
            output = self.add(output,term)
        return output

    def add_named_output(self, source):
        third = self.second+1
        return self.xor(self.pad if source == third else source,third)


class MatroidPermissionPrint:
    """Fixed proper rows plus one optional original signed coordinate per matrix column."""
    def __init__(self, program, outputs, threshold=None, *, names=None):
        output_names = [program.add_named_output(wire) for wire in outputs]
        self.forms = tuple(program.values)
        minimum_names = max(16,len(self.forms)-1)
        self.n = minimum_names if names is None else names
        if self.n < minimum_names:
            raise ValueError("insufficient names for this rank projection")
        self.dimension = sum(comb(self.n,i) for i in range(4))
        self.columns = tuple(self.forms[v] for v in output_names)
        self.threshold = program.dimension if threshold is None else threshold
        if not 1 <= self.threshold <= program.dimension:
            raise ValueError("rank cutoff outside the generator dimension")
        self.gates = tuple(program.rows)
        u,v = program.pad,program.second
        self.pad_corners = tuple(row for z in output_names
                                 for row in ((-z,-u,v),(-z,u,-v),(-z,-u,-v)))
        self.options = tuple((-z,u,v) for z in output_names)
        self.base = self.gates+self.pad_corners
        self.base_rank = rank_of(sparse_clause_vectors(self.base)[1])
        self.fill_count = self.dimension-self.dimension//2-self.threshold-self.base_rank
        self.used_scopes = {tuple(sorted(map(abs,row))) for row in (*self.base,*self.options)}
        if not 0 <= self.fill_count <= comb(self.n,3)-len(self.used_scopes):
            raise ValueError("not enough independent cubic scopes to set the middle comparison")

    @classmethod
    def from_columns(cls, dimension, columns, threshold=None, *, names=None):
        program = LinearClauseProgram(dimension)
        outputs = []
        for column in columns:
            if not 0 <= column < 1 << dimension:
                raise ValueError("column exceeds its declared dimension")
            outputs.append(program.sum_wires(j+1 for j in range(dimension) if column >> j & 1))
        return cls(program,outputs,threshold,names=names)

    def filler_rows(self):
        scopes = (t for t in combinations(range(1,self.n+1),3) if t not in self.used_scopes)
        return (tuple(-v for v in t) for t in islice(scopes,self.fill_count))

    def selected_rows(self, absences):
        if not 0 <= absences < 1 << len(self.options):
            raise ValueError("absence mask exceeds the original column count")
        return [row for j,row in enumerate(self.options) if not absences >> j & 1]

    def first_bit(self, rank):
        return max(0,self.dimension-1-rank) >= self.dimension//2


def reed_solomon_program(field, coefficient_count, length):
    """Binary linear gates evaluating a polynomial on the first length field elements."""
    bits = field.bits
    if not 1 <= coefficient_count <= length <= field.size:
        raise ValueError("invalid evaluation length or coefficient count")
    program = LinearClauseProgram(bits * coefficient_count)
    zero = (program.pad,) * bits

    def scale(value, scalar):
        if scalar == 0:
            return zero
        if scalar == 1:
            return value
        columns = [field.multiply(1 << i, scalar) for i in range(bits)]
        return tuple(program.sum_wires(wire for wire, column in zip(value, columns)
                                       if column >> j & 1) for j in range(bits))

    def evaluate_constant(coefficients, point):
        result = 0
        for degree, coefficient in coefficients.items():
            result ^= field.multiply(coefficient, field.power(point, degree))
        return result

    # The additive vanishing polynomial of span(1,2,...,2^(t-1)).
    subspaces = [{1: 1}]
    for level in range(bits-1):
        old = subspaces[-1]
        value = evaluate_constant(old, 1 << level)
        new = {2*j: field.multiply(c,c) for j,c in old.items()}
        for degree, coefficient in old.items():
            new[degree] = new.get(degree, 0) ^ field.multiply(value, coefficient)
        subspaces.append({j: c for j,c in new.items() if c})

    def remainder(polynomial, offset, level):
        divisor = dict(subspaces[level])
        divisor[0] = evaluate_constant(divisor, offset)
        size = 1 << level
        rest = list(polynomial)
        for degree in range(len(rest)-1, size-1, -1):
            lead = rest[degree]
            if lead == zero:
                continue
            for power, scalar in divisor.items():
                if power == size or not scalar:
                    continue
                position = degree-size+power
                increment = scale(lead, scalar)
                rest[position] = tuple(program.add(a,b) for a,b in zip(rest[position], increment))
        return rest[:size]

    def descend(polynomial, offset, level):
        if level == 0:
            return list(polynomial[0])
        half = 1 << (level-1)
        outputs = []
        for child in (offset, offset+half):
            if child < length:
                next_polynomial = remainder(polynomial, child, level-1)
                outputs.extend(descend(next_polynomial, child, level-1))
        return outputs

    inputs = [tuple(range(i*bits+1,(i+1)*bits+1)) for i in range(coefficient_count)]
    outputs = descend(inputs + [zero]*(field.size-coefficient_count), 0, bits)
    return program,outputs
