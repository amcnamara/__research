"""Proper signed 3-CNF permissions and one-bit projections into actual binary clause lists."""

from itertools import combinations, product
from math import comb

from pinned_gate_sign_cnf import PinnedGateCNF, zero_pad_rows


def as_mask(names):
    return sum(1 << i for i in names)


def row_holds(row, word):
    return any(((word >> (abs(v)-1)) & 1) == (v > 0) for v in row)


def clause_catalogue(n):
    return [tuple(v if b else -v for v, b in zip(names, signs))
            for names in combinations(range(1,n+1), 3) for signs in product((0,1), repeat=3)]


def false_polynomials(n, rows):
    """Multilinear false-corner coefficient vectors over the binary field."""
    terms = [s for j in range(4) for s in combinations(range(1,n+1), j)]
    index = {s:i for i,s in enumerate(terms)}
    result = []
    for row in rows:
        # A negative literal is false at one. A positive literal contributes (1+x).
        ones = [abs(v) for v in row if v < 0]
        zeros = [v for v in row if v > 0]
        result.append(as_mask(index[tuple(sorted((*ones, *extra)))]
                              for j in range(len(zeros)+1) for extra in combinations(zeros, j)))
    return terms, result


def rank_of(vectors):
    basis = {}
    for value in vectors:
        while value:
            pivot = value.bit_length()-1
            if pivot not in basis:
                basis[pivot] = value
                break
            value ^= basis[pivot]
    return len(basis)


def write_fields(rows, address_bits):
    """Little-endian nonzero binary variable address followed by its sign bit, per literal."""
    word = 0
    offset = 0
    for row in rows:
        if len(row) != 3 or len({abs(x) for x in row}) != 3:
            raise ValueError("expected a proper triple of distinct variables")
        for literal in row:
            if not 0 < abs(literal) < 1 << address_bits:
                raise ValueError("variable is outside the declared address field")
            field = abs(literal) | (int(literal < 0) << address_bits)
            word |= field << offset
            offset += address_bits+1
    return word


def read_fields(word, row_count, address_bits):
    if word < 0 or word.bit_length() > 3*row_count*(address_bits+1):
        raise ValueError("word exceeds declared array")
    mask = (1 << address_bits)-1
    rows = []
    for _ in range(row_count):
        row = []
        for _ in range(3):
            name = word & mask
            if not name:
                raise ValueError("zero is not a variable name")
            row.append(-name if word & (1 << address_bits) else name)
            word >>= address_bits+1
        if len(set(map(abs,row))) != 3:
            raise ValueError("row repeats a variable")
        rows.append(tuple(row))
    return tuple(rows)


class ExactThree(PinnedGateCNF):
    """Forced prefix thresholds one through four, with three false pad names."""
    def either(self, a, b):
        if a == self.pad:
            return b
        if b == self.pad or a == b:
            return a
        z = len(self.values)
        self.values.append(self.values[a] | self.values[b])
        self.rows.extend(((a,b,-z), (-a,z,self.pad), (-b,z,self.pad)))
        return z

    def __init__(self, size, word):
        if size < 3:
            raise ValueError("need at least three old choices")
        super().__init__(size,word,pin_inputs=False)
        previous = [self.pad]*4
        for x in range(1,size+1):
            both = [self.conjunction(x,wire) for wire in previous[:3]]
            previous = [self.either(previous[0],x),
                        *(self.either(old,more) for old,more in zip(previous[1:],both))]
        self.require_true(previous[2])
        if previous[3] != self.pad:
            self.rows.append((-previous[3],self.pad,self.second))


class AddressedTripleChoices:
    """One permission per triple, or a boundary between consecutive positive control bits."""
    def __init__(self, size):
        base = ExactThree(size,0)
        self.size = size
        self.offset = 1 << (len(base.values)-1).bit_length()
        self.variables = 3*self.offset+size
        self.address_bits = self.variables.bit_length()
        self.triples = tuple(combinations(range(1,size+1),3))
        assert len(self.triples) == comb(size,3)
        self.choices = tuple(as_mask(i-1 for i in triple) for triple in self.triples)

        # The 00 and 11 banks agree with the old bit. The 01 and 10 banks are false.
        # Pin unused address holes as well, so a feasible old word determines all declared names.
        used = set(range(1,len(base.values)))
        for i in range(1,size+1):
            alias = 3*self.offset+i
            base.require_equal(i, alias)
            used.add(alias)
        for v in range(1,self.variables+1):
            if v not in used:
                base.rows.append((-v,base.pad,base.second))
        self.fixed = tuple(base.rows)
        assert all(len(set(map(abs,row))) == 3 for row in self.fixed)
        assert len(set(tuple(sorted(row)) for row in self.fixed)) == len(self.fixed)

    def extension(self, old):
        base = ExactThree(self.size,old)
        _, word = base.finish()
        return word | (old << (3*self.offset))

    def permission_rows(self, permission):
        rows = [*self.fixed]
        for i,(a,b,c) in enumerate(self.triples):
            address = a+self.offset*((permission >> i) & 1)
            rows.append((-address,-b,-c))
        return tuple(rows)

    def boundary_rows(self, controls):
        rows = [*self.fixed]
        count = len(self.triples)
        for i,(a,b,c) in enumerate(self.triples):
            left = 1 if i == 0 else (controls >> (i-1)) & 1
            right = 0 if i+1 == count else (controls >> i) & 1
            rows.extend(((-(a+left*self.offset),-b,-c),
                         (-(a+(2+right)*self.offset),-b,-c)))
        return tuple(rows)

    def enabled(self, controls):
        bits = (controls << 1) | 1
        full = (1 << len(self.triples))-1
        return bits & ~(bits >> 1) & full


class MobileAddressRows:
    """A monotone sequence of proper raw lists, with one changing address field per step."""
    def __init__(self, height, count, phases, *, distinct=False, use_all_names=False):
        if height < phases+1 or phases < 2 or count < 1:
            raise ValueError("need a complete period between two neutral endpoints")
        self.height = height
        self.count = count
        self.phases = tuple(range(4,4+phases))
        high = 1 << height
        self.addresses = [high+(1 << i)-1 for i in range(height+1)]
        self.variables = self.addresses[-1]
        self.address_bits = self.variables.bit_length()
        self.fixed = zero_pad_rows((1,2,3))
        self.fixed.extend((-x,-y,1) for x,y in combinations(self.phases,2))
        self.periodic = tuple(self.phases[(i-1) % phases] for i in range(1,height))
        self.fixed.extend(((self.addresses[0],1,2), (self.addresses[-1],1,2)))
        for z, x in zip(self.addresses[1:-1], self.periodic, strict=True):
            self.fixed.extend(((-z,x,1), (z,-x,1)))
        end = self.phases[-1]+2
        if distinct:
            while comb(end-self.phases[-1],2) < count:
                end += 1
        if end >= high:
            raise ValueError("too many distinct filler pairs for this address bank")
        filler = list(range(self.phases[-1]+1,end+1))
        self.fixed.extend((-f,1,2) for f in filler)
        pairs = tuple(combinations(filler,2))
        self.pads = pairs[:count] if distinct else (pairs[0],)*count
        if use_all_names:
            used = {abs(v) for row in self.fixed for v in row}
            self.fixed.extend((-v,1,2) for v in range(1,self.variables+1) if v not in used)
        self.fixed = tuple(self.fixed)

    def rows(self, step):
        if not 0 <= step <= self.count*self.height:
            raise ValueError("step outside the list sequence")
        finished, progress = divmod(step,self.height)
        mobile = []
        for i,(a,b) in enumerate(self.pads):
            if i < finished:
                value = self.addresses[-1]
            elif i == finished:
                value = self.addresses[progress]
            else:
                value = self.addresses[0]
            mobile.append((value,a,b))
        return (*self.fixed,*mobile)

    def extension(self, phase):
        true = [self.addresses[0],self.addresses[-1]]
        if phase is not None:
            true.append(phase)
        true.extend(z for z, c in zip(self.addresses[1:-1],self.periodic) if phase == c)
        return as_mask(v-1 for v in true)


class ModularAddressCube:
    """Positive raw-address copies force a running one-hot residue on every input."""
    def __init__(self, height, slots, modulus):
        if height < 2 or slots < 1 or modulus < 2:
            raise ValueError("need a nonempty modular walk with a separate table bank")
        self.height = height
        self.slots = slots
        self.modulus = modulus
        self.block = 1 << height
        self.table = [[(v+1)*self.block+a for a in range(self.block)] for v in range(modulus)]
        start = (modulus+1)*self.block
        self.states = [[start+i*modulus+j for j in range(modulus)] for i in range(slots+1)]
        self.variables = self.states[-1][-1]
        self.address_bits = self.variables.bit_length()
        self.true_table = []
        fixed = zero_pad_rows((1,2,3))
        for v, group in enumerate(self.table):
            for a, name in enumerate(group):
                value = a.bit_count() % modulus == v
                fixed.append((name if value else -name,1,2))
                if value:
                    self.true_table.append(name)
        fixed.extend((-name,1,2) for name in range(4,self.block))
        fixed.append((self.states[0][0],1,2))
        for state in self.states:
            fixed.extend((-a,-b,1) for a,b in combinations(state,2))
        self.fixed = tuple(fixed)

    def addresses(self, data):
        return [(data >> (i*self.height)) & (self.block-1) for i in range(self.slots)]

    def rows(self, data):
        rows = list(self.fixed)
        for i,a in enumerate(self.addresses(data)):
            for j, previous in enumerate(self.states[i]):
                for v, group in enumerate(self.table):
                    rows.append((-previous,-group[a],self.states[i+1][(j+v) % self.modulus]))
        return tuple(rows)

    def extension(self, data):
        total = 0
        true = [*self.true_table,self.states[0][0]]
        for i,a in enumerate(self.addresses(data),1):
            total = (total+a.bit_count()) % self.modulus
            true.append(self.states[i][total])
        return as_mask(v-1 for v in true)
