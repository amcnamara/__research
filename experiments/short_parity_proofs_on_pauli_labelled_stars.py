"""Construct short scalar XOR contradictions using actual numbered Pauli-refined SAT rows."""

from collections import defaultdict

from rounding_named_pauli_clause_measurements import multiply, symplectic

IDENTITY = (0, 0)
MINUS = (0, 1)


def product(a, b, width):
    """Product of two commuting signed Hermitian Pauli labels."""
    phase = multiply(a[0], b[0], width)
    if phase & 1:
        raise ValueError("The two Pauli directions must commute")
    return a[0] ^ b[0], a[1] ^ b[1] ^ (phase // 2)


def minus(a, bit=1):
    return a[0], a[1] ^ bit


def independent_basis(vectors):
    pivots = {}
    for value in vectors:
        while value:
            lead = value.bit_length() - 1
            if lead not in pivots:
                pivots[lead] = value
                break
            value ^= pivots[lead]
    return list(pivots.values())


def uniform_vector(basis, rng):
    coefficients = rng.getrandbits(len(basis))
    value = 0
    for j, vector in enumerate(basis):
        if coefficients >> j & 1:
            value ^= vector
    return value


def signed_frame(width, pairs, rng):
    """Sample an ordered partial symplectic basis and independent signs exactly."""
    basis = [1 << j for j in range(2 * width)]
    frame = []
    for _ in range(pairs):
        a = 0
        while not a:
            a = uniform_vector(basis, rng)
        b = uniform_vector(basis, rng)
        while not symplectic(a, b, width):
            b = uniform_vector(basis, rng)
        frame.append(((a, rng.getrandbits(1)), (b, rng.getrandbits(1))))
        basis = independent_basis(v ^ (a if symplectic(v,b,width) else 0)
                                    ^ (b if symplectic(v,a,width) else 0) for v in basis)
    return frame


def contextual_lines(frame, width):
    (x1,z1),(x2,z2) = frame[:2]
    def row(a,b):
        return a,b,product(a,b,width)
    rows = [row(x1,x2),row(z2,z1),row(product(x1,z2,width),product(x2,z1,width))]
    lines = rows + list(zip(*rows))
    assert [product(a,b,width) == c for a,b,c in lines] == [True]*5+[False]
    return lines


def raw_preimage(label, direction, width, rng):
    """Choose uniformly from the printer digits that map to the specified label."""
    axis, sign = label
    assert not symplectic(axis,direction,width)
    if direction and rng.getrandbits(1):
        size = 1 << width
        dual = ((direction & (size-1)) << width) | (direction >> width)
        axis ^= dual & -dual
    return 2*axis + sign


def address(lift, pivot, digits):
    value = 0
    for digit in reversed(digits):
        value = value*lift.radix + digit
    return value*lift.radix + 2*pivot[0] + pivot[1]


def target(row):
    return 1 ^ (sum(literal < 0 for literal in row) % 2)


class PrintedConflict:
    """The old conflict consists of at most ten (star number, row position) pairs."""

    def __init__(self, lift, old_conflict, rng):
        self.lift = lift
        self.rng = rng
        self.conflict = list(old_conflict)
        used = defaultdict(set)
        for block, slot in self.conflict:
            used[block].add(slot)
        self.rows = {b: lift.groups[lift.pivots[b]] for b in used}
        self.companion = {b: next(j for j in range(len(self.rows[b])) if j not in slots)
                          for b, slots in used.items()}

    def compare(self, block, slot, pivot, left1, left2):
        """Equate two focal-row sums through one unchanged companion-row pair."""
        digits = [self.rng.randrange(self.lift.radix) for _ in self.rows[block]]
        result = []
        for left in (left1,left2):
            digits[slot] = raw_preimage(left,pivot[0],self.lift.width,self.rng)
            key = address(self.lift,pivot,digits)
            result.extend(((block,key,slot),(block,key,self.companion[block])))
        return result

    def additive(self, block, slot, d, c, g, k):
        """Derive u(g)+u(k)=u(gk) for u(g)=E_y(cg)+E_y(c)."""
        width = self.lift.width
        h = target(self.rows[block][slot])
        offset = product(d,c,width)
        first = product(d,g,width)
        def pivot(axis):
            return minus(product(offset,axis,width),h)
        return (self.compare(block,slot,pivot(g),first,d) +
                self.compare(block,slot,pivot(product(g,k,width)),first,d))

    def sign_switch(self, block, slot, d, c, lines):
        result = []
        for g,k,last in lines:
            result.extend(self.additive(block,slot,d,c,g,k))
            if product(g,k,self.lift.width) != last:
                result.extend(self.additive(block,slot,d,c,MINUS,last))
        return result

    def build(self):
        width = self.lift.width
        if width < 2:
            raise ValueError("A contextual square needs at least two qubits")
        frame = signed_frame(width,4 if width >= 4 else 2,self.rng)
        lines = contextual_lines(frame,width)
        plane = [IDENTITY]
        if width >= 4:
            first, second = frame[2][0],frame[3][0]
            plane = [first,second,product(first,second,width)]
        proof = []
        for shift,pivot in enumerate(plane):
            d = plane[(shift+1) % len(plane)]
            c = plane[(shift+2) % len(plane)]
            assert product(d,c,width) == pivot
            anchors = {b:self.rng.randrange(self.lift.radix) for b in self.rows}
            for block,slot in self.conflict:
                digits = [self.rng.randrange(self.lift.radix) for _ in self.rows[block]]
                digits[self.companion[block]] = anchors[block]
                digits[slot] = raw_preimage(d,pivot[0],width,self.rng)
                key = address(self.lift,pivot,digits)
                proof.extend(((block,key,slot),(block,key,self.companion[block])))
                if target(self.rows[block][slot]):
                    proof.extend(self.sign_switch(block,slot,d,c,lines))
        return proof


def masked_equation(row, mask):
    selected = [literal for j,literal in enumerate(row) if mask >> j & 1]
    return {abs(literal) for literal in selected}, target(selected)


def ordinary_row(lift, record):
    block,key,slot = record
    return lift.star(block,key)[slot]


def microscopic_rows(lift, record, decorated):
    """The four indexed masks whose XOR equals one signed ordinary equation."""
    block,key,slot = record
    original = ordinary_row(lift,record)
    number = (block*lift.repeats+key)*len(lift.groups[lift.pivots[block]])+slot
    anchor = 1+lift.offset+len(lift.pivots)*lift.repeats
    fresh = anchor + number*(13 if decorated else 10)
    stride = 7 if decorated else 5
    start = number*(25 if decorated else 19)
    previous = anchor
    result = []
    for j,literal in enumerate(original):
        vertex = fresh + j*(4 if decorated else 3) + 1
        result.append((start+j*stride,(previous,-vertex,literal),7))
        previous = vertex
    pad = fresh + (13 if decorated else 10)
    result.append((start+3*stride,(anchor,previous,pad),3))
    return result
