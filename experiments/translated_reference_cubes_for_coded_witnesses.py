"""A parsimonious SAT lift and deterministic decoding from translated reference cubes."""

from dataclasses import dataclass
from functools import lru_cache

from balanced_native_witnesses_from_seven_windows import balanced_physical_layout, reference_switch
from completing_balanced_physical_witnesses import balanced_full_sampler
from counting_witnesses_from_coarse_physical_bits import canonical_input
from relative_quotient_padding import irreducible
from semilinear_shift_grouping import xor_clauses
from tempering_the_balanced_reference_index import legal_crossing, literal_true, named_report, report_addresses
from weak_literal_advice import Field, kernel_vector


def ceil_div(x, y):
    return (x+y-1)//y


@lru_cache(maxsize=4)
def evaluation_field(bits):
    return Field(irreducible(bits))


def quotient(numerator, denominator, field):
    """Divide two finite-field polynomials with low coefficients first."""
    top, bottom = list(numerator), list(denominator)
    while top and not top[-1]:
        top.pop()
    while bottom and not bottom[-1]:
        bottom.pop()
    if not bottom:
        return None
    result = [0]*max(0,len(top)-len(bottom)+1)
    inverse = field.power(bottom[-1],field.q-2)
    while len(top) >= len(bottom):
        shift = len(top)-len(bottom)
        scale = field.table[top[-1]][inverse]
        result[shift] = scale
        for i,c in enumerate(bottom):
            top[i+shift] ^= field.table[scale][c]
        while top and not top[-1]:
            top.pop()
    return None if top else result


def rs_candidate(points, dimension, field):
    """Interpolate with an error locator on the retained (address, value) pairs."""
    if len(points) < dimension:
        return None
    errors = (len(points)-dimension)//2
    top_size = dimension+errors
    rows = []
    for x,y in points:
        powers = [1]
        for _ in range(max(top_size-1,errors)):
            powers.append(field.table[powers[-1]][x])
        rows.append(powers[:top_size]+[field.table[y][c] for c in powers[:errors+1]])
    try:
        solution = kernel_vector(rows,top_size+errors+1,field)
    except StopIteration:
        return None
    coefs = quotient(solution[:top_size],solution[top_size:],field)
    if coefs is None or len(coefs)>dimension:
        return None
    return tuple(coefs+[0]*(dimension-len(coefs)))


@dataclass(frozen=True)
class ReferenceFlag:
    center: int
    order: tuple

    def cube(self, level):
        n = len(self.order)
        if (not 0 <= self.center < 1 << n or not 0 <= level <= n or
                set(self.order) != set(range(n))):
            raise ValueError("expected a center and a full coordinate order")
        return self.center, sum(1 << v for v in self.order[:level])


class CodedSource:
    def __init__(self, message_bits, clauses):
        if type(message_bits) is not int or message_bits < 1:
            raise ValueError("at least one original variable is required")
        self.t = message_bits
        self.original = canonical_input(self.t,clauses)
        b = 1
        while 1 << b < 16*ceil_div(self.t,b):
            b += 1
        self.bits = b
        self.field = evaluation_field(b)
        self.q = self.field.q
        self.dimension = ceil_div(self.t,b)
        self.inner = tuple(sum(((a&u).bit_count()%2) << u for u in range(self.q))
                           for a in range(self.q))
        masks = []
        for z in range(self.q):
            basis = [self.field.table[1 << (i%b)][self.field.power(z,i//b)] for i in range(self.t)]
            for u in range(self.q):
                masks.append(sum(((a&u).bit_count()%2) << i for i,a in enumerate(basis)))
        self.masks = tuple(masks)
        zero = self.t+1
        self.rows = [tuple(row) if row else (zero,) for row in self.original]
        self.rows.append((-zero,))
        wires = {0:zero}
        self.gates = []
        core = zero
        for mask in self.masks:
            prefix = 0
            while prefix != mask:
                bit = (mask^prefix) & -(mask^prefix)
                new = prefix | bit
                if new not in wires:
                    core += 1
                    wires[new] = core
                    self.gates.append((new,core))
                    self.rows.extend(sorted(xor_clauses((wires[prefix],bit.bit_length(),core),0)))
                prefix = new
        self.core = core
        helpers = sum(len(row)==3 for row in self.rows)
        self.panel_size = self.q**2
        # All copies use binary equality, so they create no comparator OR helpers.
        self.repetitions = max(1,ceil_div(15*(core+helpers+1),self.panel_size),
                               ceil_div(4096*(self.t+1),self.panel_size))
        for rep in range(self.repetitions):
            start = core+rep*self.panel_size+1
            for u,mask in enumerate(self.masks):
                a,bout = wires[mask],start+u
                self.rows.extend(((-a,bout),(a,-bout)))
        self.size = core+self.panel_size*self.repetitions
        self.full_size = self.size+helpers+1
        self.distance = (self.q-self.dimension+1)*self.repetitions*self.q//2

    def satisfies(self, word):
        return 0 <= word < 1 << self.t and all(
            any(literal_true(v,word) for v in row) for row in self.original)

    def extension(self, word):
        if not 0 <= word < 1 << self.t:
            raise ValueError("invalid original message")
        value = word | sum(((word&mask).bit_count()%2) << (wire-1) for mask,wire in self.gates)
        panel = sum(((word&mask).bit_count()%2) << j for j,mask in enumerate(self.masks))
        return value | sum(panel << (self.core+j*self.panel_size) for j in range(self.repetitions))

    def comparator(self, center, free_mask):
        """The actual signed comparator clauses for an arbitrary translated coordinate cube."""
        self.validate_cube(center,free_mask)
        declared,rows,switch = reference_switch(self.size,self.rows,self.size)
        for i in range(self.size):
            if not (free_mask >> i)&1:
                rows.append((switch,i+1 if (center >> i)&1 else -(i+1)))
        if declared != self.full_size:
            raise AssertionError("the comparator helper budget changed")
        return declared,rows,switch

    def validate_cube(self, center, free_mask):
        if not 0 <= center < 1 << self.size or not 0 <= free_mask < 1 << self.size:
            raise ValueError("cube contains bits outside the encoded source")

    def hard_decisions(self, center, free_mask):
        self.validate_cube(center,free_mask)
        low = (1 << self.q)-1
        inner_distance = self.repetitions*self.q//2
        decisions = []
        for z in range(self.q):
            scores = [0]*self.q
            for rep in range(self.repetitions):
                start = self.core+rep*self.panel_size+z*self.q
                erased = (free_mask >> start)&low
                known = low^erased
                bits = (center >> start)&known
                missing = erased.bit_count()
                for a,encoded in enumerate(self.inner):
                    scores[a] += missing+2*((bits^encoded)&known).bit_count()
            best = min(range(self.q),key=scores.__getitem__)
            decisions.append((z,best,max(0,inner_distance-scores[best])))
        return decisions

    def decode_cube(self, center, free_mask):
        """Return a verified message if its mean distance from this cube is below half the code distance."""
        decisions = self.hard_decisions(center,free_mask)
        mask = (1 << self.size)-1
        tried = set()
        for threshold in sorted({0} | {c for _,_,c in decisions}):
            points = [(z,a) for z,a,c in decisions if c > threshold]
            coefs = rs_candidate(points,self.dimension,self.field)
            if coefs is None or coefs in tried:
                continue
            tried.add(coefs)
            message = sum(c << (self.bits*i) for i,c in enumerate(coefs))
            if self.satisfies(message):
                fixed_errors = ((self.extension(message)^center)&(mask^free_mask)).bit_count()
                if 2*fixed_errors+free_mask.bit_count() < self.distance:
                    return message
        return None

    def witness_from_flag(self, flag):
        """One erasure decoder suffices for every level of this nested flag."""
        if len(flag.order) != self.size:
            raise ValueError("flag has the wrong dimension")
        middle = 9*self.full_size//64
        return self.decode_cube(*flag.cube(middle))

    def unique_reference_witness(self, message, center, free_mask):
        """Uniform logical comparator witness when message is the unique satisfying message."""
        self.validate_cube(center,free_mask)
        if not self.satisfies(message):
            raise ValueError("the supplied message must satisfy the original formula")
        active = self.extension(message)
        free = [v for v in range(self.size) if (free_mask>>v)&1]
        gates = [row for row in self.rows if len(row)==3]
        def draw(rng):
            rank = rng.randrange((1 << len(free))+1)
            arm = int(rank==1 << len(free))
            x = active if arm else (center & ~free_mask) | sum(
                ((rank>>j)&1) << v for j,v in enumerate(free))
            helpers = sum((literal_true(a,x)|literal_true(b,x)) << j
                          for j,(a,b,_) in enumerate(gates))
            return x | (arm << self.size) | (helpers << (self.size+1))
        return draw

    def prepare_unique_cube_refresh(self, message, center, free_mask, radius, retained=1,
                                    *, tolerance=None):
        """Initialize and refresh a full physical state at one specified translated reference."""
        if radius < 0:
            raise ValueError("negative edit radius")
        declared,rows,_ = self.comparator(center,free_mask)
        witness = self.unique_reference_witness(message,center,free_mask)
        draw = balanced_full_sampler(declared,rows,retained,witness,tolerance=tolerance)
        layout,_ = balanced_physical_layout(declared,rows,retained,tolerance=tolerance)
        addresses = report_addresses(layout,self.size)
        def step(state,rng):
            candidate = draw(rng)
            if legal_crossing(named_report(addresses,state),named_report(addresses,candidate),radius):
                return candidate
            return state
        return draw,step
