"""Reversible dyadic rejection on the two buffered hot fibers of numbered SAT.

The circuit generator uses a supplied preparation and inverse. The exact replay
backend supports unitaries proportional to Gaussian-integer matrices; it groups
tag strings only after identifying their two invariant comparison classes.
"""

from dataclasses import dataclass, field
from fractions import Fraction
from math import isqrt

import numpy as np

from cold_parity_prefixes_on_hidden_signed_ladders import weighted_choice
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from two_fixed_quantum_programs_on_named_sat_site_neighborhoods import BufferedSitePrograms, binomial_imbalance_cap


@dataclass(frozen=True)
class DyadicFilter:
    tag_bits: int
    threshold: int
    favored: int

    def __post_init__(self):
        if (type(self.tag_bits) is not int or self.tag_bits<0 or type(self.threshold) is not int
                or not 1<=self.threshold<=1<<self.tag_bits or self.favored not in (0,1)):
            raise ValueError("invalid dyadic tag comparator")

    @classmethod
    def for_frame(cls, weight, imbalance):
        w = Fraction(weight)
        if not 0 < w <= 1 or w.denominator & (w.denominator-1):
            raise ValueError("the exact tag circuit requires a positive dyadic weight at most one")
        n = abs(imbalance)
        return cls((w.denominator.bit_length()-1)*n, w.numerator**n, int(imbalance>0))

    @property
    def counts(self):
        return self.threshold, (1<<self.tag_bits)-self.threshold

    @property
    def window(self):
        # ceil(2 sqrt(2^b/A)), by integer arithmetic including the square endpoint
        return 1+isqrt(((4<<self.tag_bits)-1)//self.threshold)

    def accepts(self, label, tag):
        return label == self.favored or tag < self.threshold


def marker_gates(test, program_bits, label_bit):
    """Self-inverse flag XOR with clean comparison scratch. Controls are (wire, bit)."""
    b = test.tag_bits
    flag = program_bits+b
    workspace = flag+1
    if test.threshold == 1<<b:
        return [('X',flag,())]
    moves = []
    for i in range(b):
        tag = program_bits+i
        previous = workspace+i
        current = previous+1
        if (test.threshold>>i)&1:
            # z_i = 0 OR the lower-order comparison already succeeded.
            moves.append(('X',current,()))
            moves.append(('X',current,((tag,1),(previous,0))))
        else:
            moves.append(('X',current,((tag,0),(previous,1))))
    paint = [('X',flag,((label_bit,test.favored),)),
             ('X',flag,((label_bit,1-test.favored),(workspace+b,1)))]
    return moves+paint+list(reversed(moves))


def zero_phase(wires):
    """Negate the all-zero basis state with two-input Toffolis and clean scratch."""
    if wires < 2:
        raise ValueError("the data include the program and an output flag")
    moves = [('X',wires,((0,0),(1,0)))]
    for i in range(2,wires):
        moves.append(('X',wires+i-1,((wires+i-2,1),(i,0))))
    return moves+[('Z',2*wires-2,())]+list(reversed(moves))


def trial_gates(test, program_bits, label_bit, k):
    """Stream all gates. Negative controls expand as conjugation by X.

    The supplied U acts on the whole program register, including its garbage.
    At the end measure the flag and the designated label in the Z basis.
    """
    if program_bits<1 or not 0<=label_bit<program_bits or k<0:
        raise ValueError("invalid program layout or negative iteration count")
    flag = program_bits+test.tag_bits
    tag = [('H',i,()) for i in range(program_bits,flag)]
    mark = marker_gates(test,program_bits,label_bit)
    start = [('U',None,())]+tag+mark
    yield from start
    for _ in range(k):
        yield ('Z',flag,())
        yield from mark
        yield from reversed(tag)
        yield ('Udag',None,())
        yield from zero_phase(flag+1)
        yield from start


class CircuitDevice:
    """Adapter for a backend that resets, executes the gates, and measures two wires.

    submit(wire_count, gates, flag_wire, label_wire, rng) returns (flag, label).
    U and Udag are ordinary opaque supplied operations on the low program bits.
    """
    def __init__(self, program_bits, label_bit, submit):
        if program_bits<1 or not 0<=label_bit<program_bits:
            raise ValueError("invalid reversible program layout")
        self.program_bits = program_bits
        self.label_bit = label_bit
        self.submit = submit

    def measure_trial(self,test,k,rng):
        flag = self.program_bits+test.tag_bits
        gates = trial_gates(test,self.program_bits,self.label_bit,k)
        outcome = self.submit(2*flag+1,gates,flag,self.label_bit,rng)
        if len(outcome)!=2 or any(bit not in (0,1) for bit in outcome):
            raise ValueError("the circuit must measure a flag and a label bit")
        return tuple(outcome)


class GaussianPreparation:
    """Exact replay of an opaque U,U† pair given a proportional integer matrix."""
    def __init__(self, real, imag, label_bit):
        self._real = np.asarray(real,dtype=object)
        self._imag = np.asarray(imag,dtype=object)
        if self._real.ndim!=2 or self._real.shape!=self._imag.shape:
            raise ValueError("expected two square integer matrices")
        n,m = self._real.shape
        if n<2 or n!=m or n&(n-1) or not 0<=label_bit<n.bit_length()-1:
            raise ValueError("invalid power-of-two preparation or label")
        if not all(isinstance(v,(int,np.integer)) for v in (*self._real.flat,*self._imag.flat)):
            raise ValueError("the exact replay backend requires Gaussian integers")
        as_int = np.frompyfunc(int,1,1)
        self._real,self._imag = as_int(self._real),as_int(self._imag)
        a,b = self._real,self._imag
        gram = a.T@a+b.T@b
        if (not gram[0,0]>0 or np.any(gram != gram[0,0]*np.eye(n,dtype=int))
                or np.any(a.T@b != b.T@a)):
            raise ValueError("the supplied matrix is not proportional to a unitary")
        self.dimension = n
        self.label_bit = label_bit

    def measure_trial(self,test,k,rng):
        return choose_outcome(outcome_weights(self,test,k),rng)

    def apply(self, real, imag, inverse):
        a,b = (self._real.T,-self._imag.T) if inverse else (self._real,self._imag)
        shape = real.shape
        u,v = real.reshape(self.dimension,-1),imag.reshape(self.dimension,-1)
        return (a@u-b@v).reshape(shape), (b@u+a@v).reshape(shape)


def outcome_weights(oracle, test, k, *, forget_garbage=False):
    """Execute every oracle call and Grover iterate in the invariant tag basis.

    The entries are amplitudes per tag relative to a common nonzero scale.
    For fixed program/flag there are exactly two possible entries. An all-zero
    reflection in the input tag basis conjugates to reflection at their known
    uniform superposition. The optional faulty reflection is a checker control.
    """
    if type(k) is not int or k<0:
        raise ValueError("expected a nonnegative number of Grover iterations")
    n = oracle.dimension
    counts = test.counts
    denom = sum(counts)
    real = np.zeros((n,2,2),dtype=object)
    imag = real.copy()
    real[0,:,0] = 1
    real,imag = oracle.apply(real,imag,False)
    labels = [(i>>oracle.label_bit)&1 for i in range(n)]

    def mark(a):
        for i,label in enumerate(labels):
            for tag_class in range(2 if label==test.favored else 1):
                a[i,tag_class,:] = a[i,tag_class,::-1].copy()

    mark(real)
    mark(imag)
    for _ in range(k):
        real[:,:,1] *= -1
        imag[:,:,1] *= -1
        mark(real)
        mark(imag)
        real,imag = oracle.apply(real,imag,True)
        for a in (real,imag):
            # I-2|0,uniform,0><0,uniform,0|, up to a common integer scale.
            projection = a[:,0,0]*counts[0]+a[:,1,0]*counts[1]
            a *= denom
            rows = [i for i,label in enumerate(labels) if label==0] if forget_garbage else [0]
            for i in rows:
                a[i,:,0] -= 2*projection[i]
        real,imag = oracle.apply(real,imag,False)
        mark(real)
        mark(imag)
    weights = [[0,0],[0,0]]
    for i,label in enumerate(labels):
        for tag_class,count in enumerate(counts):
            for flag in (0,1):
                weights[flag][label] += count*(real[i,tag_class,flag]**2+imag[i,tag_class,flag]**2)
    return tuple(tuple(map(int,row)) for row in weights)


@dataclass
class CallReceipt:
    forward: int = 0
    inverse: int = 0
    iterations: list = field(default_factory=list)
    tail: bool = False


def choose_outcome(weights,rng):
    ticket = rng.randrange(sum(map(sum,weights)))
    for flag,row in enumerate(weights):
        for label,mass in enumerate(row):
            if ticket < mass:
                return flag,label
            ticket -= mass
    raise ArithmeticError("incomplete Born outcome partition")


def heralded_label(oracle, test, rng, receipt):
    """Start with short windows and retry only after a failed flag measurement."""
    if test.counts[1]==0:
        receipt.forward += 1
        receipt.iterations.append(0)
        return oracle.measure_trial(test,0,rng)[1]
    bound = test.window
    size = 1
    while True:
        for _ in range(8):
            k = rng.randrange(size) if rng.randrange(2) else 0
            measured = oracle.measure_trial(test,k,rng)
            receipt.forward += 1+k
            receipt.inverse += k
            receipt.iterations.append(k)
            if measured[0]:
                return measured[1]
        size = min(2*size,bound)


def draw_at_frame(fibers, frame, weight, oracle, reference, rng, *, cap=None):
    """Return a canonical exterior and a diagnostic receipt for a specified frame.

    reference(fibers, frame, weight, rng) supplies the ordinary first-fiber law.
    The hidden hot preparation is fixed across all frames and has no frame input.
    """
    if cap is not None and (type(cap) is not int or cap<0):
        raise ValueError("expected a nonnegative integer imbalance cutoff")
    s = fibers.imbalance(frame)
    receipt = CallReceipt()
    if cap is not None and abs(s)>cap:
        receipt.tail = True
        if rng.randrange(2):
            label = heralded_label(oracle,DyadicFilter.for_frame(weight,0),rng,receipt)
        else:
            label = int(s>0)
    else:
        label = heralded_label(oracle,DyadicFilter.for_frame(weight,s),rng,receipt)
    word = reference(fibers,frame,weight,rng)
    if word<0 or word.bit_length()>fibers.sites or (word^frame)&fibers.pinned:
        raise ValueError("reference sampler left the required buffered fiber")
    return word^(fibers.centers if label else 0),receipt


def ordinary_reference(fibers,frame,weight,rng):
    """Exact ordinary conditional by enumeration of all unbuffered sites."""
    free = [i for i in range(fibers.sites) if not (fibers.pinned>>i)&1]
    words = [frame&fibers.pinned]
    for site in free:
        words += [y|(1<<site) for y in words]
    errors = [sum(((row&y).bit_count()%2)^h for row,h in fibers.records) for y in words]
    low,high = min(errors),max(errors)
    w = Fraction(weight)
    if not 0<w<=1:
        raise ValueError("expected a positive thermal weight at most one")
    tickets = [w.numerator**(e-low)*w.denominator**(high-e) for e in errors]
    return words[weighted_choice(tickets,rng)]


def native_sample(native, retained, flipped, center_count, oracle, rng, *, reference=ordinary_reference, epsilon=0):
    """Return (literal loss, full named word), erasing all frame and trial data.

    retained and flipped specify the received signed row restriction. A nonzero
    TV budget using a binomial cutoff requires independent changed rows.
    """
    records = native.restriction(retained,flipped)
    fibers = BufferedSitePrograms(records,len(native.sites),center_count)
    epsilon = Fraction(epsilon)
    if not 0<=epsilon<=1:
        raise ValueError("expected a total-variation error in [0,1]")
    cap = None
    if epsilon:
        from canceling_unobserved_star_components_in_activity_polynomials import fundamental
        _,dependencies = fundamental([records[i][0] for i in fibers.changed])
        if dependencies:
            raise ValueError("the binomial cutoff needs independent changed rows")
        cap = binomial_imbalance_cap(len(fibers.changed),epsilon)
    frame = rng.getrandbits(fibers.sites)
    word,_ = draw_at_frame(fibers,frame,grid_weight(COLD_CELL),oracle,reference,rng,cap=cap)
    return native.complete(word)
