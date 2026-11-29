"""Extract exact affine output charts from named Clifford preparations and recorded controls."""

from fractions import Fraction
from itertools import product

from dense_affine_conditioning import Chart, full
from pairing_guards_by_private_right_flips import linear_basis
from recovering_repairable_sat_words_from_affine_outputs import bit_sites


def transform(row,gate):
    """Conjugate i^r X^x Z^z. The X and Z masks use the same physical ordering."""
    x,z,r = row
    name,site,*rest = gate
    bit = 1<<site
    a,b = int(bool(x&bit)),int(bool(z&bit))
    if name == "H":
        r += 2*a*b
        if a != b:
            x ^= bit
            z ^= bit
    elif name == "S":
        r += a
        z ^= a*bit
    elif name == "X":
        r += 2*b
    elif name == "Z":
        r += 2*a
    elif name == "CX":
        target = 1<<rest[0]
        x ^= a*target
        z ^= bool(z&target)*bit
    else:
        raise ValueError("unknown Clifford gate")
    return x,z,r%4


def support(n,gates):
    rows = [(0,1<<i,0) for i in range(n)]
    for gate in gates:
        rows = [transform(row,gate) for row in rows]
    chart = full(n)
    pivot = {}
    for x,z,r in rows:
        while x and x.bit_length() in pivot:
            u,v,s = pivot[x.bit_length()]
            r = (r+s+2*(z&u).bit_count())%4
            x,z = x^u,z^v
        if x:
            pivot[x.bit_length()] = x,z,r
        else:
            assert r in (0,2)
            chart = chart.pin(z,r//2)
            assert chart is not None
    assert len(chart.directions)==len(pivot)
    return chart


def project(chart,observed):
    def pack(word):
        return sum(((word>>site)&1)<<i for i,site in enumerate(observed))
    return Chart(pack(chart.offset),tuple(linear_basis(pack(v) for v in chart.directions).values()))


def measured_charts(n,program,observed):
    """A 'read' copies Z into a fresh frozen qubit; 'PX' and 'PZ' have affine parity guards.

    An 'if' applies a named Clifford gate sequence conditional on the parity of old records.
    Its record mask is charged one binary branch. Each returned weight includes that outcome.
    """
    if n < 0 or len(set(observed)) != len(observed) or any(i not in range(n) for i in observed):
        raise ValueError("invalid observed qubit list")
    used = set()
    sealed = 0
    prepared = []
    controls = 0

    def check(gate):
        if gate[0] not in ("H","S","X","Z","CX") or len(gate) != (3 if gate[0]=="CX" else 2):
            raise ValueError("invalid Clifford instruction")
        if any(i not in range(n) for i in gate[1:]) or len(set(gate[1:])) != len(gate)-1:
            raise ValueError("invalid Clifford gate sites")
        if sealed >> gate[-1] & 1:
            raise ValueError("a measurement record must be preserved")
        used.update(gate[1:])

    for op in program:
        name = op[0]
        if name == "read":
            _,data,dest = op
            if dest in used:
                raise ValueError("a fresh zero record qubit is required")
            gate = ("CX",data,dest)
            check(gate)
            sealed |= 1<<dest
            prepared.append((None,(gate,)))
        elif name in ("PX","PZ","if"):
            _,mask,expected,action = op
            if mask < 0 or mask & ~sealed or expected not in (0,1):
                raise ValueError("control needs an affine bit of earlier frozen records")
            if name == "if":
                for gate in action:
                    check(gate)
                prepared.append(((controls,mask,expected),tuple(action)))
                controls += 1
            else:
                if action not in range(n) or (sealed>>action)&1:
                    raise ValueError("the Pauli target must be a live qubit")
                used.add(action)
                basis = (("H",action),) if name == "PZ" else ()
                flip = (("X",action),) if expected==0 else ()
                coupling = tuple(("CX",b.bit_length()-1,action) for b in bit_sites(mask))
                prepared.append((None,basis+flip+coupling+basis))
        else:
            check(op)
            prepared.append((None,(op,)))

    components = []
    for claims in product(range(2),repeat=controls):
        gates = []
        conditions = []
        for guard,action in prepared:
            if guard is None:
                gates.extend(action)
            else:
                i,mask,expected = guard
                conditions.append((mask,claims[i]))
                if claims[i] == expected:
                    gates.extend(action)
        chart = support(n,gates)
        total_rank = len(chart.directions)
        for mask,bit in conditions:
            chart = chart.pin(mask,bit)
            if chart is None:
                break
        if chart is not None:
            probability = Fraction(1,1<<(total_rank-len(chart.directions)))
            components.append((probability,project(chart,observed)))
    assert sum(p for p,_ in components) == 1
    return components
