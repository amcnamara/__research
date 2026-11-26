"""Check the quadratic syndrome compiler, dot substitution, and dense coupled witnesses."""

from itertools import product
from random import Random

from singer_sat_interfaces import kernel


def parity(word):
    return word.bit_count()%2


class Circuit:
    # A signal index addresses visible x, then y, then earlier proposed gates.
    # Each gate is (affine input mask, constant, AND-input pair or None).
    def __init__(self, nx, ny, gates):
        self.nx, self.ny, self.gates = nx, ny, gates
        self.g = len(gates)
        self.mult = [i for i,gate in enumerate(gates) if gate[2] is not None]
        self.out = ny+self.g+len(self.mult)+1
        self.private = ny+2*self.g+len(self.mult)+1

    def signal_values(self, x, y, z):
        signals = x | (y<<self.nx) | (z<<(self.nx+self.ny))
        values = []
        for mask,const,ab in self.gates:
            lo = parity(mask&signals)^const
            a,b = (0,0) if ab is None else tuple((signals>>i)&1 for i in ab)
            values.append((lo,a,b))
        return values

    def forward_gates(self, x, y, r):
        z = 0
        for j in range(self.g):
            lo,a,b = self.signal_values(x,y,z)[j]
            z |= (lo^(a*b)^((r>>j)&1))<<j
        return z

    def red(self, x, y):
        return self.forward_gates(x,y,0)>>(self.g-1)

    def pack_out(self,y,r,d,s):
        return y | (r<<self.ny) | (d<<(self.ny+self.g)) | (s<<(self.out-1))

    def unpack_out(self,value):
        y = value% (1<<self.ny)
        r = (value>>self.ny) % (1<<self.g)
        d = (value>>(self.ny+self.g)) % (1<<len(self.mult))
        return y,r,d,value>>(self.out-1)

    def calculate(self,x,tape):
        y = tape % (1<<self.ny)
        z = (tape>>self.ny) % (1<<self.g)
        k = (tape>>(self.ny+self.g)) % (1<<self.g)
        w = (tape>>(self.ny+2*self.g)) % (1<<len(self.mult))
        c = tape>>(self.private-1)
        last = z>>(self.g-1)
        r = d = 0
        s = 1^last^(last*c)
        vals = self.signal_values(x,y,z)
        for j,(lo,a,b) in enumerate(vals):
            lhs = ((z>>j)&1)^lo
            r |= (lhs^(a*b))<<j
            s ^= ((k>>j)&1)*lhs
        for j,i in enumerate(self.mult):
            _,a,b = vals[i]
            wi = (w>>j)&1
            d |= (wi^(((k>>i)&1)*a))<<j
            s ^= wi*b
        return self.pack_out(y,r,d,s)

    def lift_syndrome(self,x,value):
        y,r,d,s = self.unpack_out(value)
        z = self.forward_gates(x,y,r)
        vals = self.signal_values(x,y,z)
        last = z>>(self.g-1)
        extra = sum(((d>>j)&1)*vals[i][2] for j,i in enumerate(self.mult))%2
        residual = s^1^last^extra
        c = k = 0
        if r:
            k = (r&-r)*residual
        elif last:
            c = residual
        elif residual:
            return None
        w = sum((((d>>j)&1)^(((k>>i)&1)*vals[i][1]))<<j
                for j,i in enumerate(self.mult))
        tape = y | (z<<self.ny) | (k<<(self.ny+self.g)) | (w<<(self.ny+2*self.g)) \
               | (c<<(self.private-1))
        assert self.calculate(x,tape)==value
        return tape


def dot(word,D):
    return parity((word>>D)&word&((1<<D)-1))


def dot_lift(value, constraints, D):
    if not value:
        return 0
    basis = kernel(constraints,2*D)
    for i,a in enumerate(basis):
        if dot(a,D):
            return a
        for b in basis[:i]:
            if dot(a^b,D):
                return a^b
    raise AssertionError("large kernel was totally singular")


def exhaustive(circuit):
    comparisons = 0
    for x in range(1<<circuit.nx):
        outputs = {circuit.calculate(x,tape) for tape in range(1<<circuit.private)}
        for out in range(1<<circuit.out):
            y,r,d,s = circuit.unpack_out(out)
            assert (circuit.lift_syndrome(x,out) is not None) == (out in outputs)
            assert not circuit.red(x,y) or out in outputs
            if r==d==s==0:
                assert bool(circuit.red(x,y))==(out in outputs)
            comparisons += 1
    return comparisons


def coupled_checks(rng):
    # R(x,y) is false only at all-zero visible x and y. Here m=2 and any
    # affine graph loses at most 1/4 of its points at a given site.
    R = Circuit(2,1,[(3,0,(0,1)),(12,0,(2,3))])
    assert all(bool(R.red(x,y))==bool(x or y) for x,y in product(range(4),range(2)))
    count = nonzero = 0
    for m in (1,2):
        rank_budget = m*R.out
        D = rank_budget+1
        private_dim = 2*D*R.private
        for _ in range(16):
            norms = [rng.getrandbits(m*(R.nx+private_dim)) for _ in range(rank_budget)]
            const = rng.getrandbits(rank_budget)
            for x in range(4):
                visible = sum(x<<(i*(R.nx+private_dim)) for i in range(m))
                expected = const ^ sum(parity(visible&row)<<j for j,row in enumerate(norms))
                targets = [(expected>>(i*R.out))% (1<<R.out) for i in range(m)]
                if all(R.red(x,R.unpack_out(out)[0]) for out in targets):
                    break
            else:
                raise AssertionError("no all-red diagonal")
            full = visible
            for i,out in enumerate(targets):
                tape = R.lift_syndrome(x,out)
                assert tape is not None
                recovered = 0
                for j in range(R.private):
                    off = i*(R.nx+private_dim)+R.nx+2*D*j
                    constraints = [(r>>off)% (1<<(2*D)) for r in norms]
                    val = (tape>>j)&1
                    selection = dot_lift(val,constraints,D)
                    assert all(not parity(r&selection) for r in constraints)
                    full |= selection<<off
                    recovered |= dot(selection,D)<<j
                    nonzero += val
                assert tape==recovered and R.calculate(x,recovered)==out
            calculated = const ^ sum(parity(full&row)<<j for j,row in enumerate(norms))
            assert calculated==sum(out<<(i*R.out) for i,out in enumerate(targets))
            count += 1
    return count,nonzero


def obstruction_check():
    # A canonical inconsistent two-cycle, verifying the exact zero slice.
    R = Circuit(1,1,[(3,1,None)])  # accepts x == y
    rows = [{R.calculate(x,tape) for tape in range(1<<R.private)} for x in (0,1)]
    return all(not (R.pack_out(x2,0,0,0) in rows[x1] and
                    R.pack_out(x1^1,0,0,0) in rows[x2]) for x1,x2 in product((0,1),repeat=2))


def quartic_limit(rng):
    checks = 0
    for k in (1,2):
        D = k+1
        width = 4*D
        probes = ([(u,) for u in range(1<<width)] if k==1 else
                  [[rng.getrandbits(width) for _ in range(k)] for _ in range(60)])
        outputs = []
        mask = (1<<(2*D))-1
        for word in range(1<<width):
            a = dot(word&mask,D)
            b = dot(word>>(2*D),D)
            outputs.append(a | ((1^(a*b))<<1))
        for probe in probes:
            allowed = {outputs[x] for x in range(1<<width)
                       if not any(parity(x&u) for u in probe)}
            assert allowed == {1,2,3}
            checks += 1
        coords = [0,D,2*D,3*D]
        assert sum(outputs[sum(((w>>j)&1)<<idx for j,idx in enumerate(coords))]>>1
                   for w in range(16))%2 == 1
    return checks


def main():
    rng = Random(77441)
    total = 0
    for case in range(26):
        nx,ny,g = 1+case%2,1,1+case%3
        gates = []
        for j in range(g):
            n = nx+ny+j
            ab = tuple(rng.sample(range(n),2)) if rng.getrandbits(1) else None
            gates.append((rng.getrandbits(n),rng.getrandbits(1),ab))
        total += exhaustive(Circuit(nx,ny,gates))
    joint,bits = coupled_checks(rng)
    assert obstruction_check()
    limits = quartic_limit(rng)
    print(f"{total} full visible/output cases on 26 circuits against all private tapes, "
          f"{joint} full dense affine couplings, {bits} constrained nonzero dot witnesses, "
          f"one contradictory two-cycle, {limits} quartic dense-row restrictions")


if __name__ == '__main__':
    main()
