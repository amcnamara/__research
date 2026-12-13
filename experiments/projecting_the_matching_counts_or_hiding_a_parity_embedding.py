"""Two interfaces from ordinary labelled examples of noisy parity.

The universal reader takes examples of the ambient secret. The other reader
hides a random image of a smaller LPN instance from one algorithm. In the
second interface 'bad' is an analysis flag, never exposed to that algorithm.
"""
from noisy_parity_file_for_exact_affine_matching_counts import parity, reduce_pins
from translated_quadratic_counts_on_hidden_prism_incidence_bits import combine, coords


def project(x, directions):
    return sum(parity(x,r)<<i for i,r in enumerate(directions))


def fits(secret, file):
    return 12*sum(parity(secret,x)==label for x,label in file) > 7*len(file)


def projected_cell(m, pins, v, batch, solver):
    """A supplied LPN solver, validated independently, gets only the projection."""
    rows = reduce_pins(m,pins)
    if rows is None:
        return 0
    H = tuple(r for r,_ in rows)
    rhs = sum(y<<j for j,(_,y) in enumerate(rows))
    K = 1<<(m-len(H))
    base = K-int(rhs==0)
    if not H:
        # The ambient secret is nonzero.
        return base+K//2
    def restricted(file):
        return [(project(x,H),b) for x,b in file]
    for train, holdout in batch:
        secret = solver(len(H),restricted(train))
        if 0<=secret<1<<len(H) and fits(secret,restricted(holdout)):
            # The projected secret is the coefficient vector of a in H.
            return base + K*int(parity(secret,rhs^project(v,H))==0)
    return base + K//2


def independent(R,H):
    return all(coords(r,R[:i]+H) is None for i,r in enumerate(R))


def simulated_cell(m, pins, R, z, wanted, test_file):
    rows = reduce_pins(m,pins)
    if rows is None:
        return 0,False
    H = tuple(r for r,_ in rows)
    K = 1<<(m-len(H))
    rhs = sum(y<<j for j,(_,y) in enumerate(rows))
    base = K-int(rhs==0)
    if not independent(R,H):
        return base+K//2,True
    candidate = coords(z,R+H)
    if candidate is not None:
        s = candidate & ((1<<len(R))-1)
        if fits(s,test_file):
            d = (s>>wanted)&1
            bit = parity(rhs,candidate>>len(R))
            return base+K*int(bit==d),False
    return base+K//2,False


def lift(m, basis, free):
    """A free integer word specifies one solution, without enumeration."""
    by_pivot = {r.bit_length()-1:(r,y) for r,y in basis}
    if not 0<=free<1<<(m-len(basis)):
        raise ValueError("bad free integer")
    x=0
    for j in range(m):
        if j in by_pivot:
            r,y=by_pivot[j]
            b=y^parity(x,r)
        else:
            b=free&1
            free>>=1
        x |= b<<j
    return x


def lifted_example(m, rows, R, z, wanted, sample, free):
    """Rows have independent left sides, also independent of R."""
    u,label=sample
    target=u^(1<<wanted)
    both=rows+tuple((r,(target>>i)&1) for i,r in enumerate(R))
    basis = reduce_pins(m,both)
    if basis is None or len(basis)!=len(both):
        raise ValueError("nontransverse rows")
    x=lift(m,basis,free)
    return x,label^parity(z,x)
