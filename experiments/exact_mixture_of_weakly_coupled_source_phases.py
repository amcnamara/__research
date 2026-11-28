"""Connected-support log coefficients and exact forward/reverse sector probabilities."""
from fractions import Fraction as F
from itertools import product


def connected_parts(mask, adj):
    while mask:
        comp = 0
        frontier = mask & -mask
        while frontier:
            bit = frontier & -frontier
            frontier -= bit
            if comp & bit:
                continue
            comp |= bit
            frontier |= mask & adj[bit.bit_length()-1] & ~comp
        mask ^= comp
        yield comp


def polynomial(mask, weights, order):
    out = [F(0)]*(order+1)
    sub = mask
    while True:
        if sub.bit_count() <= order:
            out[sub.bit_count()] += weights[sub]
        if not sub:
            return out
        sub = (sub-1) & mask


def log_series(a):
    # [u^j] log(a) from a'=a(log a)' with a(0)=1.
    n = len(a)
    log = [F(0)]*n
    for j in range(1,n):
        log[j] = a[j]-sum((k*log[k]*a[j-k] for k in range(1,j)), F(0))/j
    return log


def check_cluster():
    edges = [(0,1), (1,2), (3,4), (4,5), (0,3), (2,5)]
    adj = [0]*6
    for a,b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    fibers = (7,56)
    order = 6
    tested = 0
    for signs in product((0,1),repeat=2):
        weights = {}
        for mask in range(64):
            if any((part & fiber).bit_count()>1 for part in connected_parts(mask,adj)
                   for fiber in fibers):
                weights[mask] = 0
                continue
            w = F(1)
            for a,b in edges:
                if ((mask>>a)^(mask>>b))&1:
                    if a//3 == b//3:
                        w *= F(1,17)
                    else:
                        w *= F(8,7) if signs[0]==signs[1] else F(7,8)
            weights[mask] = w
        logs = {mask:log_series(polynomial(mask,weights,order)) for mask in range(64)}
        joined = [F(0)]*(order+1)
        for mask in range(1,64):
            coeff = [F(0)]*(order+1)
            sub = mask
            while True:
                sign = (-1)**((mask^sub).bit_count())
                for j in range(1,order+1):
                    coeff[j] += sign*logs[sub][j]
                if sub == 0:
                    break
                sub = (sub-1)&mask
            assert all(v==0 for v in coeff[:mask.bit_count()])
            if len(list(connected_parts(mask,adj))) > 1:
                assert not any(coeff)
            for j in range(1,order+1):
                joined[j] += coeff[j]
            tested += order
        assert joined == logs[63]
        gas = sum(weights.values())
        capped = sum(w for m,w in weights.items() if all((m&f).bit_count()<=1 for f in fibers))
        assert F(3,4) < capped/gas < 1
    return tested


def check_mixture():
    # Distinct gas factors and distinct cap probabilities on different tied optima.
    words = list(product((0,1),repeat=3))
    loss = {s:int(s[0]==s[1]==s[2]) for s in words}
    winners = [s for s in words if loss[s]==0]
    ell = len(winners)
    H = {s:F(40+i,41*2**(8*loss[s])) for i,s in enumerate(words)}
    a = {s:F(90+i,100) for i,s in enumerate(words)}
    Z = {s:H[s]*a[s] for s in words}
    checks = 0
    for ref in winners:
        forward = {}
        reverse = {}
        for s in words:
            if s in winners:
                coin = H[s]/(8*H[ref])
                branch = F(1,2*ell)
            else:
                coin = 8*H[s]/(8*H[ref])
                branch = F(1,2*8*ell)
            assert 0 < coin <= 1
            forward[s] = branch*coin*a[s]
            if s in winners:
                # Sum the actual geometric experiment algebraically and via
                # 10 terms plus its exact continuation.
                fail = 1-a[s]
                double = 2*fail
                partial = sum(F(1,2**(j+1))*double**j for j in range(10))
                reverse_cap = partial + fail**10/(2*a[s])
                assert reverse_cap == 1/(2*a[s])
                reverse[s] = Z[s]/sum(Z.values()) * H[ref]/(8*H[s])*reverse_cap
            checks += 1
        for s in words:
            assert forward[s]/sum(forward.values()) == Z[s]/sum(Z.values())
        assert len(set(reverse.values())) == 1
        assert sum(forward.values()) >= F(1,64) and sum(reverse.values()) >= F(1,128)
    return checks


if __name__ == '__main__':
    print('Connected-support log identities and two-way thinning cases:', check_cluster(),check_mixture())
