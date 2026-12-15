"""Coherent erasure against a reference that carries its own off-diagonal."""
from mpmath import mp


def entropy(p):
    if not 0 <= p <= 1:
        raise ValueError(p)
    return -(mp.fmul(p, mp.log(p, 2)) if p else 0)-(
        mp.fmul(1-p, mp.log(1-p, 2)) if p < 1 else 0)


def price(k, p):
    s = 1 << k
    beta = mp.sqrt(p*(1-p))+p/2
    q = beta+(1-beta)/s
    free = k-entropy(q)-(1-q)*mp.log(s-1, 2)
    w = p*(1-1/mp.mpf(s))
    rare = entropy(w)+w*mp.log(s-1, 2)
    return beta, free, rare


def slope(q):
    if q == mp.mpf(".5"):
        return 2/mp.log(2)
    return mp.log((1-q)/q, 2)/(1-2*q)


def qubit(q, c, d):
    """D in bits for equal diagonals and real off-diagonals c and d."""
    def radial(z):
        u = q*(1-q)-z*z
        if u < -mp.eps*16:
            raise ValueError("not positive")
        # Smaller eigenvalue in a form that remains accurate at tiny q.
        return 2*max(0, u)/(1+mp.sqrt(max(0, 1-4*u)))
    if c == d:
        return mp.mpf(0)
    ell = radial(d)
    if ell == 0:
        return mp.inf
    return entropy(ell)-entropy(radial(c))-slope(ell)*2*d*(c-d)


def costs(k, exponent):
    p = mp.power(2, -exponent)
    gap, free, paid = price(k, p)
    # For each active question the comparison uses an independent
    # positive file. Its word matches the actual one with probability
    # 2^(1-k) even if the two files have different private payloads.
    c = mp.sqrt(p*(1-p))
    d = c/mp.power(2, k-1)
    compressed = qubit(p, c, d)
    assert slope(p)*(c-d)**2 <= compressed+mp.eps*100
    assert compressed <= 2*paid+mp.eps*100
    assert compressed < entropy(p)
    return gap, free, paid, compressed


def compare():
    with mp.workdps(100):
        for k in (1, 2, 5, 16):
            for e in (8, 15, 16, 24, 32, 64):
                beta, free, paid, d = costs(k, e)
                assert (k == 1) == (d == 0)
                if k == 5:
                    print("costs", e, *[mp.nstr(a, 12) for a in (beta, free, paid, d)])
                    assert (paid < free) == (e <= 15)
        # Compare the two explicit strategies in one very narrow window.
        x = mp.findroot(lambda e: costs(5, e)[1]-costs(5, e)[2], (15, 16))
        print("crossing in (15,16)", mp.nstr(x, 18), mp.nstr(costs(5, x)[0], 18))
        assert 15 < x < 16
