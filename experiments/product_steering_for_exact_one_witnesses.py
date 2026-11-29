"""Certified entropy bounds for exact product-marginal steering of sparse pure states."""

from fractions import Fraction
from math import log

import numpy as np


def entropy(vec):
    weights = np.asarray(vec,dtype=float)
    nonzero = weights[weights > 0]
    return -float(nonzero@np.log(nonzero))


def diagonal_fit(words,probabilities,tolerance=1e-10):
    """Return bit activities and a checked lower/upper interval for the logarithmic inverse mass."""
    support = np.asarray(words,dtype=int)
    p = np.asarray(probabilities,dtype=float)
    if (support.ndim != 2 or not len(support) or len(p) != len(support) or np.any(p <= 0)
            or not np.all((support == 0) | (support == 1)) or not np.isclose(p.sum(),1)):
        raise ValueError("expected a finite positive normalized law on distinct Boolean words")
    if len({tuple(w) for w in support}) != len(support):
        raise ValueError("word list contains a duplicate")
    active = np.any(support != support[0],axis=0)
    result = support[0].astype(float)
    if not active.any():
        return result,0.,0.
    bits = support[:,active]
    logp = np.log(p)
    def evaluate(logits):
        return float(np.logaddexp(0,logits).sum()+np.logaddexp.reduce(logp-bits@logits))
    limit = 1-logp.min()+bits.shape[1]*log(2)
    logits = np.zeros(bits.shape[1])
    for _ in range(1000):
        q = np.exp(-np.logaddexp(0,-logits))
        terms = logp-bits@logits
        nu = np.exp(terms-np.logaddexp.reduce(terms))
        marg = nu@bits
        lo = sum(entropy((a,1-a)) for a in marg)+entropy(nu)+float(nu@logp)
        hi = evaluate(logits)
        if hi-lo <= tolerance:
            result[active] = q
            return result,lo,hi
        centered = bits-marg
        hessian = np.diag(q*(1-q))+(centered.T*nu)@centered
        grad = q-marg
        step = np.linalg.solve(hessian,grad)
        factor = 1.
        while factor > 1e-10:
            candidate = np.clip(logits-factor*step,-limit,limit)
            if evaluate(candidate) <= hi+.25*grad@(candidate-logits):
                logits = candidate
                break
            factor *= .5
        else:
            # The square-root best response has a positive entry on each supported symbol.
            for i in range(len(logits)):
                terms = logp-bits@logits+bits[:,i]*logits[i]
                logits[i] = .5*(np.logaddexp.reduce(terms[bits[:,i]==1])-
                                 np.logaddexp.reduce(terms[bits[:,i]==0]))
    raise ArithmeticError("requested primal-dual gap was not reached")


def tensor(matrices):
    out = np.array([[1.0]])
    for matrix in matrices:
        out = np.kron(out,matrix)
    return out


def steering_probability(psi, factors):
    """Dense full-rank check for a pure target and explicitly supplied local densities."""
    inverses = [np.linalg.inv(factor) for factor in factors]
    cost = np.vdot(psi,tensor(inverses)@psi)
    if abs(cost.imag)>1e-7*abs(cost.real):
        raise ArithmeticError("inverse quadratic form is not real")
    return 1/float(cost.real)


def one_site_density(psi,shape,site):
    matrix = np.moveaxis(psi.reshape(shape),site,0).reshape(shape[site],-1)
    return matrix@matrix.conj().T


def joined_critical_interval(cells,copies,steps):
    """Exact dyadic root enclosure by its signed integer stationarity equation."""
    if min(cells,copies) < 1 or steps < 0:
        raise ValueError("positive cell and copy counts and a nonnegative precision required")
    lo,hi = Fraction(0),Fraction(1)
    for _ in range(steps):
        mid = (lo+hi)/2
        a,b = mid.numerator,mid.denominator
        power = 2*cells*copies
        if ((b-a)**2)**power*(b-a) >= (1<<cells)*(a*(b+a))**power*a:
            lo = mid
        else:
            hi = mid
    return lo,hi


def joined_atoms(cells,copies,rare):
    """The product probability of each ordinary word and of the exceptional word."""
    u = Fraction(rare)
    regular = (1-u)/2
    q0 = ((1-u)**2 * (regular*(1-regular))**2)**(cells*copies)
    q1 = (u**2 * (1-regular)**4)**(cells*copies)
    return q0,q1


def joined_prices(cells,copies,rare):
    q0,q1 = joined_atoms(cells,copies,rare)
    size = 2**cells+1
    return size/(2**cells/q0+1/q1), size*min(q0,q1)


def joined_mass_interval(cells,copies,steps):
    lo,hi = joined_critical_interval(cells,copies,steps)
    if lo == 0 or hi == 1:
        raise ValueError("increase the root precision to obtain an interior enclosure")
    low = joined_prices(cells,copies,(lo+hi)/2)[0]
    q0 = joined_atoms(cells,copies,lo)[0]
    q1 = joined_atoms(cells,copies,hi)[1]
    return low,(2**cells+1)/(2**cells/q0+1/q1)
