"""Additive optimization over unit Gram matrices with an exact rational fallback."""

from fractions import Fraction
from math import ceil, lcm

import numpy as np
from sympy import Matrix, eye

from source_ground_certificates import is_psd


def inner(left, right):
    return sum(a*b for a,b in zip(left,right))


def clip_diagonal(matrix):
    """Shorten rows with large norms, then pad each diagonal in a private direction."""
    scales = [Fraction(1)/max(Fraction(1),Fraction(matrix[i,i])) for i in range(matrix.rows)]
    return Matrix(matrix.rows,matrix.rows,
                  lambda i,j: 1 if i == j else matrix[i,j]*scales[i]*scales[j])


def ray_projector(direction, vector):
    n = direction.rows
    ray = vector*vector.T/(vector.dot(vector))
    return inner(direction,ray), n*ray


def spectral_certificate(objective, tolerance):
    """Try a feasible rational spectral Gram and certify it with a diagonal dual bound."""
    n = objective.rows
    try:
        values, frame = np.linalg.eigh(np.array(objective.tolist(),dtype=float))
        selected = frame[:,values>=values[-1]-1e-9*max(1,abs(values[-1]))]
        lengths = np.linalg.norm(selected,axis=1)
        coordinates = selected/np.where(lengths>1e-14,lengths,1)[:,None]
        grid = 10**9
        vectors = Matrix(np.rint(grid*coordinates).astype(np.int64).tolist())/grid
    except (ValueError,OverflowError,np.linalg.LinAlgError):
        return None
    gram = clip_diagonal(vectors*vectors.T)
    score = inner(objective,gram)
    uniform = (score+tolerance)/n
    dual = uniform*eye(n)-objective
    if is_psd(dual.tolist()):
        return gram
    for i in range(n):
        dual[i,i] += sum(objective[i,j]*gram[j,i] for j in range(n))+tolerance/n-uniform
    return gram if is_psd(dual.tolist()) else None


def linear_step(direction, accuracy):
    """Return a rational trace-n rank-one point within n*accuracy of the linear maximum."""
    n = direction.rows

    def certified(value):
        upper = (value+accuracy)*eye(n)-direction
        return is_psd(upper.tolist())

    # A floating candidate is optional. The acceptance comparison is exact.
    try:
        _, frame = np.linalg.eigh(np.array(direction.tolist(),dtype=float))
        vector = Matrix([round(float(x)*(1<<40)) for x in frame[:,-1]])
        value, projector = ray_projector(direction,vector)
        if certified(value):
            return projector
    except (ValueError, OverflowError, np.linalg.LinAlgError):
        pass

    shifted = direction+3*eye(n)
    denominator = lcm(*(int(a.q) for a in shifted))
    power = shifted*denominator
    if not any(power):
        return n*eye(n)[:,0]*eye(n)[:,0].T
    exponent = 1
    while True:
        # Use every original coordinate seed. A basis of their span need not have the trace bound.
        choices = (ray_projector(direction,power[:,j]) for j in range(n) if any(power[:,j]))
        value, projector = max(choices,key=lambda item:item[0])
        if exponent >= ceil(6*n/accuracy) or certified(value):
            return projector
        power = power*power
        exponent *= 2


def correlation_gram(weights, tolerance):
    """Compute a feasible rational Gram with additive objective error at most tolerance."""
    h = Matrix(weights)
    n = h.rows
    if n < 1 or h.cols != n or h != h.T or tolerance <= 0:
        raise ValueError("a symmetric nonempty objective and positive tolerance are required")
    for i in range(n):
        h[i,i] = 0
    radius = max(sum(abs(h[i,j]) for j in range(n)) for i in range(n))
    if not radius:
        return eye(n)
    h = h/radius
    budget = min(Fraction(n),Fraction(tolerance)/Fraction(radius))
    certificate = spectral_certificate(h,budget)
    if certificate is not None:
        return certificate
    delta = budget/4
    smooth = delta/n
    grid = ceil(16*n/delta)
    steps = ceil(16*n*n/(smooth*delta))+2
    point = eye(n)
    for iteration in range(steps):
        gradient = h.copy()
        rounded = h.copy()
        value = inner(h,point)
        for i in range(n):
            excess = max(0,point[i,i]-1)
            derivative = 2*min(1,excess/smooth)
            penalty = excess**2/smooth if excess < smooth else 2*excess-smooth
            value -= penalty
            gradient[i,i] -= derivative
            rounded[i,i] -= Fraction(int(derivative*grid),grid)
        following = linear_step(rounded,delta/(4*n))
        gram = clip_diagonal(point)
        upper = value+inner(gradient,following-point)+delta/2
        if upper-inner(h,gram) <= budget:
            return gram
        step = Fraction(2,iteration+2)
        point = (1-step)*point+step*following
    return clip_diagonal(point)
