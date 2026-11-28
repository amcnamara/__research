"""A quadratic loss tilt and deterministic source witness on an intact parity fiber."""

from math import gcd

def walsh_moments(table):
    """The first three raw moments of W=8V under uniform free coordinates."""
    mean = table.get(0, 0)
    terms = sorted((h, c) for h, c in table.items() if h and c)
    variance = sum(c*c for _, c in terms)
    triples = 0
    for i, (g, a) in enumerate(terms):
        for j in range(i+1, len(terms)):
            h, b = terms[j]
            k = g ^ h
            if k > h:
                triples += a*b*table.get(k, 0)
    return 1, mean, mean*mean+variance, mean**3+3*mean*variance+6*triples


def tilt_matrix(table, clauses):
    """Entries (00,01,11) of the integer form E[(4W-3s)(a+bW)^2]."""
    moments = walsh_moments(table)
    return tuple(4*moments[j+1]-3*clauses*moments[j] for j in range(3))


def negative_direction(matrix):
    u, v, w = matrix
    if u < 0:
        return 1, 0
    if w < 0:
        return 0, 1
    if u*w >= v*v:
        return None
    a, b = (-v, u) if u else (w+1, -2*v)
    scale = gcd(abs(a), abs(b))
    return a//scale, b//scale


def score(matrix, tilt):
    u, v, w = matrix
    a, b = tilt
    return u*a*a+2*v*a*b+w*b*b
