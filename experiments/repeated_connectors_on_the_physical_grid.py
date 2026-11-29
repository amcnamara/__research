"""Certify the random-site heat-bath rate for the repeated-connector native grid."""

from fractions import Fraction as F
from functools import lru_cache
from math import ceil, factorial

from crossed_control_rows_on_the_xor_path import GAIN, chart_remainder


def exp_interval(x, bits=280):
    """Dyadic enclosures of exp(x) on [0,2] by outward-rounded Taylor evaluation."""
    x = F(x)
    if not 0 <= x <= 2 or type(bits) is not int or bits < 1:
        raise ValueError("expected 0 <= x <= 2 and a positive precision")
    scale = 1 << bits
    xlo = int(x*scale)
    xhi = ceil(x*scale)
    degree = 4
    # The remaining series is bounded by twice the next term at the upper endpoint.
    while (scale << (degree+2)) > factorial(degree+1):
        degree += 1
    lo = hi = scale
    for i in range(degree,0,-1):
        den = i*scale
        lo = scale + xlo*lo//den
        hi = scale + (xhi*hi+den-1)//den
    return F(lo,scale),F(hi+1,scale)


@lru_cache(maxsize=1)
def calibrated_bounds():
    """Single-cell residual span and summed mixed residual at every b <= H."""
    a,j = 200000,190
    theta,zeta,_ = chart_remainder(a,j,j)
    g = GAIN*theta
    h = ceil(64/g)
    sites = 56*h+24
    xi = F(1,1 << (96*(2*j//5-5)))
    tail = F(1024,7)*zeta*sites*(120*xi+1008*a*theta)
    canonical = 2*F(3,5)**(121*24)
    span = 2*tail+240*sites*xi+2*canonical
    mixed = 8*tail+480*sites*xi+4*canonical
    return g,h,span,mixed


def interior_row(z):
    """Frozen interior TV row on the interval where the maximizing mixed field is m=1."""
    return 1+(2*z**3+3*z-1)/(1+z*z)


def connector_from_inventory(path_count,cell_rows,cell_columns):
    """Read the common connector multiplicity from the public rectangular geometry."""
    if min(cell_rows,cell_columns) < 1:
        raise ValueError("a nonempty cell rectangle is required")
    cells = cell_rows*cell_columns
    edges = 2*(cell_rows*(cell_columns-1)+cell_columns*(cell_rows-1))
    _,h,_,_ = calibrated_bounds()
    extra = path_count-24*cells-40*h*cells
    if not edges and extra == 0:
        return 1
    if extra < 1 or not edges or extra%(4*edges):
        raise ValueError("the path count does not fit the repeated-connector grid")
    return extra//(4*edges)


def free_neighbor_degree(free,shape):
    """Maximum exposed connector degree in a row-major cell rectangle."""
    if shape is None:
        return 4
    rows,cols = shape
    sites = set(free)
    largest = 0
    for i in sites:
        r,c = divmod(i,cols)
        neighbors = ((r-1,c),(r+1,c),(r,c-1),(r,c+1))
        count = sum(0<=u<rows and 0<=v<cols and u*cols+v in sites for u,v in neighbors)
        largest = max(largest,count)
    return largest


@lru_cache(maxsize=16)
def connector_sweeps(repetition,free_degree=4):
    """An integer upper bound on 1/(1-row sum) at the registered strengths."""
    if type(repetition) is not int or repetition < 1 or free_degree not in range(5):
        raise ValueError("expected a positive connector repetition and a free degree from zero through four")
    if repetition == 1:
        return 2
    g,h,_,_ = calibrated_bounds()
    beta = g*repetition
    if repetition > h or (free_degree==4 and beta > F(1,3)):
        raise ValueError("this connector strength exceeds the certified heat-bath range")
    if not free_degree or beta <= F(1,10):
        return 2
    pieces = max(1,ceil(beta))
    _,part = exp_interval(2*beta/pieces)
    y = part**pieces
    z = (y-1)/(y+1)
    leading = free_degree*z if free_degree<4 or beta<=F(1,4) else interior_row(z)
    row = leading + F(1,1 << 240)
    if row >= 1:
        raise ValueError("the certified total influence reaches one")
    return ceil(1/(1-row))


@lru_cache(maxsize=16)
def physical_grid_sweeps(repetition, free_degree=4):
    """Price the whole-cell chain using either direct influence or its spectral gap."""
    try:
        return connector_sweeps(repetition, free_degree)
    except ValueError:
        # The split-block Dirichlet comparison is uniform over whole-cell pins.
        if type(repetition) is int and repetition >= 1 and free_degree in range(5):
            gain, maximum, _, _ = calibrated_bounds()
            beta = repetition*gain
            if beta <= F(2, 5):
                return 64
            if repetition <= maximum and free_degree <= 2:
                # An interval refresh contracts on each free path or cycle. Splicing
                # two interval words transfers the bound to the original cell update.
                length = 1 << (2+ceil(3*beta))
                return 4*length*(1 << ceil(24*beta))
        raise
