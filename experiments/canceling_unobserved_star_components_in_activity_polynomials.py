"""Cancel independent row-matroid blocks before computing an exact local Gibbs response."""

from collections import defaultdict
from fractions import Fraction
from math import comb

from networkx.utils import UnionFind
from sympy import Poly, Symbol, ZZ

from decoding_short_star_syndromes_for_phase_pair_products import row_sum
from grouped_tree_selection import insert
from normal_satellite_algorithms import trim
from signed_thermal_fibers_of_disjoint_star_dependencies import reduce_row
from synthesizing_pauli_clause_updates import parity


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def fundamental(rows):
    basis = {}
    dependencies = []
    for i,row in enumerate(rows):
        residual, support = reduce_row(row,basis)
        support ^= 1 << i
        if residual:
            basis[residual.bit_length()-1] = residual,support
        else:
            dependencies.append(support)
    return basis,dependencies


def compress(mask, sites):
    return sum(((mask>>v)&1)<<j for j,v in enumerate(sites))


def reduced(numerator, denominator):
    numerator,denominator = trim(numerator.copy()),trim(denominator.copy())
    if not denominator or not denominator[0]:
        raise ValueError("an analytic origin with a nonzero denominator is required")
    z = Symbol("z")
    top = Poly.from_list(numerator[::-1] or [0],z,domain=ZZ)
    bottom = Poly.from_list(denominator[::-1],z,domain=ZZ)
    common = top.gcd(bottom)
    top,bottom = top.exquo(common),bottom.exquo(common)
    scale = int(bottom.nth(0))
    def normalized(poly):
        return trim([Fraction(int(c),scale) for c in reversed(poly.all_coeffs())])
    return normalized(top),normalized(bottom)


def positive_expansion(n, mismatch):
    """Coefficients of (1+z)^(n-mismatch) (1-z)^mismatch."""
    return [sum((-1)**j*comb(mismatch,j)*comb(n-mismatch,k-j)
                for j in range(max(0,k-(n-mismatch)),min(k,mismatch)+1))
            for k in range(n+1)]


class ActivityComponents:
    def __init__(self, rows):
        self.rows = tuple(rows)
        if any(r < 0 for r in self.rows):
            raise ValueError("binary masks must be nonnegative")
        groups = UnionFind(range(len(self.rows)))
        _,dependencies = fundamental(self.rows)
        for circuit in dependencies:
            members = list(indices(circuit))
            groups.union(*members)
        components = defaultdict(list)
        for i in range(len(self.rows)):
            components[groups[i]].append(i)
        self.component = {i:members for members in components.values() for i in members}

    def polynomials(self, target, marked, *, method=None, cap=None):
        """Return the component numerator and denominator for one named spin."""
        members = self.component[marked]
        rows = [self.rows[i] for i in members]
        local = compress(target,members)
        i = members.index(marked)
        n = len(rows)
        basis,kernel = fundamental(rows)
        rank = len(basis)
        if method is None:
            method = "primal" if rank <= len(kernel) else "dual"
        if method not in ("dual","primal"):
            raise ValueError("unknown expansion")
        exponent = len(kernel) if method=="dual" else rank
        if cap is not None and exponent > cap:
            raise ValueError("the requested component exceeds the enumeration cap")
        den = [0]*(n+1)
        num = [0]*(n+1)
        if method=="dual":
            for choice in range(1<<len(kernel)):
                mask = row_sum(kernel,choice)
                sign = (-1)**parity(mask&local)
                den[mask.bit_count()] += sign
                num[(mask^(1<<i)).bit_count()] += sign
        else:
            sites = 0
            for row in rows:
                sites |= row
            pivots = {}
            cols = []
            for site in indices(sites):
                col = sum(((row>>site)&1)<<j for j,row in enumerate(rows))
                if insert(pivots,col):
                    cols.append(col)
            assert len(cols)==rank
            layers = {}
            for choice in range(1<<rank):
                mismatches = local^row_sum(cols,choice)
                layer = layers.setdefault(mismatches.bit_count(),[0,0])
                layer[0] += 1
                layer[1] += (-1)**((mismatches>>i)&1)
            states = 1 << rank
            for weight,(count,signed_count) in layers.items():
                poly = positive_expansion(n,weight)
                for j,coefficient in enumerate(poly):
                    den[j] += count*coefficient
                    num[j] += signed_count*coefficient
            if any(x%states for x in den+num):
                raise ArithmeticError("the character sum is not integral")
            den = [x//states for x in den]
            num = [x//states for x in num]
        return trim(num),trim(den),(n,rank,n-rank)

    def spin(self, target, marked, activity, cap=None):
        num,den,dimensions = self.polynomials(target,marked,cap=cap)
        numerator,denominator = reduced(num,den)
        def evaluate(poly):
            value = 0
            for coefficient in reversed(poly):
                value = value*activity+coefficient
            return value
        return evaluate(numerator)/evaluate(denominator),dimensions
