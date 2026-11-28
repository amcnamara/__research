"""Cold log-partition intervals from parity packets at signed five-row junctions."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache

from check_sat_loss_at_five_row_junctions import clause_weight
from conditional_implication_moments import solve_gf2
from correlated_bond_information import log_bounds
from equality_sign_queries import rank
from visible_sharing import kernel_basis


COLD = F(1, 1 << 256)


@cache
def thermal_table(decorated, t=COLD):
    return tuple(clause_weight((1,)*k+(0,)*(3-k), t, decorated) for k in range(4))


@dataclass
class SourcePackets:
    names: tuple
    equations: tuple
    ordinary: tuple

    @classmethod
    def recognize(cls, clauses):
        """Group named source triples by scope, allowing any row and literal order."""
        groups = defaultdict(list)
        for clause in clauses:
            scope = tuple(sorted(map(abs, clause)))
            if len(scope) != 3 or len(set(scope)) != 3 or not scope[0]:
                raise ValueError("expected three distinct nonzero source names")
            corner = sum(1 << scope.index(-lit) for lit in clause if lit < 0)
            groups[scope].append(corner)
        names = tuple(sorted({v for scope in groups for v in scope}))
        position = {v: i for i, v in enumerate(names)}
        equations, ordinary = [], []
        for scope, corners in sorted(groups.items()):
            if len(corners) == 1:
                ordinary.append(tuple(-v if corners[0] >> i & 1 else v for i, v in enumerate(scope)))
                continue
            parities = {c.bit_count() % 2 for c in corners}
            if len(corners) != 4 or len(set(corners)) != 4 or len(parities) != 1:
                raise ValueError("expected a parity quadruple or one signed ordinary clause per scope")
            mask = sum(1 << position[v] for v in scope)
            equations.append((mask, 1-parities.pop()))
        return cls(names, tuple(equations), tuple(ordinary))

    def syndrome_checks(self):
        """Basis of parity probes that give a fixed answer on every source assignment."""
        columns = [sum(1 << i for i, (row, _) in enumerate(self.equations) if row >> j & 1)
                   for j in range(len(self.names))]
        return kernel_basis(columns, len(self.equations))

    def satisfies_parity_rows(self):
        return solve_gf2(self.equations) is not None


def two_probe_consistency(checks, query, rng):
    """One-sided consistency test. Query takes a subset of intact packet outputs."""
    for _ in range(2):
        probe = 0
        for h in checks:
            if rng.randrange(2):
                probe ^= h
        if query(probe):
            return False
    return True


def normalized_interval(n, r, e, consistent):
    """Bits after dividing by 2**(s+1) A**(r-e) L**e, on the stated two-case promise."""
    if r <= 0 or 8*n > r or not 0 <= 256*e <= r:
        raise ValueError("interval requires n <= r/8 and at most r/256 replacements")
    if consistent:
        return F(0), F(n+3*e)
    return n-F(253, 2)*(r-e)-32*e, n+3*e-252*(F(7, 24)*r-e)


def positive_log2_bounds(value):
    if value < 1:
        raise ValueError("this enclosure expects a scale of at least one")
    low, high = log_bounds(value)
    lo2, hi2 = log_bounds(2)
    return low/hi2, high/lo2


def with_native_scale(lower, upper, intact, e, decorated):
    _, h1, _, h3 = thermal_table(decorated)
    log_a = positive_log2_bounds(h1**3*h3)
    log_l = positive_log2_bounds(36 if decorated else 18)
    s = 4*intact+e
    return (s+1+intact*log_a[0]+e*log_l[0]+lower,
            s+1+intact*log_a[1]+e*log_l[1]+upper)


def signed_score_interval(source, decorated, consistent=None):
    """Interval for the full named-bit log partition on consistent or 7r/24-far inputs."""
    if consistent is None:
        consistent = source.satisfies_parity_rows()
    e, intact = len(source.ordinary), len(source.equations)
    lower, upper = normalized_interval(len(source.names), intact+e, e, consistent)
    return with_native_scale(lower, upper, intact, e, decorated)


def shared_spin_interval(source, decorated, consistent=None):
    """Score an ordinary part attached through a free projection of the XOR kernel.

    The intact rows must be consistent or have charge distance at least 47/160 of
    their number. The ordinary clauses may have arbitrary signs and incidences.
    """
    intact, e = len(source.equations), len(source.ordinary)
    rows = [mask for mask, _ in source.equations]
    used = 0
    for row in rows:
        used |= row
    residual = {abs(lit) for clause in source.ordinary for lit in clause}
    shared = [1 << i for i, v in enumerate(source.names) if used >> i & 1 and v in residual]
    n_a, n_b = used.bit_count(), len(residual)
    if not (0 < intact and 8*n_a <= intact and e <= intact):
        raise ValueError("requires at most one ordinary clause per intact row and n_A <= r_A/8")
    if rank(rows+shared) != rank(rows)+len(shared):
        raise ValueError("the parity kernel does not project onto every shared assignment")
    if consistent is None:
        consistent = source.satisfies_parity_rows()
    if consistent:
        lower, upper = F(0), F(n_a)
    else:
        lower, upper = n_a-F(253, 2)*intact, n_a-252*F(47, 160)*intact
    lower += n_b-32*e-len(shared)
    upper += n_b+3*e-len(shared)
    return with_native_scale(lower, upper, intact, e, decorated)
