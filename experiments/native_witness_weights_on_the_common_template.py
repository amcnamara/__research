"""Perfect program counts and physical flatness error for the registered direct SAT printer."""

from fractions import Fraction as Q
from itertools import product
from math import prod

from depth_of_a_hidden_physical_sat_bit import sharp_site_strengths
from fields_at_a_given_spacer_order import first_field
from sat_bit_from_ordered_neutral_cycles import GuardedCut
from truncating_physical_cycle_scores import field_certificate


def guarded_table():
    """Count actual three-helper completions with four passing NAE triangles."""
    cut = GuardedCut([(1, 2, 3)], 1, 1)
    table = {}
    for word in product((0, 1), repeat=3):
        bits = [0] * (1+cut.variables)
        bits[1] = 1
        bits[3:6] = word
        count = 0
        for h in product((0, 1), repeat=3):
            for index, b in zip(cut.helpers[0], h):
                bits[index] = b
            count += cut.score(bits) == 9
        table[word] = count
    return table


def perfect_slot(a, b, c, enabled, table):
    # fixed_clause_layout sorts each program triple by its absolute variable names.
    s = int(enabled)
    pads = sum(prod(table[1, v ^ i, w ^ j] for i, j in product((0, 1), repeat=2))
               for v, w in product((0, 1), repeat=2))
    return pads * sum(table[a, 1-s, d] * table[b, c, 1-d] for d in (0, 1))


def witness_factors():
    table = guarded_table()
    return {abc: Q(perfect_slot(*abc, True, table), perfect_slot(*abc, False, table))
            for abc in product((0, 1), repeat=3)}


def maximum_weight(raw, enabled, factors):
    """The common factor from all disabled slots, padding and unused bits is omitted."""
    def truth(l):
        return ((raw >> (abs(l)-1)) & 1) ^ int(l < 0)
    return prod(factors[tuple(truth(l) for l in row)] for row in enabled)


def forced_family(k, *, first_signs=(1,), last_signs=(1,)):
    if k < 1:
        raise ValueError("at least one independent third literal is required")
    x, y, pad, other = 1, 2, k+3, k+4
    rows = [(y, s*pad, t*other) for s, t in product((-1, 1), repeat=2)]
    rows.extend((s*x, y, t*z) for z in range(3, k+3) for s, t in product(first_signs, last_signs))
    return k+4, tuple(rows)


def forced_counts(k, first_signs=(1,), last_signs=(1,)):
    factors = witness_factors()
    # At y=1, the four force clauses give the same product at every pad assignment.
    weights = []
    for x in (0, 1):
        z_masses = [prod(factors[x ^ (s < 0), 1, z ^ (t < 0)]
                         for s, t in product(first_signs, last_signs)) for z in (0, 1)]
        weights.append((sum(z_masses)**k, z_masses[1]/sum(z_masses)))
    return weights[1][0]/weights[0][0], tuple(prob for _, prob in weights)


def registered_error(m, retained):
    """Upper bound on the oscillation of the true canonical log mass on all maxima."""
    bounds = sharp_site_strengths(retained, Q(1, m), 100)
    ell = retained + 1
    a, j, rep = bounds['repeats'], bounds['coupling'], bounds['replication']
    cert = field_certificate(retained, j, repeats=a)
    theta = cert['theta']
    # A term seam and each cycle end can change bounded adjacent-pair entries.
    seam_pairs = (12*m+1) + 2*(6*m+2) + 6
    seam = 2*seam_pairs*first_field(ell+1)*theta**(ell+1)
    next_tail = 100*m*rep*(2**19*cert['xi'] + 16*cert['delta']*(16*cert['zeta'])**(ell+1))
    # Removing and restoring the spacers at the demand and probe costs O(theta).
    # The canonical cap correction 4*4^(-N) is below m^(-3).
    return j, 12*theta + seam + next_tail + Q(1, m**3)
