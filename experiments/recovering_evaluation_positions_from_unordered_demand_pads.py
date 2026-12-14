"""Infer the public evaluation order from a labelled seed and unlabelled zero pads.

No internal coordinate chart is assumed. The seed gives physical-to-public
addresses for the few labelled old zeros. The first reservoir gives physical
addresses only. A second reservoir is selected from the first decoded list.
"""
from dataclasses import dataclass

from joint_cover_on_reindexed_demand_checks import basis
from linear_support_by_two_recovered_evaluation_spaces import Layer, units


def restrict(row, m, ids):
    return tuple(row[m*i+j] for i in ids for j in range(m))


def puncture(q, generators, m, ids):
    return basis(q, (restrict(g, m, ids) for g in generators), m*len(ids))


def shorten(q, checks, m, d, hidden):
    forced = [(0,)*j+(1,)+(0,)*(d*m-j-1)
              for i in hidden for j in range(m*i, m*(i+1))]
    return basis(q, list(checks)+forced, d*m)


def directions(q, labels):
    """Check enough true translates even after one exceptional root."""
    labels = set(labels)
    for lost in labels:
        a = labels-{lost}
        for unit, need in ((1, 3), (q, 1)):
            def plus(i):
                return i+unit if (i//unit) % q < q-1 else i-(q-1)*unit
            if sum(plus(i) in a for i in a) < need:
                return False
    return True


def anchor_rank(q, m, s, polynomials, points, local_checks):
    """Rank of the output at the first labelled position over all admissible maps."""
    n = m*len(points)
    equations = (tuple(h[i]*x for i in range(n) for x in row[points[i//m]])
                 for h in local_checks for row in polynomials)
    maps = basis(q, equations, n*s)
    return m-len(basis(q, (f[k:m*s:s] for f in maps for k in range(s)), m))


@dataclass(frozen=True)
class Reindexed:
    public_to_physical: tuple
    top_rows: int
    trials: tuple

    def reorder(self, row):
        m, rem = divmod(len(row), len(self.public_to_physical))
        if rem or not m:
            raise ValueError("bad input length")
        return restrict(row, m, self.public_to_physical)


def recover(q, checks, d, m, local_dim, lower_size, lower_degree,
            zero_indices, seed, reservoir):
    """Recover one checked bijection or reject. The proof assumes honest anchors."""
    s = m-local_dim-lower_size
    if s < 2:
        raise ValueError("insufficient separation")
    H = tuple(tuple(h) for h in checks)
    zero_indices = frozenset(zero_indices)
    reservoir = tuple(reservoir)
    keys, labels = tuple(seed), tuple(seed.values())
    if not (len(keys) >= 7 and len(set(labels)) == len(keys)
            and set(labels) <= zero_indices <= set(range(d)) and directions(q, labels)
            and len(set(keys+reservoir)) == len(keys)+len(reservoir)
            and set(keys+reservoir) <= set(range(d))):
        raise ValueError("invalid anchors")
    K = len(reservoir)+3
    t = len(keys)+len(reservoir)
    # When the lower interpolation covers the puncture as well as
    # the frozen positions, even the lower section is unrestricted.
    minimum = m if lower_degree >= t+1 else s+local_dim
    if minimum <= m-s:
        raise ValueError("insufficient separation")
    full = basis(q, H, d*m)
    rank = t*m-len(puncture(q, full, m, keys+reservoir))
    top_rows = rank-local_dim*t-min(t, lower_degree)*lower_size
    if top_rows//s != K:
        raise ValueError("wrong reservoir size or received rank")

    polynomials = tuple(Layer(q, d, units(s), 3).polynomial_rows())
    unused = tuple(i for i in range(d) if i not in labels)
    known = dict(seed)
    trials = []

    def find(frozen, todo):
        generators = shorten(q, H, m, d, frozen)
        for site in todo:
            constraints = puncture(q, generators, m, keys+(site,))
            results = tuple((guess, anchor_rank(q, m, s, polynomials, labels+(guess,),
                                                constraints)) for guess in unused)
            trials.append((site, results))
            winners = [p for p, r in results if r >= minimum]
            if len(winners) != 1 or any(m-s < r < minimum for p, r in results):
                raise ValueError("failed the anchor gap")
            known[site] = winners[0]

    find(reservoir, (i for i in range(d) if i not in seed and i not in reservoir))
    if reservoir:
        replacement = [i for i, j in known.items() if i not in seed and j in zero_indices]
        if len(replacement) < len(reservoir):
            raise ValueError("too few replacement zero pads")
        find(replacement[:len(reservoir)], reservoir)
    if set(known.values()) != set(range(d)):
        raise ValueError("not a bijection")
    order = tuple(i for i, j in sorted(known.items(), key=lambda t: t[1]))
    return Reindexed(order, top_rows, tuple(trials))
