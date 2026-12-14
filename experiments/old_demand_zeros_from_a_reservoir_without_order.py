"""Read physical old zero sets from a *set* of unaddressed old-zero blocks.

The public set of evaluation indices of old-zero blocks is known. No member
of the supplied physical reservoir has its own evaluation address. This
reader assumes the generated family, including the old short relations.
"""
from dataclasses import dataclass
from itertools import combinations, permutations

from joint_cover_on_reindexed_demand_checks import basis
from old_zero_sets_from_full_block_images_of_demand_evaluations import (
    OldQuotient, recover as image_quotient)
from recovering_evaluation_positions_from_unordered_demand_pads import (
    Reindexed, directions, puncture, recover as extend, shorten)


def locate(q, checks, d, m, local_dim, lower_size, lower_degree, reservoir):
    """Rank and all physical old-zero locations. Input contains > K such locations."""
    R = tuple(sorted(set(reservoir)))
    if not R or not set(R) <= set(range(d)):
        raise ValueError("empty or invalid reservoir")
    s = m-local_dim-lower_size
    if s < 2:
        raise ValueError("small upper alphabet")
    H = tuple(map(tuple, checks))
    dimension = len(basis(q, H, m*d))
    # For the whole reservoir, rank is the loss in dimension upon shortening.
    W = shorten(q, H, m, d, R)
    top = dimension-len(W)-local_dim*len(R)-lower_size*min(lower_degree, len(R))
    K = top//s
    if K < 3 or K+1 > len(R) or K+2 > lower_degree:
        raise ValueError("unexpected reservoir rank")
    frozen = R[:K+1]
    if len(frozen) != len(R):
        W = shorten(q, H, m, d, frozen)
    pads = set(frozen)
    for i in range(d):
        if i not in pads:
            delta = m-len(puncture(q, W, m, (i,)))-local_dim-lower_size
            if delta == 0:
                pads.add(i)
            elif delta != 1:
                raise ValueError("unexpected surviving block rank")
    if not set(R) <= pads:
        raise ValueError("inconsistent zero information")
    return top, tuple(sorted(pads))


def seed_labels(q, public):
    """Try the smallest cardinality first. At most twelve suffice."""
    for size in range(7, 13):
        for seed in combinations(sorted(public), size):
            if directions(q, seed):
                return seed
    raise ValueError("no seed")


@dataclass(frozen=True)
class PhysicalQuotient:
    layout: Reindexed
    quotient: OldQuotient
    physical_zero_pads: tuple
    attempts: int

    def project(self, supplied):
        ordered = self.quotient.project(self.layout.reorder(supplied))
        answer = [0]*len(ordered)
        for j, i in enumerate(self.layout.public_to_physical):
            answer[i] = ordered[j]
        return tuple(answer)


def recover(q, checks, d, m, local_dim, lower_size, lower_degree, public, reservoir):
    """Stop at the first order passing extension, the pad set and global images."""
    H = tuple(map(tuple, checks))
    public = tuple(sorted(set(public)))
    if not set(public) <= set(range(d)):
        raise ValueError("unknown public address")
    dims = d, m, local_dim, lower_size, lower_degree
    top, pads = locate(q, H, *dims, reservoir)
    if len(pads) != len(public):
        raise ValueError("wrong pad count")
    labels = seed_labels(q, public)
    required = top//(m-local_dim-lower_size)-3
    if len(pads) < 2*required+len(labels):
        raise ValueError("too few zero pads")
    for attempt, physical in enumerate(permutations(pads, len(labels)), 1):
        seed = dict(zip(physical, labels, strict=True))
        frozen = [i for i in pads if i not in seed][:required]
        try:
            layout = extend(q, H, *dims, public, seed, frozen)
            if (layout.top_rows != top or
                    sorted(layout.public_to_physical[j] for j in public) != list(pads)):
                continue
            Q = image_quotient(q, tuple(map(layout.reorder, H)), *dims, public)
        except ValueError:
            continue
        return PhysicalQuotient(layout, Q, pads, attempt)
    raise ValueError("no compatible evaluation order")
