"""Find two based shear returns that cannot preserve the same end of the free tree."""

from collections import deque
from fractions import Fraction

from shear_returns_on_the_cold_selector_torus import (
    IDENTITY, edges, inverse, linear_step, short_return_or_separator, tree_path,
)
from visible_residue_selector_patterns import neighbors


def multiply(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def invert(x):
    a, b, c, d = x
    return d, -b, -c, a


def component_pair(allowed, root, side):
    queue = deque([root])
    labels = {root: IDENTITY}
    parent = {root: None}
    first = None
    while queue:
        u = queue.popleft()
        for edge in edges(u, side):
            _, v, axis, _, sign = edge
            if v not in allowed:
                continue
            label = linear_step(labels[u], axis, sign)
            if v not in labels:
                labels[v], parent[v] = label, edge
                queue.append(v)
                continue
            returned = multiply(invert(labels[v]), label)
            if returned == IDENTITY:
                continue
            if first is None:
                first = returned, edge
            elif multiply(first[0], returned) != multiply(returned, first[0]):
                walks = []
                for closing in (first[1], edge):
                    out = tree_path(parent, closing[0])
                    back = tree_path(parent, closing[1])
                    walks.append(out+[closing]+[inverse(e) for e in reversed(back)])
                return tuple(walks), set(labels)
    return (), set(labels)


def cyclic_components(sites, side):
    remaining = set(sites)
    while remaining:
        walks, component = component_pair(remaining, min(remaining), side)
        if walks:
            return False
        remaining.difference_update(component)
    return True


def pack_pairs_or_delete(sites, side, epsilon=Fraction(1, 400)):
    if not 0 < epsilon < 1 or side < 1:
        raise ValueError("expected a positive side and separation fraction in (0,1)")
    remaining = set(sites)
    pairs = []
    while remaining:
        pair, separator = short_return_or_separator(remaining, side, epsilon, component_pair)
        if not pair:
            return pairs, separator
        pairs.append(pair)
        remaining.difference_update(edge[0] for walk in pair for edge in walk)
    return pairs, set()


def decreasing_parents(site):
    """Parents in the integral affine action. A loop is charged once."""
    def rank(v):
        return abs(4*v[0]+1)+abs(4*v[1]+1)

    out = neighbors(site)
    return [v for v in out if rank(v) < rank(site)] + [site]*(out.count(site)//2)
