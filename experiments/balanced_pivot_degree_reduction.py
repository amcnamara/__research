"""Unweighted balanced sampling from a role-separated signed ternary source."""

from collections import defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import comb


def trimmed_stars(rows):
    """First literal belongs to the designated shore. Drop each local sign excess."""
    groups = defaultdict(lambda: ([], []))
    exterior = set()
    for pivot, a, b in rows:
        if not pivot or not a or not b or abs(a) == abs(b):
            raise ValueError("a proper pivot and two distinct exterior sites are required")
        groups[abs(pivot)][pivot < 0].append((a,b))
        exterior.update((abs(a),abs(b)))
    if exterior.intersection(groups):
        raise ValueError("the pivot and exterior shores overlap")
    balanced = {}
    deleted = 0
    for name, (positive, negative) in groups.items():
        size = min(len(positive),len(negative))
        deleted += abs(len(positive)-len(negative))
        if size:
            balanced[name] = (positive[:size],negative[:size])
    return balanced, deleted


def common_price(half, p):
    """Normalized optimal balanced-star cost at common independent critical rate p."""
    if half < 1 or not 0 <= p <= 1:
        raise ValueError("invalid half-degree or critical probability")
    mass = [comb(half,j) * p**j * (1-p)**(half-j) for j in range(half+1)]
    return sum(min(i,j)*mass[i]*mass[j] for i,j in product(range(half+1), repeat=2))/(2*half)


def section_layout(balanced, clones):
    names = sorted({abs(v) for groups in balanced.values()
                    for side in groups for pair in side for v in pair})
    return {v:clones*j+1 for j,v in enumerate(names)}


def section_rows(chosen, indices, starts, pivot):
    """Translate a pair list and a distinct clone choice into the actual ordinary rows."""
    if len(indices) != 2*len(chosen) or len(set(indices)) != len(indices) or len(chosen)%2:
        raise ValueError("expected distinct clone slots for an even number of rows")
    rows = []
    for slot,(a,b) in enumerate(chosen):
        left = starts[abs(a)] + indices[2*slot]
        right = starts[abs(b)] + indices[2*slot+1]
        rows.append((pivot if slot < len(chosen)//2 else -pivot,
                     left if a>0 else -left, right if b>0 else -right))
    return rows


def compiled_sections(balanced, half, clones, scale):
    """Yield (old pivot, fresh pivot, clauses) in the explicit unweighted reduction."""
    if half < 1 or clones < 4*half or scale < 1:
        raise ValueError("positive degree, sufficient clones and positive scale required")
    starts = section_layout(balanced,clones)
    pivot = len(starts)*clones
    for v,(positive,negative) in balanced.items():
        size = len(positive)
        if not size or len(negative) != size:
            raise ValueError("the two signed groups must have equal positive size")
        unit = size**(2*half-1)
        copies = (scale+unit-1)//unit
        for choices in product(*([positive]*half+[negative]*half)):
            for indices in permutations(range(clones),4*half):
                for _ in range(copies):
                    pivot += 1
                    yield v,pivot,section_rows(choices,indices,starts,pivot)


def conditional_loss(clauses, exterior):
    """Literal failed rows in the better of a fresh pivot's two orientations."""
    demand = [0,0]
    for p,a,b in clauses:
        if exterior[abs(a)] == int(a<0) and exterior[abs(b)] == int(b<0):
            demand[p<0] += 1
    return min(demand)
