"""Test signed subset transitions and measure distance from an exact phase to named bits."""

from collections import defaultdict, deque
from fractions import Fraction
from itertools import combinations

from scoring_pivot_words_from_comparison_histograms import comparison_count


def subset_transitions(site_count, equations, levels):
    """The unoriented labeled edges of the supplied union of subset levels."""
    levels = tuple(sorted(set(levels)))
    if any(not 0<=level<=site_count for level in levels):
        raise ValueError("invalid subset level")
    equations = tuple(equations)
    if any(mask.bit_count()!=4 or mask<0 or mask.bit_length()>site_count or bit not in (0,1)
           for mask,bit in equations):
        raise ValueError("each check needs four distinct in-range sites and a binary sign")
    vertices = {sum(1<<i for i in group) for level in levels for group in combinations(range(site_count),level)}
    edges = [(x,x^mask,j) for x in vertices for j,(mask,_) in enumerate(equations)
             if x<x^mask and x^mask in vertices]
    return vertices,edges


def signed_gauge(vertices, edges, signs):
    """Assign one phase per vertex or return a closed walk with negative product."""
    neighbors = defaultdict(list)
    for x,y,j in edges:
        neighbors[x].append((y,j))
        neighbors[y].append((x,j))
    phase = {}
    parents = {}
    components = []
    for root in sorted(vertices):
        if root in phase:
            continue
        phase[root] = 0
        parents[root] = None
        queue = deque([root])
        group = []
        while queue:
            x = queue.popleft()
            group.append(x)
            for y,j in neighbors[x]:
                wanted = phase[x]^signs[j]
                if y not in phase:
                    phase[y] = wanted
                    parents[y] = (x,j)
                    queue.append(y)
                elif phase[y]!=wanted:
                    walk = [(x,y,j)]
                    at = y
                    while parents[at] is not None:
                        prev,idx = parents[at]
                        walk.append((at,prev,idx))
                        at = prev
                    tail = []
                    at = x
                    while parents[at] is not None:
                        prev,idx = parents[at]
                        tail.append((prev,at,idx))
                        at = prev
                    return None,None,walk+tail[::-1]
        components.append(group)
    return phase,components,None


def closest_component_phases(edges, phase, components, word):
    """Measure endpoint-weighted Hamming distance modulo the free component signs."""
    degree = defaultdict(int)
    for x,y,_ in edges:
        degree[x] += 1
        degree[y] += 1
    paid = 0
    for group in components:
        total = sum(degree[x] for x in group)
        differ = sum(degree[x] for x in group if phase[x]!=(word&x).bit_count()%2)
        paid += min(differ,total-differ)
    return Fraction(paid,2*len(edges)) if edges else Fraction(0)


def full_pair_distance(pos_equal, neg_equal):
    if not (0<=pos_equal<=15 and 0<=neg_equal<=15):
        raise ValueError("the equal-literal counts must fit the two banks")
    mismatches = comparison_count(pos_equal,neg_equal)
    minority = 15-abs(pos_equal-neg_equal)
    return Fraction(15*minority+2*mismatches,1350)
