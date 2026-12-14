"""Optional refinement on the full normalized column list.

Return separate unsigned comparison degrees and the two sides of the
quinary comparisons, with t any observed orientation of a varying site.
"""
from collections import Counter

from counting_mixed_charge_degrees_on_affine_diagonals import splits, unmated


def typed(counts,t):
    events = unmated(counts)
    tags = {(5,1):3, (9,1):5, (12,4):5}
    groups = splits(events,t)
    other = [x for pair in splits(events,t^1) for x in pair]
    types = Counter()
    for pair in groups:
        primes = {tags[key] for x in pair for y in other
                  if (key:=(counts.get(x^y),counts.get(x^y^1))) in tags}
        q, = primes
        types[q] += 1
    if types[3]%3 or types[5]%5:
        raise ValueError("incomplete incidence")
    return types[3]//3,types[5]//5


def equal_side(counts,t):
    """Variable five-color comparisons on which t selects equality."""
    events = unmated(counts)
    terminals = {x for x in counts if counts[x]==12 and counts.get(x^1)==4}
    repeated = {x for x in events if counts[x]>=2}
    first = {x:[u for u in repeated if u^x in repeated] for x in terminals}
    left = [x for pair in splits(events,t) for x in pair]
    right = [y for pair in splits(events,t^1) for y in pair]
    found = set()
    for r in left:
        for s in right:
            y = r^s
            if y in terminals:
                for x,pieces in first.items():
                    if x!=y and any(u==r or u^r in events for u in pieces):
                        found.add(tuple(sorted((x,y))))
    return len(found)


def recover(counts,t):
    a,b = typed(counts,t)
    v,w = equal_side(counts,t),equal_side(counts,t^1)
    if v+w!=b:
        raise ValueError("lost a comparison")
    return a,v,w


def signed_row(counts, inputs):
    """Affine consequence modulo five on any orientations of sites and marker.

    inputs must include one event per site and one for the marker.
    A 24/6 pair occurs twice per fixed nonzero shift.
    """
    fixed,rem = divmod(sum(n==24 and counts.get(x^1)==6 for x,n in counts.items()),2)
    if rem:
        raise ValueError("partial fixed comparison")
    terms = []
    for t in inputs:
        _,v,w = recover(counts,t)
        fixed += v
        terms.append((w-v)%5)
    return tuple(terms),fixed%5
