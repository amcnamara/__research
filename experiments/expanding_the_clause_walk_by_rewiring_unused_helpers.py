"""Give the clause-to-site walk a spectral gap by permuting only the split printer's filler names."""

from collections import defaultdict
from math import isqrt

from public_two_copy_lists_for_gap_sat import proper


def row_permutations(count):
    """One cycle per port group and the involution reversing the torus graph's directed ports."""
    if count < 8:
        raise ValueError("at least eight unsplit clauses are required")
    side = isqrt(count//8)
    cells = side*side
    size, extra = divmod(count,cells)
    offsets = [i*size+min(i,extra) for i in range(cells+1)]
    successor = list(range(count))
    reverse = list(range(count))
    for vertex in range(cells):
        start, stop = offsets[vertex:vertex+2]
        for i in range(start,stop):
            successor[i] = i+1 if i+1<stop else start
        x,y = divmod(vertex,side)
        neighbors = ((x+2*y,y), (x+2*y+1,y), (x,y+2*x), (x,y+2*x+1))
        for port,(a,b) in enumerate(neighbors):
            target = (a%side)*side+(b%side)
            left, right = start+port, offsets[target]+port+4
            reverse[left], reverse[right] = right, left
    return successor, reverse


def filler_rows(count, expanded):
    if expanded:
        successor, reverse = row_permutations(count)
    else:
        successor, reverse = range(count), [(i+1)%count for i in range(count)]
    first = 3*count+1
    for i,(j,k) in enumerate(zip(successor,reverse)):
        a,b,c = first+3*i, first+3*j+1, first+3*k+2
        yield (-a,-b,-c)
        yield (-a,b,-c)
        yield (a,-b,-c)


def rewire_numbered_print(rows, *, to_expander):
    """Convert between the two endpoint schedules, checking the received filler before changing it."""
    rows = tuple(map(tuple,rows))
    count, remainder = divmod(len(rows),10)
    if remainder or count<8:
        raise ValueError("expected the numbered ten-row occurrence split")
    start=7*count
    if rows[start:] != tuple(filler_rows(count, not to_expander)):
        raise ValueError("the received helper endpoints do not follow the claimed schedule")
    return rows[:start]+tuple(filler_rows(count, to_expander))


def split_occurrences_on_expander(clauses):
    """The tenfold print on clause occurrences, with one directed cycle per semantic variable."""
    if not proper(clauses) or len(clauses)<8:
        raise ValueError("expected at least eight proper ternary clauses")
    occurrences=defaultdict(list)
    rows=[]
    for r,row in enumerate(clauses):
        clones=tuple(3*r+i+1 for i in range(3))
        for z,lit in zip(clones,row):
            occurrences[abs(lit)].append(z)
        rows.append(tuple(z if lit>0 else -z for z,lit in zip(clones,row)))
    if any(len(group)<2 for group in occurrences.values()):
        raise ValueError("each semantic variable needs at least two occurrences")
    next_clone={z:w for group in occurrences.values() for z,w in zip(group,group[1:]+group[:1])}
    total=3*len(clauses)
    for z in range(1,total+1):
        h=z+total
        rows.extend(((-z,next_clone[z],h),(-z,next_clone[z],-h)))
    rows.extend(filler_rows(len(clauses),True))
    return tuple(rows),dict(occurrences)


def split_five_occurrences(clauses):
    """The direct five-occurrence reduction and its majority-rounding occurrence lists."""
    rows,groups=split_occurrences_on_expander(clauses)
    if any(len(group)!=5 for group in groups.values()):
        raise ValueError("every original variable must occur exactly five times")
    return rows,groups
