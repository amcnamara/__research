"""Token walks on the normalized diagonal, then two full projections.

Only the canonical numbered matrix, syndrome, marker and budget enter read().
Use on the Dense family under the stated layout and true projection hypotheses.
"""

from collections import Counter

from named_direction_check_on_the_prescribed_matrix import canonical
from relative_indexing_of_numbered_common_zero_kernels import align
from shared_integer_from_numbered_cubic_tables import moments, pin_tests


def index(forms):
    """Read signed 133-site pools via equalities and three-label XORs."""
    occurrences, first = Counter(), {}
    for i,x in enumerate(forms):
        occurrences[x] += 1
        first.setdefault(x,i)
    kind = {x:(m,occurrences[x^1]) for x,m in occurrences.items() if x>=2}
    sites = {}
    ordinary, final, prefix = set(), set(), set()
    for x,pair in kind.items():
        if pair==(61,61):
            sites[x] = min(first[x],first[x^1]), int(first[x]<first[x^1])
        elif pair==(65,1):
            ordinary.add(x)
        elif pair==(68,4):
            final.add(x)
        elif pair==(5,5):
            prefix.add(x)
    n, bad = divmod(len(sites),266)
    if bad or not n or len(final)!=120*n or len(ordinary)!=132*len(final):
        raise ValueError("missing signed site or token class")

    def target(leaf):
        [(j,b)] = [item for x,item in sites.items() if kind.get(x^leaf)==(1,0)]
        return j,b

    seen = set()
    groups = []
    for last in sorted(final):
        if target(last)[0] in seen:
            continue
        # The XOR of the last t leaves is the complement of the prefix.
        used = {last}
        suffix = last
        for _ in range(130):
            [leaf] = [x for x in ordinary if x not in used and suffix^x in prefix]
            suffix ^= leaf
            used.add(leaf)
        [(a,b)] = [(x,x^suffix^1) for x in ordinary if x not in used
                   and x^suffix^1 in ordinary and x^suffix^1 not in used and x<x^suffix^1]
        group = sorted(map(target,used|{a,b}))
        if len(group)!=133 or len({i for i,_ in group})!=133:
            raise ValueError("bad reconstructed row")
        reverse = 1-group[0][1]
        groups.append(tuple((i,b^reverse) for i,b in group))
        seen.update(i for i,_ in group)
    if len(groups)!=n or len(seen)!=133*n:
        raise ValueError("incomplete partition")
    return tuple(sorted(groups))


def charts(tensor,marker):
    length = 1 + max(map(max,tensor))
    groups = index(tensor[j,j,j] for j in range(length))
    ids = tuple(j for g in groups for j,_ in g)
    reports = []
    for bit in (0,1):
        tables = pin_tests(tensor,marker,bit)
        if tables is None:
            raise ValueError("outside the two-trial promise")
        fields = {q:moments(tables,q).on(ids) for q in (3,5)}
        reports.append(align(fields,ids,groups))
    return tuple(reports)


def read(matrix, syndrome, marker, budget):
    """Polynomial promise entrance. Joint enumeration belongs to the caller."""
    if 8*budget != len(syndrome):
        raise ValueError("wrong budget")
    data = canonical(matrix,syndrome,marker,budget)
    if data is None:
        raise ValueError("canonical layout unavailable")
    return charts(*data)
