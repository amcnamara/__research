"""Build linear positive prism rows with unit independent-set weights.

One Latin cell per conflict. A flag may occupy either moved corner at
different contacts. The two first endpoints are tested jointly for absence.
"""

from collections import defaultdict
from itertools import combinations, product
from types import SimpleNamespace

from linear_positive_triples_on_a_programmable_prism import Split,linear


def unit_contacts(edges,*,inverted=True):
    """Make the marked conflict first. Repeat conflicts to avoid degree-one ports."""
    edges = tuple(edges)
    owner = defaultdict(list)
    for i,(u,v) in enumerate(edges):
        if u==v:
            raise ValueError("the two flags must be distinct")
        owner[u].append((i,1))
        owner[v].append((i,2))
    if not owner or min(map(len,owner.values()))<2:
        raise ValueError("each participating flag needs two cells")
    dest = {}
    for uses in owner.values():
        for port,(cell,slot) in zip(uses,uses[1:]+uses[:1],strict=True):
            assert port[0]!=cell
            dest[port] = 3*cell+slot

    triples = []
    n = 3*len(edges)
    rows = [[] for _ in range(3*n)]
    default = set()
    x = edges[0][0]
    for i,(u,v) in enumerate(edges):
        # The ordinary default takes x alone. The inverted one takes no flags.
        shift = 0 if inverted else 1 if u==x else 2 if v==x else 0
        for a,b in product(range(3),repeat=2):
            c = dest[i,b] if not a and b else 3*i+(a+b)%3
            tr = (3*i+a,3*i+b,c)
            e = len(triples)
            triples.append(tr)
            if (b-a)%3==shift:
                default.add(e)
            for j,r in enumerate(tr):
                rows[n*j+r].append(e+1)
    for row in rows:
        assert len(row)==3 and sum(e-1 in default for e in row)==1
        row.sort(key=lambda e:(e-1 not in default,e!=1))
    rows = tuple(map(tuple,rows))
    assert rows[0][int(not inverted)]==1 and linear(rows)
    split = Split(rows,inverted=inverted,by_color=True)
    assert split.program.advances(3)
    return SimpleNamespace(triples=tuple(triples),marker=0,contacts=edges,
                           default=frozenset(default),split=split,program=split.program)


def favored_neighbors(d):
    """Two wirings of the same 1+2d cells, with a common inverted tap."""
    if d<1:
        raise ValueError("two or more cells needed")
    return (((0,1),)*(2*d+1),
            ((0,1),)+tuple(product((0,1),range(2,d+2))))


def calibrated_contacts(n,edges,k,s,d=0):
    """Test alpha(G)>=k. Positive d adds d neighbors shared by both tap endpoints.

    Neither an independent set nor its count is used in this construction.
    The number of cells is independent of the input edge set for fixed n,k,s,d.
    """
    if n<1 or not 1<=k<=n or s<4 or s%2 or d<0:
        raise ValueError("invalid calibration")
    graph = {tuple(sorted(e)) for e in edges}
    if not all(0<=i<j<n for i,j in graph):
        raise ValueError("expected a simple graph on range(n)")
    clones = range(2+d,2+d+n*s)
    bank = range(clones.stop,clones.stop+(2*k-1)*s//2)
    contacts = [(0,1)]
    if d:
        leaves = range(2,2+d)
        contacts.extend(product((0,1),leaves))
        contacts.extend(product(leaves,clones))
    else:
        contacts.extend(product((0,1),clones))
    contacts.extend(product(clones,bank))
    spare = (clones.start,bank.start)
    for i,j in combinations(range(n),2):
        if (i,j) in graph:
            contacts.extend(product(clones[i*s:(i+1)*s],clones[j*s:(j+1)*s]))
        else:
            contacts.extend([spare]*(s*s))
    return tuple(contacts)


def masses(q,bank,d):
    """Marker membership counts from the number of nonempty clone selections."""
    if d:
        return 2*(bank+q),(1<<d)*bank+q
    return 2*bank,bank+q
