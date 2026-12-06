"""Return an exact cover from the signed matching print when its cardinality slack is small."""

from collections import defaultdict, deque
from itertools import combinations

from inverting_the_fifteen_copy_fixed_phase_matching_print import recovered_print


def propagated(scopes, initial):
    """Propagate the ordinary exact-one rows and expose their remaining unassigned sites."""
    incident = defaultdict(list)
    for e,row in scopes.items():
        for x in row:
            incident[x].append(e)
    assigned = dict(initial)
    todo = deque(scopes)
    while todo:
        row = scopes[todo.popleft()]
        rest = [x for x in row if x not in assigned]
        count = sum(assigned.get(x,0) for x in row)
        if count>1 or (not rest and count==0):
            return None
        if count or len(rest)==1:
            for x in rest:
                assigned[x]=1-count
                todo.extend(incident[x])
    rest = {e:tuple(x for x in row if x not in assigned) for e,row in scopes.items()
            if not any(assigned.get(x,0) for x in row)}
    return assigned,rest


def binary_components(rows):
    """Bipartite components of the two-live-option rows, including free isolated triples."""
    graph = {x:[] for r in rows for x in r}
    for row in rows:
        if len(row)==2:
            a,b=row
            graph[a].append(b)
            graph[b].append(a)
    colors = {}
    parts = []
    for root in graph:
        if root in colors:
            continue
        colors[root]=0
        sides=[[],[]]
        todo=[root]
        while todo:
            u=todo.pop()
            c=colors[u]
            sides[c].append(u)
            for v in graph[u]:
                if v not in colors:
                    colors[v]=1-c
                    todo.append(v)
                elif colors[v]==c:
                    return None
        parts.append(tuple(sorted(map(tuple,sides),key=len)))
    return parts


def counted_selection(scopes, shores, *, maximum_slack=0, record=None):
    """Exact decision/search on the admitted slack, with final validation on the original scopes."""
    state = propagated(scopes,{})
    if state is None:
        return None
    fixed, residual = state
    remaining = tuple(sum(shores[e]==side for e in residual) for side in range(3))
    if len(set(remaining))!=1:
        return None
    parts = binary_components(tuple(residual.values()))
    if parts is None:
        return None
    variables = sum(len(a)+len(b) for a,b in parts)
    uneven=[(a,b) for a,b in parts if len(a)!=len(b)]
    imbalance=sum(len(b)-len(a) for a,b in uneven)
    deficit=variables-2*remaining[0]
    slack,odd=divmod(imbalance-deficit,2)
    if record is not None:
        record.update(fixed=len(fixed),sites=variables,shore=remaining[0],
                      imbalance=imbalance,deficit=deficit,slack=slack,
                      isolated=sum(not a for a,b in parts),tied=len(parts)-len(uneven))
    if odd or not 0<=slack<=maximum_slack:
        return None
    for size in range(min(slack,len(uneven))+1):
        for selected in combinations(range(len(uneven)),size):
            if sum(len(uneven[i][1])-len(uneven[i][0]) for i in selected)!=slack:
                continue
            assigned=dict(fixed)
            for i,(small,large) in enumerate(uneven):
                side=int(i in selected)
                assigned.update(dict.fromkeys(small,1-side))
                assigned.update(dict.fromkeys(large,side))
            state=propagated(scopes,assigned)
            if state is None:
                continue
            word, rows=state
            if any(len(r)!=2 for r in rows.values()):
                continue
            fresh=binary_components(tuple(rows.values()))
            if fresh is None:
                continue
            for a,b in fresh:
                word.update(dict.fromkeys(a,1))
                word.update(dict.fromkeys(b,0))
            if all(sum(word[x] for x in row)==1 for row in scopes.values()):
                return word
    return None


def total_shore_word(received, *, maximum_slack=0):
    chart=recovered_print(received)
    selection=counted_selection(chart.scopes,chart.shores,maximum_slack=maximum_slack)
    if selection is None:
        return None
    word,price=chart.extend(selection)
    if price or not all(any(word[abs(x)]^(x<0) for x in row) for row in received):
        raise ValueError("recovered exact cover disagrees with its signed SAT word")
    return word
