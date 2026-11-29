"""Keep the signed-bank fiber and its decoder on connected covers of the component graph."""

from collections import Counter,deque
from math import isqrt

import networkx as nx

from a_satisfiable_charge_on_a_whole_component_cover import multiply_mod
from gaussian_witnesses_on_signed_ordinary_triples import loss
from repairing_even_literal_corners_in_a_fixed_ternary_parity_fiber import (
    repair_fiber,signed_pair_center,
)
from whole_component_pivot_laws import model_from_rows


def generator(i,p):
    return tuple(x%p for x in (1+4*i,-8*i*i,2,1-4*i))


def sheet_group(p):
    if p < 3 or any(p%d == 0 for d in range(2,isqrt(p)+1)):
        raise ValueError("a prime modulus above two is required")
    steps = [generator(i,p) for i in (1,2)]
    identity = 1,0,0,1
    numbers = {identity:0}
    queue = deque([identity])
    while queue:
        state = queue.popleft()
        for g in steps:
            dest = multiply_mod(state,g,p)
            if dest not in numbers:
                numbers[dest] = len(numbers)
                queue.append(dest)
    if len(numbers) != p*(p*p-1):
        raise ArithmeticError("the two clean unipotents did not generate the expected sheets")
    return numbers


def lifted_bank(P,half,modulus,*,matrix):
    if P < 3 or P%2 == 0 or half < 2 or P == 2*half:
        raise ValueError("an odd exterior degree different from the pivot degree is required")
    numbers = sheet_group(modulus) if matrix else {i:i for i in range(modulus)}
    K = len(numbers)
    shifts = {}
    # A clean spanning tree uses the first pivot star and the first negative component.
    # Give the first two clean chords the generators whose actions are audited above.
    chords = [(i,j) for j in list(range(half+1,2*half))+list(range(half))
              for i in range(1,P)]
    if matrix:
        shifts = {edge:generator(k,modulus) for k,edge in enumerate(chords,1)}
    rows = []
    for (state,t) in numbers.items():
        for i in range(P):
            p = 1+i*K+t
            for j in range(2*half):
                if matrix:
                    shift = shifts.get((i,j))
                    u = t if shift is None else numbers[multiply_mod(state,shift,modulus)]
                else:
                    u = (state+i*j)%modulus
                a = 1+P*K+2*(j*K+u)
                b = a+1
                if j >= half:
                    rows.append((-p,a,b))
                elif i == 0:
                    rows.append((p,-a,b))
                elif i%2:
                    rows.append((p,a,b))
                else:
                    rows.append((p,-a,-b))
    return rows,K


def test_cover(P,half,modulus,matrix):
    rows,K = lifted_bank(P,half,modulus,matrix=matrix)
    model = model_from_rows(rows,half)
    clean = nx.Graph()
    for c,local in model.by_component.items():
        kinds = [(a < 0) ^ (b < 0) for _,a,b in local]
        counts = Counter(kinds)
        for (p,_,_),kind in zip(local,kinds,strict=True):
            if len(counts) == 1 or counts[kind] == 1:
                clean.add_edge(c,abs(p))
    assert len(clean) == len(model.interaction) and nx.is_connected(clean)
    center = signed_pair_center(model)
    assert center is not None and not any(center.values())
    old = 0
    for local in model.by_component.values():
        alternative = {abs(v):int(k > 0) for row in local for k,v in enumerate(row)}
        old += min(loss(local,center),loss(local,alternative))
    result = repair_fiber(rows,center,half)
    assert old == half*K*((P-1)//2) and 32*old > 3*len(rows)
    assert result.missing_axes == result.cost == 0
    # The sheet action is transitive over each base vertex. Test girth from one
    # root per base pivot by a breadth-first search with parent edges removed.
    girth = len(model.interaction)+1
    for i in range(P):
        root = 1+i*K
        queue = deque([root])
        depths,parents = {root:0},{root:None}
        while queue:
            v = queue.popleft()
            if 2*depths[v] >= girth:
                continue
            for u in model.interaction[v]:
                if u not in depths:
                    depths[u],parents[u] = depths[v]+1,v
                    queue.append(u)
                elif u != parents[v] and parents[u] != v:
                    girth = min(girth,1+depths[v]+depths[u])
    assert girth >= 6
    return K,len(rows),girth,len(result.axes),old,result.cost


if __name__ == "__main__":
    print("Degree-thirty cyclic pair-linear control",test_cover(17,15,31,False),flush=True)
    print("Two clean matrix generators on a connected cover",test_cover(3,3,11,True),flush=True)
