"""Check the signed mod-four acquisition estimate and actual opposite-bank supports."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial, prod

import networkx as nx

from check_pivots_from_received_row_parities import faces, labelled, signed_rhs
from conditional_implication_moments import solve_gf2
from grouped_tree_selection import rank
from quadratic_horn_weights_on_signed_pivot_clauses import row_slack


def colored_pools():
    # Two copies of a three-port base layout, each block repeated three times.
    # Both signs have three positions per type, with different color histograms.
    multisets = ((0,1,3),(0,0,2),(0,1,2))
    placements = [sorted(set(permutations(x))) for x in multisets]
    signed = ((1,-1,1),(-1,1,-1))
    histograms = []
    for signs in signed:
        histogram = Counter()
        for columns in product(*placements):
            sums = tuple(sum(s*column[j] for s,column in zip(signs,columns))%4 for j in range(3))
            histogram[sums] += 1
        histograms.append(histogram)
    # Independently count coefficients by choosing one color of each type per row.
    for signs,expected in zip(signed,histograms):
        states = {(multisets,()):1}
        for _ in range(3):
            updated = Counter()
            for (available,syndrome),weight in states.items():
                for cols in product(*(set(pool) for pool in available)):
                    rest = [list(pool) for pool in available]
                    for pool,col in zip(rest,cols):
                        pool.remove(col)
                    value = sum(s*c for s,c in zip(signs,cols))%4
                    updated[tuple(map(tuple,rest)),syndrome+(value,)] += weight
            states = updated
        assert {pattern:n for (_,pattern),n in states.items()} == expected
    total = prod(sum(h.values()) for h in histograms)
    assert total == 6**4 * 3**2
    return total,tuple(map(len,histograms))


def local_counts():
    count = 0
    for width in (1,2,3,4):
        ts = [F(j+1,9) for j in range(width)]
        full = prod(1+3*t for t in ts)
        for signs in product((-1,1),repeat=width):
            profile = Counter()
            for word in product(range(4),repeat=width):
                total = sum(s*b for s,b in zip(signs,word))%4
                profile[total] += prod(t if b else 1 for t,b in zip(ts,word))
            assert sum(profile.values()) == full
            assert profile[0] <= full - 3*sum(ts)
            assert all(profile[v] <= full-1 for v in (1,2,3))
            count += 1
    # The aggregate product bound works for simultaneous errors of different signs.
    D = 3571320
    assert sum(F(7**j,factorial(j)) for j in range(25)) > 1080
    assert sum(F(16**j,factorial(j)) for j in range(30)) > D
    first = -F(D,60)+15+10*16+5*2
    second = 9+4*16+5*2+F(D,2)*(1+7)
    constant = (1999*first+second)/2000
    sparsity = (1999*11+5-F(D,2))/2000
    assert constant < -F(D,100) and sparsity < -10
    return count,constant,sparsity


def opposite_bank_support():
    all_faces = faces()
    contacts = 0
    for missing,u in product(range(1,6),range(3)):
        left,right = (all_faces[missing,u,f] for f in (1,2))
        names = {a for a,_ in left}
        assert names == {a for a,_ in right}
        for a in names:
            assert any(i == a and j != a for i,j in left)
            assert any(i == a and j != a for i,j in right)
            contacts += 1
    left,right = (all_faces[1,0,f] for f in (1,2))
    a = min(i for i,_ in left)
    triangles = []
    for table in (left,right):
        neighbors = sorted(v for u,v in table if u == a)
        b,c = next((j,k) for j,k in combinations(neighbors,2) if (j,k) in table)
        triangles.append(((a,b),(b,c),(c,a)))
    stars = []
    for (a,b),(c,d) in product(*triangles):
        for i,j,k,l in permutations(range(5),4):
            stars.append(((0,a,b,left[a,b][0],i,j),(1,c,d,right[c,d][0],k,l)))
    rows,_ = labelled(stars)
    graph = nx.Graph()
    graph.add_edges_from((abs(a),abs(b)) for _,a,b in rows)
    components = list(nx.connected_components(graph))
    pos = {v:i for i,v in enumerate(sorted(graph))}
    equations = []
    for left,right in zip(rows[::2],rows[1::2]):
        mask = sum(1 << pos[abs(v)] for v in left[1:]+right[1:])
        equations.append((mask,signed_rhs(left)^signed_rhs(right)))
    assert rank(m for m,_ in equations) == len(pos)-len(components)
    assert solve_gf2(equations) is None
    assert all(any(abs(a[1]) in c and abs(b[1]) in c for a,b in zip(rows[::2],rows[1::2]))
               for c in components)
    return contacts,len(rows),len(pos),len(components)


def low_degree_control():
    # Actual 15+15 stars in two sheets of a whole-star complementary pair.
    # One legal same-signed switch joins the sheets at an unchanged slot.
    rows = []
    graph = nx.Graph()
    ext = {1+2*i+j:(1 if i == 0 else 3 if i == 1 else 0) if j == 0 else 0
           for i,j in product(range(60),range(2))}
    for block,sheet in product(range(2),repeat=2):
        p = 121+2*block+sheet
        signed_sum = 0
        for j in range(30):
            pair = []
            for k in (2*j,2*j+1):
                copy = sheet ^ int(block == 0 and k == 2)
                v = 1+2*k+copy
                lit = v if block == 0 else -v
                signed_sum += ext[v]*(1 if lit>0 else -1)
                graph.add_edge(p,v)
                pair.append(lit)
            rows.append((p if j<15 else -p,*pair))
        assert signed_sum % 4 == 0
    counts = Counter(v for row in rows for v in row)
    assert nx.is_connected(graph) and all(counts[v]==counts[-v] for v in counts)
    assert sum(ext[1+2*i]!=ext[2+2*i] for i in range(60)) == 2
    for u,v,w in product(range(3),repeat=3):
        if row_slack(u+v+w)==0:
            assert (u+v+w-3)%4 == 3
    return len(rows),2


if __name__ == "__main__":
    print("Signed multicolor placements and exact coefficient supports",colored_pools(),flush=True)
    print("Uniform local majorants and the two exponent coefficients",local_counts(),flush=True)
    print("Opposite-bank contacts and one complete indexed signed face",opposite_bank_support(),flush=True)
    print("Connected two-sheet control with a noncoherent exact mod-four sum",low_degree_control(),flush=True)
