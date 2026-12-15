"""Linear size, unique-extension encoding into a pinned cubic tripartite core."""
from collections import defaultdict
from itertools import product


def prism(rows, pins=None):
    """Return triples, pins and the exact forward and reverse assignment maps.

    Each row has three distinct positions.
    Isolated variables must be handled by the caller.
    """
    if not rows or not all(len(r)==len(set(r))==3 for r in rows):
        raise ValueError("supply nonempty ternary rows")
    m = len(rows)
    h = 3*m
    occ = defaultdict(list)
    for i,row in enumerate(rows):
        for j,x in enumerate(row):
            occ[x].append(3*i+j)
    if pins is None:
        pins = {}
    if not set(pins)<=set(occ):
        raise ValueError("pin outside rows")
    # y_i and z_i occupy the two ends of rung i. In colour c an edge
    # joins y_i to z_(i+shift[c]). The fresh row is at that edge.
    N = 2*h
    shift = (0,1,-1)
    Y = lambda j: 3*h+j
    Z = lambda j: 3*h+N+j
    T = [[None]*3 for _ in range(7*h)]
    pin = {Z(j):0 for j in range(N)}
    for j in range(N):
        for c,t in enumerate(shift):
            T[Y(j)][c] = T[Z((j+t)%N)][c] = m+j
    names = {}
    owner = {}
    start = 0
    for x,ids in occ.items():
        names[x] = ids[0]
        if x in pins:
            pin[names[x]] = int(pins[x])
        for r,i in enumerate(ids):
            owner[i] = start+r
            for c in range(3):
                a = (c+1)%3
                b = (c+2)%3
                T[c*h+i][c] = i//3
                T[c*h+i][a] = m+start+r
                T[c*h+i][b] = m+h+start+(r+(c==0))%len(ids)
        start += len(ids)

    def encode(P):
        return {j for x,idx in occ.items() for i in idx
                for j in ((i,h+i,2*h+i) if x in P else (Y(owner[i]),Y(owner[i]+h)))}

    def decode(U):
        return {x for x,k in names.items() if k in U}
    return list(map(tuple,T)),pin,encode,decode

def one_in_three(rows, pins):
    """Finite check backend. DPLL on pinned residuals. Exponential in general."""
    P = dict(pins)
    def solve(U,V):
        while True:
            next_rows = []
            progress = False
            for row in U:
                want = 1-sum(V.get(i,0) for i in row)
                free = [i for i in row if i not in V]
                if want<0 or want>len(free):
                    return None
                if not free:
                    continue
                if want==0 or want==len(free):
                    V.update((i,want) for i in free)
                    progress = True
                else:
                    next_rows.append(free)
            if not next_rows:
                return {i for i,b in V.items() if b}
            U = next_rows
            if not progress:
                break
        for v in min(U,key=len):
            W = solve(U,{**V,v:1})
            if W is not None:
                return W
        return None
    return solve(rows,P)


def decide_by_enumeration(T,pins):
    from forcing_every_surviving_triple_in_the_twisted_colouring import tests
    return one_in_three(tests(T),pins) is not None


def self_reduce(T,pins,decision):
    """Query the original triple list, retaining all rows and old pins."""
    W = dict(pins)
    if not decision(T,W):
        return
    for i in range(len(T)):
        if i not in W:
            W[i] = int(decision(T,{**W,i:1}))
    selected = {x for x,b in W.items() if b}
    assert 3*len(selected)==len(T)
    assert all(len({T[i][c] for i in selected})==len(selected) for c in range(3))
    return selected


def check():
    from a_false_colour_with_nonnegative_symmetric_pairs import cuts,graphs
    from forcing_every_surviving_triple_in_the_twisted_colouring import tests
    from itertools import combinations
    from networkx import is_connected
    runs = 0
    for r in range(1,5):
        for rows in combinations(list(combinations(range(4),3)),r):
            names = sorted(set().union(*map(set,rows)))
            U,_,_,_ = prism(rows)
            V = tests(U)
            assert cuts(graphs(U)[2])==(2*len(U),2*len(U),0)
            assert is_connected(graphs(U)[0])
            for values in product((None,0,1),repeat=len(names)):
                P = {i:v for i,v in zip(names,values) if v is not None}
                T,A,up,down = prism(rows,P)
                assert T==U
                witness = one_in_three(V,A)
                check = one_in_three(rows,P)
                assert (witness is None)==(check is None)
                if witness is not None:
                    assert up(down(witness))==witness
                    assert all((x in up(check))==b for x,b in A.items())
                    assert all(len(up(check).intersection(J))==1 for J in V)
                if not P:
                    J = self_reduce(T,A,decide_by_enumeration)
                    assert (J is None)==(witness is None)
                runs += 1
    print("prism pin patterns",runs)


if __name__=="__main__":
    check()
