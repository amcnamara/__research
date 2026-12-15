"""Check both capped graphs independently and lift actual impossible-pin pair data."""
from collections import Counter
from itertools import combinations
import networkx as nx
from signed_and_rational_pairs_on_the_same_false_triple import (
    core, table, SIGNED, UPPER, tests, covers)
from testing_unique_matching_extensions_at_girth_eight_and_ten import SOCKETS


def piece(g,S):
    d = len(S[0])//2
    end = 3*d+6
    n = end+13
    ports,rows = [],[]
    for c,t in enumerate((0,1,3)):
        ports.append(end+(-t)%7)
        row = [(j,x,y) for j,(x,y) in enumerate(zip(S[c][::2],S[c][1::2]))]
        row.extend((d+6*c+b-1, end+(b-t)%7, end+6+b) for b in range(1,7))
        assert sorted([ports[-1]]+[x for r in row for x in r])==list(range(n))
        rows.extend(row)
    assert len(rows)==n-1
    G = nx.Graph()
    for i,r in enumerate(rows+[ports],n):
        G.add_edges_from((x,i) for x in r)
    assert len(G)==2*n and all(G.degree(i)==3 for i in G)
    shortest = 2*n
    for x,i in tuple(G.edges()):
        G.remove_edge(x,i)
        assert nx.is_connected(G) and not nx.has_bridges(G)
        if x!=2*n-1 and i!=2*n-1:
            H = nx.restricted_view(G,[2*n-1],[])
            shortest = min(shortest,1+nx.shortest_path_length(H,x,i))
        G.add_edge(x,i)
    assert shortest==nx.girth(G)==g
    slope = [-2]*d+[1]*(end-d)+[0]*7+[-1]*6
    assert not any(slope[x] for x in ports)
    assert all(sum(slope[x] for x in row)==0 for row in rows)
    for pin in (0,1):
        values = [1]*d+[0]*(end-d)+[pin]*7+[1-pin]*6
        assert all(sum(values[x] for x in row)==1 for row in rows)
        assert all(values[x]==pin for x in ports)
        assert (min(2*x+h for x,h in zip(values,slope))>=0)==(pin==0)
    # Product on two pieces. All three port rows and columns vanish,
    # including any chosen port pin on either side.
    perturb = [[a*b for a in slope] for b in slope]
    assert perturb[d][d]==1
    assert all(sum(col[x] for x in r)==0 for col in perturb for r in rows)
    assert all(not any(perturb[j]) for j in ports)
    print("girth",g,"edge tests",G.number_of_edges(),"signed block",n*n)
    return ports,rows,d,end,n


def arrays(R):
    # The order is D,C, then for each x the literals x and 1-x.
    m = len(R)
    assert covers(R)==(6,0,6)
    both = []
    for u,den in ((UPPER,65529),(SIGNED,1)):
        t = table(R,u,den).tolist()
        t = [[int(x) for x in row] for row in t]
        a = [[(m,1)],[]]
        for i in range(m):
            a.extend(([(i,1)],[(m,1),(i,-1)]))
        L = [[sum(t[i][j]*s*v for i,s in left for j,v in right)
              for right in a] for left in a]
        assert all(r[0]==r[i] for i,r in enumerate(L))
        assert L[4]==L[0] and not any(L[5])
        both.append(L)
    P,Z = both
    assert min(min(r) for r in P)==0
    assert all(x or not z for r,s in zip(P,Z) for x,z in zip(r,s))
    return both


def audit(R,both,g,S):
    ports,rows,d,end,n = piece(g,S)
    m = len(R)
    types,actual = [],[]
    for i in range(m):
        types.extend([0]*d+[1]*(end-d)+[2+2*i]*7+[3+2*i]*6)
        actual.extend(tuple(n*i+j for j in r) for r in rows)
    for r,J in enumerate(R):
        actual.append(tuple(n*i+ports[r//(m//3)] for i in J))
    assert len(types)==len(actual)==n*m
    assert set(Counter(j for r in actual for j in r).values())=={3}
    assert len(set(j for r in actual for j in r))==n*m
    many = Counter(types)
    groups = Counter(tuple(types[j] for j in r) for r in actual)
    for L in both:
        assert all(not L[x][y] for r in groups for x,y in combinations(r,2))
        for x,row in enumerate(L):
            assert all(row[i]+row[j]+row[k]==row[x] for i,j,k in groups)
        assert all(L[types[n*i+p]]==L[2+2*i] for p in ports for i in range(m))
        nonzero = sum(a*b for x,a in many.items() for y,b in many.items() if L[x][y])
        print("mass",L[0][0],"positions",len(types),"grouped rows",len(groups),
              "positive" if L[0][0]!=1 else "nonzero",nonzero)


if __name__=='__main__':
    R = tests(core())
    both = arrays(R)
    for g,S in SOCKETS.items():
        audit(R,both,g,S)
