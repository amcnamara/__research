"""Unpinned exact-one cover with a constant rigid socket table per input row."""
from itertools import combinations, product
from pinned_one_in_three_on_an_irreducible_cubic_prism import prism, one_in_three
from testing_unique_matching_extensions_at_girth_eight_and_ten import planted_rows, SOCKETS
from passing_three_port_choices_through_mixed_cubic_cuts import cut, graph
from forcing_every_surviving_triple_in_the_twisted_colouring import tests

TILE = planted_rows(SOCKETS[8])


def compile_rows(rows):
    """Only used names, each input row consists of three distinct names."""
    T,H,old,decode = prism(rows)
    m = len(rows)
    assert H==dict.fromkeys(range(15*m,21*m),0)
    U = list(T[:15*m])
    ones = set()
    for block in range(m):
        ones.update(range(len(U),len(U)+10))
        part = [[None]*3 for _ in range(36)]
        for c,L in enumerate(TILE):
            for i,J in enumerate(L):
                for v in J:
                    part[v][c] = 7*m+10*block+i
            for j in range(6):
                part[10+6*c+j][c] = T[15*m+6*block+j][c]
        U.extend(map(tuple,part))
    assert len(U)==51*m and len(set(U))==len(U)
    return U,lambda A: old(A)|ones,decode


def check_core():
    import networkx as nx
    from testing_unique_matching_extensions_at_girth_eight_and_ten import graph as adj, covers
    from a_false_colour_with_nonnegative_symmetric_pairs import cuts
    for goal,S in SOCKETS.items():
        L = planted_rows(S)
        d = len(L[0])
        n = 3*d+6
        assert covers(sum(L,[]),n)==1
        assert nx.is_connected(nx.Graph({i:J for i,J in enumerate(adj(n,L[0]+L[1]))}))
        G = nx.Graph({i:J for i,J in enumerate(adj(n,sum(L,[])))})
        for i in range(d,d+18):
            a,b = G.neighbors(i)
            assert not G.has_edge(a,b)
            G.remove_node(i)
            G.add_edge(a,b)
        assert cuts(G)==(len(G),len(G),0)
        print("rigid",goal,len(G),len(G.edges))


def check():
    import networkx as nx
    from a_false_colour_with_nonnegative_symmetric_pairs import graphs
    check_core()
    families = [list(J) for i in range(1,5) for J in combinations(combinations(range(4),3),i)]
    families.extend([[(0,1,2),(3,4,5)],[(0,1,2)]*5,
                     [(0,2*i+1,2*i+2) for i in range(12)]])
    runs = hits = 0
    for R in families:
        U,up,down = compile_rows(R)
        V = tests(U)
        assert cut(graph(U)) is None and nx.is_connected(graphs(U)[1])
        assert len({tuple(sorted(p)) for J in V for p in combinations(J,2)})==3*len(V)
        names = sorted(set().union(*map(set,R)))
        if len(names)>7:
            assert down(up({0}))=={0}
            assert all(len(up({0}) & set(J))==1 for J in V)
            continue
        first = {v:3*i+j for i,J in reversed(list(enumerate(R))) for j,v in enumerate(J)}
        for values in product((None,0,1),repeat=len(names)):
            P = {i:v for i,v in zip(names,values) if v is not None}
            W = one_in_three(R,P)
            A = one_in_three(V,{first[i]:v for i,v in P.items()})
            assert (A is None)==(W is None)
            if W is not None:
                assert A==up(down(A)) and all(len(up(W) & set(J))==1 for J in V)
                hits += 1
            runs += 1
    print("rows",len(families),runs,hits)


if __name__=="__main__":
    check()
