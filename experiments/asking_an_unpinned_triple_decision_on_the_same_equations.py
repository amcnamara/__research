"""Encode external pins as well. No auxiliary pin is given to the decision call."""
from itertools import product
from pinned_one_in_three_on_an_irreducible_cubic_prism import one_in_three
from freezing_six_prism_zeros_by_one_regular_socket_table import compile_rows
from forcing_every_surviving_triple_in_the_twisted_colouring import tests
from passing_three_port_choices_through_mixed_cubic_cuts import graph,cut,solve


def impose(R,P):
    """Give each pin a private three-row gadget with a unique assignment."""
    F = list(R)
    ones = set()
    for x,b in P.items():
        y,c,d = object(),object(),object()
        a,t = (x,y) if b else (y,x)
        if not b:
            ones.add(a)
        F.extend([(a,t,c),(a,t,d),(a,c,d)])
    return F,ones


def unpinned(R,P):
    F,ones = impose(R,P)
    T,up,down = compile_rows(F)
    keep = set(i for row in R for i in row)|set(P)
    return T, lambda J: up(J|ones), lambda A: down(A)&keep


def adapter(decide):
    def pinned(T,P):
        U,_,_ = unpinned(tests(T),P)
        return decide(U)
    return pinned


def check():
    R = [(0,1,2),(0,1,3)]
    checked = 0
    for b in product((None,0,1),repeat=4):
        P = {i:x for i,x in enumerate(b) if x is not None}
        T,up,down = unpinned(R,P)
        assert len(T)==51*(len(R)+3*len(P))
        F,ones = impose(R,P)
        V = tests(T)
        for s in range(16):
            A = {i for i in range(4) if (s>>i)&1}
            truth = all((i in A)==x for i,x in P.items()) and all(len(A&set(J))==1 for J in R)
            assert truth==all(len(set(J)&(A|ones))==1 for J in F)
            if truth:
                assert A==down(up(A)) and all(len(set(J)&up(A))==1 for J in V)
            checked += 1
        if len(P)==1:
            assert cut(graph(T)) is None
    print("requested rows",checked)
    # The small direct decision backend gets only the compiled triples.
    # Recover their positive rows from the tile locations, then search.
    from reading_the_frozen_tiles_without_the_original_triple_order import Fold
    sizes = []
    def decide(U):
        sizes.append(len(U))
        rows = Fold(U).rows
        return one_in_three(rows,{}) is not None
    S = [(x,y,(x+y)%3) for x in range(3) for y in range(3)]
    for P,yes in (({},True),({0:1,3:1},False)):
        J = solve(graph(S),P,[],decision=adapter(decide))
        assert (J is not None)==yes
    print("fully unpinned",len(sizes),min(sizes),max(sizes))


if __name__=="__main__":
    check()
