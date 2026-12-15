"""Transfer the actual 39-site coherent false pin through a cut-free pinned prism."""
from itertools import combinations
from signed_and_rational_pairs_on_the_same_false_triple import core, table, UPPER, SIGNED, conditionals
from forcing_every_surviving_triple_in_the_twisted_colouring import tests
from pinned_one_in_three_on_an_irreducible_cubic_prism import prism
from passing_three_port_choices_through_mixed_cubic_cuts import graph, cut


def check(encode=None):
    R = tests(core())
    n = len(R)
    M,Z = table(R,UPPER,65529),table(R,SIGNED,1)
    conditionals(R,M)
    if encode is None:
        T,F,up,_ = prism(R,{1:1})
        assert cut(graph(T)) is None
    else:
        T,up,_ = encode(R,{1:1})
        F = {}
    V = tests(T)
    N = len(T)
    y = up(set())
    forms = [None]*N
    for j in range(n):
        for i in up({j})^y:
            assert forms[i] is None
            forms[i] = ((n,1),(j,-1)) if i in y else ((j,1),)
    for i in range(N):
        if forms[i] is None:
            forms[i] = ((n,1),) if i in y else ()
    forms.append(((n,1),))
    basis = list(dict.fromkeys(forms))
    idx = {b:i for i,b in enumerate(basis)}
    types = [idx[b] for b in forms]
    rows = {tuple(types[i] for i in J) for J in V}
    mass = types[N]

    def image(D):
        D = [list(map(int,row)) for row in D.tolist()]
        A = [[sum(s*t*D[i][j] for i,s in a for j,t in b) for b in basis] for a in basis]
        for i,a in enumerate(A):
            assert a[i]==a[mass]
            assert all(sum(a[j] for j in J)==a[mass] for J in rows)
            assert all(a[types[j]]==a[mass]*b for j,b in F.items())
        assert all(A[i][j]==0 for J in rows for i,j in combinations(J,2))
        return A

    A,B = image(M),image(Z)
    assert all(x>=0 and (x or not z) for a,b in zip(A,B) for x,z in zip(a,b))
    pos = [x for x in set(types[:-1]) if A[x][mass]]
    # A positive literal inside each positive event carries its conditional
    # integer vector. Test both zeros and full conditional masses.
    for x in pos:
        assert any(A[j][mass] and A[j][x]==A[j][mass] and
                   all(0<=a-b<=A[x][mass]-A[j][mass] for a,b in zip(A[x],A[j]))
                   for j in (idx[((v,1),)] for v in range(n)))
    print("prism" if encode is None else "unpinned",n,N,len(F),len(rows),len(pos),sum(i in pos for i in types[:-1]),
          A[mass][mass],B[mass][mass])


if __name__=="__main__":
    check()
