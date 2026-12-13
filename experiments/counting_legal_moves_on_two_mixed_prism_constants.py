"""Price only jointly dangerous pairs of moves about the two constants."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from two_constant_words_at_the_signed_prism_marker import (
    ConstantPair, certified_coin, equality, flips)
from check_the_one_sixth_guarded_prism_marker import ok


def minimum_degree_choices(adj):
    """Select a vertex of minimum remaining degree and delete its closed neighborhood."""
    keep = []
    while adj:
        i = min(adj, key=lambda z: (len(adj[z]),z))
        keep.append(i)
        gone = adj[i] | {i}
        for j in gone:
            for u in adj.pop(j)-gone:
                adj[u].remove(j)
    return tuple(keep)


def move_graphs(n, rows):
    """Both sets of legal singleton changes and their joint conflicts."""
    graphs = [{i:set() for i in range(1,n+1)} for _ in range(2)]
    single = [set(),set()]
    for row in rows:
        if len(row)!=3 or len(set(map(abs,row)))!=3 or min(row)>=0 or max(row)<=0:
            raise ValueError("expected a mixed proper triple")
        for b in (0,1):
            names = [abs(x) for x in row if (x>0)==b]
            if len(names)==1:
                single[b].add(names[0])
            else:
                i,j = names
                graphs[b][i].add(j)
                graphs[b][j].add(i)
    return tuple({i:vs-single[b] for i,vs in g.items() if i not in single[b]}
                 for b,g in enumerate(graphs))


def legal(n, rows):
    cubes = []
    vertices = edges = 0
    for graph in move_graphs(n,rows):
        vertices += len(graph)
        edges += sum(map(len,graph.values()))//2
        cubes.append(minimum_degree_choices(graph))
    k = max(map(len,cubes))
    assert vertices >= 2*n-len(rows) and edges <= len(rows)
    assert 2*k*(vertices+2*edges) >= vertices**2
    return tuple(cubes), vertices, edges


class ConflictPair(ConstantPair):
    def __init__(self, rec):
        super().__init__(rec)
        cubes,self.vertices,self.edges = legal(self.g.n,self.g.clauses)
        self.cubes = tuple(max(u,v,key=len) for u,v in zip(cubes,self.cubes,strict=True))
        self.coin = certified_coin(self.g.n,max(map(len,self.cubes)))


def test():
    draws = improved = tagged = 0
    rng = Random(52811)
    for n in range(3,12):
        for rep in range(30):
            rows = []
            for i in range(rng.randrange(2*n+1)):
                a,b,c = rng.sample(range(1,n+1),3)
                s = rng.choice((1,-1))
                rows.append((-s*a,s*b,s*c))
            cubes,U,E = legal(n,rows)
            k = max(map(len,cubes))
            improved += k > max(map(len,flips(n,rows)))
            degree = Counter(abs(x) for c in rows for x in c)
            if max(degree.values(),default=0)<=5:
                assert 36*k>=n
            w = sum(ok(v,rows) for v in product((0,1),repeat=n))
            coin = certified_coin(n,k)
            assert abs(Fraction(w,w+1)-coin.probability())<coin.error
            if len(rows)<2*n:
                assert coin.error<Fraction(1,8)
            for b,S in enumerate(cubes):
                for vals in product((0,1),repeat=len(S)):
                    v = [b]*n
                    for j,t in zip(S,vals,strict=True):
                        v[j-1] ^= t
                    assert ok(v,rows)
                    draws += 1
            tagged += U
    print("small tests, legal moves, subcube words, strict improvements",270,tagged,draws,improved)

    # Simple connected inputs with no fixed maximum degree.
    for n in (9,103,1009):
        f = tuple((1,-a,-a-1) for a in range(2,n))
        f += tuple((-1,a,a+2) for a in range(2,n-1,2))
        A,U,E = legal(n,f)
        k = max(map(len,A))
        assert len(set(frozenset(map(abs,r)) for r in f))==len(f)
        assert len(f)<3*n/2 and k*48 >= n
        print("order, highest degree, surviving vertices, edges, simultaneous", n,len(f),U,E,k)
    # In contrast, a single unblocked flip already improves the constant midpoint.
    for n in (5,9,13):
        f = tuple(equality(list(range(1,n+1))))
        for j in range(len(f)):
            cubes,U,E = legal(n,f[:j]+f[j+1:])
            assert U==1 and E==0 and max(map(len,cubes))==1
    print("single-erasure tests",54)


def bundles():
    from check_both_physical_signs_of_the_guarded_prism_replacement import two_taps
    from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
    from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
    for inv in (False,True):
        prog = two_taps(3,((1,-2,3),),0,inv)[0]
        job,reader,obs,tap = carrier(prog)
        rec = ReceivedJoin(reader,{},obs,tap)
        base = ConstantPair(rec)
        obj = ConflictPair(rec)
        assert obj.coin.error < base.coin.error
        assert obj.coin.error>abs(obj.coin.probability()-Fraction(7,8))
        print("tap, simultaneous, old and new means, new bound, pair",
              inv,tuple(map(len,obj.cubes)),base.coin.probability(),obj.coin.probability(),
              obj.coin.error,obj.draw(Random(95421)))


if __name__=="__main__":
    test()
    bundles()
