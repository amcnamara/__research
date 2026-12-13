"""Read the old root comparison through an inactive passive-center event."""
from fractions import Fraction as F

import networkx as nx

from check_vacancy_ratios_at_four_prism_orbits import paths
from one_open_triangle_at_the_degree_six_prism_marker import (
    Comparison, Split, estimate as earlier, vacancy_probe)


def contacts(g,v,*,leaves=6,repeats=5,tail=4):
    """Every leaf meets the center twice and has a separate length-two orbit."""
    if (g.is_directed() or v not in g or nx.number_of_selfloops(g)
        or not nx.is_connected(g) or any(g.degree[i]<2 or len(g[i])>6 for i in g)
        or not 1<=leaves<=6 or not 1<=repeats<=5 or tail<2):
        raise ValueError("expected connected signal, orbit lengths >=2 and degree <=6")
    star = nx.MultiGraph([(0,i) for i in range(1,leaves+1) for _ in range(2)])
    signal = nx.MultiGraph(g)
    root = list(signal).index(v)
    allgraphs = nx.disjoint_union_all([star]+[signal]*repeats)
    ids = [0]+[1+leaves+i*len(g)+root for i in range(repeats)]
    return paths(allgraphs,(ids,(),()),free_tail=tail)


def signed(h,inverted=False):
    # First fixed flag after the exceptional triangle. Read NOT joint vacancy.
    rows = list(vacancy_probe(h).rows)
    a = 9*(h.n+3)+1
    j = rows.index((a,a+1,a+2))
    rows[0],rows[j] = rows[j],rows[0]
    return Split(rows,inverted=inverted,by_color=True)


class Passive(Comparison):
    def triangles(self):
        return super().triangles()+13

    def program(self,inverted):
        h = contacts(*self.signal(),repeats=self.repeats,tail=self.tail)
        assert h.n==3*self.triangles()
        return signed(h,inverted).program


def estimate(g,eps,delta,ask):
    """Count via the quarter-error physical XOR sampler on the mixed marker.

    Supply ask=physical(draw,...) from one_open_triangle_at_the_degree_six_prism_marker
    for original, uncompressed input. The old bisection consumes just a comparison.
    """
    def compare(plan,trials):
        assert (plan.repeats,plan.tail)==(5,4)
        job = Passive(plan.base,5,4)
        n = (trials+8)//9  # margin .015, versus .005 for the previous schedule
        hits = ask(job,n)
        if not 0<=hits<=n:
            raise ValueError("invalid number of XOR ones")
        return trials if 25*hits>=13*n else 0
    return earlier(g,eps,delta,compare,error=F(1,4))
