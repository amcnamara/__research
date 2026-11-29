"""Raw and microscopic graphical repair, including nontrivial permutation transport."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from graphical_repair_of_aligned_nearly_odd_pivot_rows import (
    odd_transport_sets, edge_loss, graphical_print, graphical_word, read_groups, signed_graph_word,
)
from interpolating_a_basis_of_the_original_pivot_parities import bridge_rows
from signed_population_classes_on_robust_row_inputs import loss


def graph_tests():
    rng = Random(677199)
    cases = 0
    for n in range(3,9):
        for _ in range(6):
            pairs = list(combinations(range(1,n+1),2))
            edges = [(*e,rng.randrange(2)) for e in rng.choices(pairs,k=2*n)]
            got,h = signed_graph_word(edges)
            optimum = min(edge_loss(edges,dict(zip(range(1,n+1),bits)))
                          for bits in product((0,1),repeat=n))
            assert edge_loss(edges,got)==h==optimum
            cases += 1 << n
    return cases


def twists(rows,pivots,edges,shift):
    """Twist one edge with a fixed name, an odd three-orbit, or one even orbit."""
    result = list(rows)
    i = len(edges)-1
    for j in range(30):
        if shift=="odd":
            target = (j+1)%3 if j<3 else 3+(j-2)%27
        else:
            target = (j+1)%30 if shift else (0 if j==0 else 1+j%29)
        p,a,b = result[30*i+j]
        result[30*i+j] = (p,a,(1 if b>0 else -1)*(1+30*edges[i][1]+target))
    return result


def bundle_tests():
    rng = Random(94231)
    cases = 0
    for t,d in ((2,2),(3,2),(4,4)):
        raw,pivots,_,edges = bridge_rows(t,d,405+t)
        for shift in (None,False,True,"odd"):
            rows = raw if shift is None else twists(raw,pivots,edges,shift)
            shuffled,gauge = transformed(rows,rng)
            moved = {abs(gauge[p]) for p in pivots}
            parts,neighbors,stars = read_groups(shuffled,moved)
            assert len(parts)==2*t and len(stars)==len(edges)
            anchor = odd_transport_sets(parts,neighbors)
            if shift is True:
                assert anchor is None
                continue
            assert anchor is not None
            assert all(len(o)==(3 if shift=="odd" else 1) for o in anchor.values())
            got,h,bad = graphical_word(shuffled,moved)
            assert set(got)=={abs(v) for row in shuffled for v in row}
            assert h==loss(shuffled,got) and h<=F(bad,4) and 32*h<3*len(rows)
            cases += len(rows)
    return cases


def bridge_repair():
    raw,pivots,_,_ = bridge_rows(48,48,6827)
    shuffled,gauge = transformed(raw,Random(4107))
    moved = {abs(gauge[p]) for p in pivots}
    word,h,bad = graphical_word(shuffled,moved)
    assert h==loss(shuffled,word) and 32*h<3*len(shuffled)
    return len(shuffled),h,bad


def quotient_tests():
    checks = 0
    for k in range(2,6):
        full = (1 << k)-1
        canonical = lambda x:min(x,full^x)
        def perm(x):
            return (x >> 1)|((x&1) << (k-1))
        for label in range(1 << k):
            images = {canonical(perm(x)^label) for x in range(1 << (k-1))}
            assert len(images)==1 << (k-1)
            for x,y in product(range(1 << k),repeat=2):
                can_align = any((perm(x)^y^(b*full))==label for b in (0,1))
                assert can_align==(canonical(perm(x)^label)==canonical(y))
                checks += 1
    return checks


def physical():
    rng = Random(32590)
    raw,pivots,_,edges = bridge_rows(2,2,790)
    raw = twists(raw,pivots,edges,False)
    counts = []
    for decorated in (False,True):
        _,_,blocks = print_native(raw,decorated)
        printed,rename = transformed([e for block in blocks for e in block],rng)
        got,cost,bad = graphical_print(printed,{abs(rename[p]) for p in pivots})
        assert set(got)=={abs(v) for row in printed for v in row}
        assert cost==loss(printed,got) and 32*cost<3*len(raw)
        counts.append((len(printed),cost,bad))
    return counts


if __name__=="__main__":
    print("literal graph word controls",graph_tests())
    print("scrambled aligned and twisted ordinary rows",bundle_tests())
    print("complete five-row bare and decorated words",physical())
    print("quotient label and actual pivot equivalences",quotient_tests())
    print("graph repair on the scrambled bad-basis print",bridge_repair())
