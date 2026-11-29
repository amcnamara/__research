"""Compute canonical signed tree views, a conditioned same-size reference and physical distances."""

from collections import Counter,defaultdict,deque
from fractions import Fraction as F
from itertools import combinations,product
from math import comb
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score,transformed
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import balanced_fallback
from graphic_row_syndromes_on_signed_pivot_clauses import word_with_parities
from interpolating_a_basis_of_the_original_pivot_parities import form_basis,odd_target
from recovering_signed_five_row_paths import recover_printed_junctions
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


class Views:
    def __init__(self,stars):
        self.stars = stars
        self.sites = defaultdict(list)
        for i,rows in enumerate(stars):
            for j,(_,a,b) in enumerate(rows):
                for k,v in enumerate((a,b)):
                    self.sites[abs(v)].append((i,j,k,v<0))

    def root(self,i,radius):
        seen = set()
        def visit(v):
            if v in seen:
                raise ValueError("root ball is not a tree")
            seen.add(v)
        def site(v,parent,depth):
            visit(abs(v))
            if not depth:
                return ()
            buckets = [[],[]]
            for j,row,slot,sign in self.sites[abs(v)]:
                if j!=parent:
                    buckets[sign^(v<0)].append(star(j,(row,slot),depth-1))
            return tuple(tuple(sorted(x)) for x in buckets)
        def star(i,parent,depth):
            visit(~i)
            if not depth:
                return ()
            rows = self.stars[i]
            bank_gauge = rows[parent[0]][0] if parent is not None else False
            banks = [[],[]]
            mate = ()
            for j,(bank,a,b) in enumerate(rows):
                if parent is not None and parent[0]==j:
                    mate = site((a,b)[1-parent[1]],i,depth-1)
                else:
                    banks[bank^bank_gauge].append(tuple(sorted(site(v,i,depth-1) for v in (a,b))))
            signature = tuple(tuple(sorted(x)) for x in banks)
            if parent is None:
                return tuple(sorted(signature))
            return mate,signature
        result = star(i,None,radius)
        return result,len(seen)


def reshuffle_signs(stars,rng):
    occurrences = defaultdict(list)
    for i,rows in enumerate(stars):
        for j,(_,a,b) in enumerate(rows):
            for k,v in enumerate((a,b),start=1):
                occurrences[abs(v)].append((i,j,k))
    result = [[list(r) for r in rows] for rows in stars]
    for v,slots in occurrences.items():
        assert len(slots)%2==0
        rng.shuffle(slots)
        for h,(i,j,k) in enumerate(slots):
            result[i][j][k] = -v if 2*h<len(slots) else v
    rng.shuffle(result)
    for rows in result:
        rng.shuffle(rows)
        gauge = rng.randrange(2)
        for row in rows:
            row[0] ^= gauge
            if rng.randrange(2):
                row[1],row[2] = row[2],row[1]
    return result


def signed_balls():
    rng = Random(6614624)
    base = [(1,2,3,4),(-1,-2,-3,-4)]
    lift = SocketLift(base,512,4,rng=rng,by_sign=True)
    steps = lift.remove_short_cycles(6,256)
    assert steps is not None
    lift.join_components()
    stars = [[(j==1,s[2*j],s[2*j+1]) for j in range(2)] for _,s in lift.materialize()]
    a,b = Views(stars),Views(reshuffle_signs(stars,rng))
    tests = vertices = 0
    for r in (1,2,3):
        expected,_ = a.root(0,r)
        for encoding in (a,b):
            for i in range(len(stars)):
                view,count = encoding.root(i,r)
                assert view==expected
                tests += 1
                vertices += count
    # Changing one exterior sign breaks the tree identity at an adjacent pivot.
    altered = [[list(row) for row in rows] for rows in b.stars]
    v = abs(altered[0][0][1])
    altered[0][0][1] *= -1
    broken = Views(altered)
    assert any(broken.root(i,2)[0]!=b.root(i,2)[0] for i,_,_,_ in b.sites[v])
    try:
        a.root(0,13)
    except ValueError:
        pass
    else:
        raise AssertionError("a cyclic comparison was inadvertently accepted")
    return len(steps),tests,vertices


def conditioned_layout():
    # Three 1+1 miniature stars. For any clone word a global signed matching puts
    # exactly six false indicators on these twelve ports.
    z,u = F(3,5),F(6,5)
    hist = Counter()
    n = 12
    for hits in combinations(range(n),n//2):
        bits = set(hits)
        cost = sum(all(j in bits for j in range(i,i+4)) for i in range(0,n,4))
        hist[cost] += 1
    raw = sum(w*z**f for f,w in hist.items())/sum(hist.values())
    single = sum(z**int(all(bits))*u**(sum(bits)-2) for bits in product((0,1),repeat=4))/16
    direct = sum(z**sum(all(bits[i:i+4]) for i in range(0,n,4))*u**(sum(bits)-6)
                 for bits in product((0,1),repeat=n))/2**n
    assert single**3==direct and F(comb(n,n//2),2**n)*raw<direct
    return sum(hist.values()),dict(sorted(hist.items())),2**n


def anchor_radius(rows,anchor):
    graph = defaultdict(set)
    for i,row in enumerate(rows):
        for v in row:
            graph[abs(v)].add(~i)
            graph[~i].add(abs(v))
    dist = {anchor:0}
    queue = deque([anchor])
    while queue:
        x = queue.popleft()
        for y in graph[x]:
            if y not in dist:
                dist[y] = dist[x]+1
                queue.append(y)
    assert len(dist)==len(graph)
    return max(dist.values())


def physical():
    rng = Random(3751)
    total = 0
    radii = []
    rows = tuple(balanced_fallback(4))
    for decorated in (False,True):
        anchor,_,blocks = print_native(rows,decorated)
        printed,names = transformed([r for block in blocks for r in block],rng)
        source,dec,mapping = recover_printed_junctions(printed)
        assert dec==decorated
        sites,masks,_,_ = form_basis(source)
        raw = word_with_parities(sites,masks,tuple(map(odd_target,source)))
        assert literal_score(source,raw)==0
        full = _physical_word(printed,source,dec,mapping,raw,0)
        assert set(full)=={abs(v) for r in printed for v in r}
        radius = anchor_radius(printed,abs(names[anchor]))
        assert radius<=6
        radii.append(radius)
        total += len(printed)
    return len(rows),total,radii


if __name__=="__main__":
    print("Short-cycle switches, signed rooted balls and visited vertices",signed_balls())
    print("Fixed false sets, exact loss counts and independent words",conditioned_layout())
    print("Gauged old rows, scored private rows and anchor eccentricities",physical())
