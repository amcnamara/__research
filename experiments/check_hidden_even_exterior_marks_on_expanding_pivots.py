"""Print hidden spanning marks at full star width and compare their complete verifier words."""

from collections import Counter,defaultdict
from fractions import Fraction as F
from math import comb
from random import Random

from check_reading_two_edge_cuts_for_a_near_odd_pivot_word import residual_packing
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score,transformed
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE,log_bounds
from hidden_even_exterior_marks_on_expanding_pivots import construct,construct_printed,star_matrix
from interpolating_a_basis_of_the_original_pivot_parities import odd_target
from shared_quantum_phases import homogeneous_kernel


def fixture(rng):
    # Each star takes sixty distinct exteriors. In 80 of the stars there is one
    # marked end in each of two different rows, equally often in each bank.
    ordinary,mixed,total,degree = 373,80,500,80
    sites = [list(range(60)) for _ in range(total)]
    groups = defaultdict(list)
    cursors = [0,ordinary//2]
    for i,star in enumerate(sites):
        selected = {30*(i%2),30*(i%2)+2} if i<mixed else set()
        for j in range(60):
            bank = j//30
            if j in selected:
                star[j] = ordinary+1+j%30//2
            else:
                star[j] = 1+cursors[bank]%ordinary
                cursors[bank] += 1
                groups[i<mixed,bank].append((i,j))
        assert len(set(star))==60
    used = [set(s) for s in sites]
    switches = 0
    for ports in groups.values():
        for _ in range(12*len(ports)):
            (i,j),(k,l) = rng.sample(ports,2)
            x,y = sites[i][j],sites[k][l]
            if i==k or y in used[i] or x in used[k]:
                continue
            used[i].remove(x)
            used[i].add(y)
            used[k].remove(y)
            used[k].add(x)
            sites[i][j],sites[k][l] = y,x
            switches += 1
    banks = Counter((v,j//30) for s in sites for j,v in enumerate(s))
    assert set(banks.values())=={degree//2}
    assert all(len(s)==60 for s in used)
    return sites,mixed,ordinary,switches


def euler_signs(sites):
    # On active rows direct each Euler tour. On inactive rows alternate a common
    # sign along each even tour. Every site balances both signs in both banks.
    signs = {}
    components = []
    for bank in (0,1):
        adj = defaultdict(list)
        for i,s in enumerate(sites):
            for h in range(15*bank,15*(bank+1)):
                a,b = s[2*h:2*h+2]
                edge = 30*i+h
                adj[a].append((edge,b))
                adj[b].append((edge,a))
        used = set()
        for root in list(adj):
            if not adj[root]:
                continue
            stack = [(root,None)]
            tour = []
            while stack:
                v,_ = stack[-1]
                while adj[v] and adj[v][-1][0] in used:
                    adj[v].pop()
                if adj[v]:
                    edge,w = adj[v].pop()
                    used.add(edge)
                    stack.append((w,edge))
                else:
                    w,edge = stack.pop()
                    if edge is not None:
                        tour.append((edge,w))
            if not tour:
                continue
            assert len(tour)%2==0
            components.append(len(tour))
            for j,(edge,dest) in enumerate(tour):
                i,h = divmod(edge,30)
                a,b = sites[i][2*h:2*h+2]
                signs[edge] = (a==dest,b==dest) if bank==0 else (j%2,j%2)
    return signs,components


def noisy_rows(sites,mixed,ordinary,rng):
    signs,tours = euler_signs(sites)
    occurrences = defaultdict(lambda:([],[]))
    rows = []
    all_signed = Counter()
    first_pivot = 1+max(v for s in sites for v in s)
    for i,s in enumerate(sites):
        for h in range(30):
            p = first_pivot+i
            a,b = s[2*h:2*h+2]
            na,nb = signs[30*i+h]
            row = (-p if h>=15 else p,-a if na else a,-b if nb else b)
            assert not odd_target(row)
            rows.append(list(row))
            for col,v in enumerate(row[1:],1):
                all_signed[abs(v),h>=15,v<0] += 1
                if abs(v)>ordinary and h>=15:
                    occurrences[abs(v)][v<0].append((len(rows)-1,col))
    assert set(all_signed.values())=={20}
    pairs = []
    for plus,minus in occurrences.values():
        rng.shuffle(minus)
        for (a,i),(b,j) in zip(plus,minus,strict=True):
            assert a!=b and a//30<mixed and b//30<mixed
            pairs.append((a,b))
            if rng.randrange(3)==0:
                rows[a][i] *= -1
                rows[b][j] *= -1
    even = [row for row in rows if odd_target(row)]
    final = Counter(v for row in rows for v in row[1:])
    assert all(final[v]==final[-v]==40 for v in final)
    assert all(r[0]<0 for r in even)
    return tuple(map(tuple,rows)),pairs,len(even),tours


def cut_resistance(sites,mixed,ordinary):
    # A pure parity image of distance at least three certifies that no cut of
    # size two divides the ordinary sites. Compute all its single-check syndromes.
    checks = [sum(1<<(v-1) for v in s) for s in sites[mixed:]]
    pure = homogeneous_kernel(ordinary,checks)
    assert len(pure)==1 and pure[0]==(1<<ordinary)-1
    columns = [sum(((m>>i)&1)<<r for r,m in enumerate(checks)) for i in range(ordinary)]
    dual = homogeneous_kernel(len(checks),columns)
    syndrome = [sum(((w>>i)&1)<<j for j,w in enumerate(dual)) for i in range(len(checks))]
    assert 0 not in syndrome and len(set(syndrome))==len(checks)
    return len(checks),len(dual)


def print_test():
    rng = Random(367531)
    sites,mixed,ordinary,switches = fixture(rng)
    count,dual = cut_resistance(sites,mixed,ordinary)
    rows,pairs,exceptions,tours = noisy_rows(sites,mixed,ordinary,rng)
    grouped = {abs(rows[30*i][0]):rows[30*i:30*(i+1)] for i in range(len(sites))}
    names,masks = star_matrix(grouped)
    basis = homogeneous_kernel(len(names),masks.values())
    marker = sum(1<<j for j,v in enumerate(names) if ordinary<v<=ordinary+2)
    assert len(basis)==2 and all((m&marker).bit_count() in (0,2) for m in masks.values())
    assert sum(bool(m&marker) for m in masks.values())==mixed
    rank,singles = residual_packing(rows,pairs)
    raw,erased,score = construct(rows)
    assert len(erased)==mixed and score==literal_score(rows,raw)<3*len(rows)/32
    scores = []
    printed_count = 0
    for decorated in (False,True):
        _,_,blocks = print_native(rows,decorated)
        print_rows = [r for block in blocks for r in block]
        del blocks
        hidden,_ = transformed(print_rows,rng)
        del print_rows
        full,n,missed = construct_printed(hidden)
        assert n==mixed and literal_score(hidden,full)==missed<=15*mixed
        assert len(full)==len({abs(v) for r in hidden for v in r})
        scores.append(missed)
        printed_count += len(hidden)
        del full,hidden
    return (switches,count,dual,len(rows),tours,len(pairs),exceptions,rank,singles,score,
            scores,printed_count)


def constants():
    d1 = 4*(DEGREE//32)
    rho = F(60*d1,58*DEGREE+2*d1)
    assert F(1,8)<rho<F(3,16)
    assert rho/60-F(2,DEGREE)>F(1,500)
    p,h = F(1,2**44),F(1,2**59)
    assert 2*p*rho/60<F(1,2**51)
    assert p/500-h*(1+59*log_bounds(F(2))[1])>20*h
    # Around small sets the union probability is bounded by
    # [(e/y) e**(.501*d) (30.06*y)**(.499*d)]**k.
    # At y=1/200 this bracket is strictly below 1/2; it decreases thereafter.
    d = DEGREE-d1
    rate = log_bounds(F(200))[1]+1+d*(F(501,1000)+F(499,1000)*log_bounds(F(3006,20000))[1])
    assert rate < -d/3 and d//10000>2
    # With y>=1/200 a pure star is odd with probability >1/5.
    assert (1-F(99,100)**60)/2>F(1,5)
    assert 60*F(1,10000)/2<F(1,10)
    return d,d1,float(rho),float(rho/60-F(2,DEGREE))


if __name__=="__main__":
    print("Pure and mixed ordinary degrees, touched star fraction and toggle rank floor",constants())
    print("Switches, pure syndromes, dual dimension, rows, tours, pairs, exceptions, toggle rank,"
          " single syndromes, three losses, microscopic rows",print_test())
