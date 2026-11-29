"""Independent pair prices, literal end-to-end updates and the bounded-degree threshold."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import comb
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_signed_cut_or_clique_forest_on_ordinary_triples import hidden_signs, steiner_tree
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from protected_literal_witness import (
    clause_neighborhoods, conditional_row_bound, deterministic_word, joint_free,
    passing_word, printed_word, protect_and_flip, signed_kernel_word,
)
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from protected_true_literals_on_pair_linear_clauses import (
    THIN, free_probability, mean_loss_bound, pair_envelope, site_credit, verify_certificate,
)


def shape(matrix, right):
    left = len(matrix)
    adjacency = [set() for _ in range(left+right)]
    for i,mask in enumerate(matrix):
        for j in range(right):
            if mask >> j & 1:
                adjacency[i].add(left+j)
                adjacency[left+j].add(i)
    seen = set()
    parts = []
    for start in range(left+right):
        if start in seen:
            continue
        stack, component = [start], {start}
        while stack:
            vertex = stack.pop()
            for other in adjacency[vertex] - component:
                stack.append(other)
                component.add(other)
        seen.update(component)
        l = sum(v<left for v in component)
        edges = sum(len(adjacency[v]) for v in component)//2
        parts.append((l,len(component)-l,edges))
    return tuple(sorted(parts))


@cache
def triangle_integral(a,b):
    """Four times the integral of x^a y^b on 1/2 <= x <= y <= 1."""
    def unit(e):
        return (1-F(1,2**(e+1)))/(e+1)
    return F(4,a+1)*(unit(a+b+1)-unit(b)/2**(a+1))


@cache
def half_price(a, once, untouched):
    return sum((-1)**(u+v) * comb(once,u) * comb(untouched,v) * triangle_integral(2*a,u+2*v)
               for u in range(once+1) for v in range(untouched+1))


def smaller_threshold(matrix, right):
    total = F(0)
    for selected in range(1<<len(matrix)):
        columns = [0]*right
        for i,edges in enumerate(matrix):
            if selected >> i & 1:
                for j in range(right):
                    columns[j] += edges>>j & 1
        if 2 not in columns:
            a = selected.bit_count()
            total += (-1)**a * half_price(a,columns.count(1),columns.count(0))
    return total


def price_by_rows(matrix, right):
    transpose = tuple(sum(((row>>j)&1)<<i for i,row in enumerate(matrix)) for j in range(right))
    return smaller_threshold(matrix,right)+smaller_threshold(transpose,len(matrix))


def independent_pair_table(limit):
    """Grow all adjacency matrices one left node at a time, up to isomorphism."""
    maxima = {}
    total = 0
    for right in range(limit+1):
        representatives = {shape((),right):()}
        choices = [mask for mask in range(1<<right) if mask.bit_count()<=2]
        for left in range(limit+1):
            total += len(representatives)
            next_graphs = {}
            for matrix in representatives.values():
                h = sum(mask.bit_count() for mask in matrix)
                key = (left,right,h)
                maxima[key] = max(maxima.get(key,0),price_by_rows(matrix,right))
                if left == limit:
                    continue
                full = sum(1<<j for j in range(right) if sum((m>>j)&1 for m in matrix)==2)
                for new in choices:
                    if not new & full:
                        candidate = matrix+(new,)
                        next_graphs.setdefault(shape(candidate,right),candidate)
            representatives = next_graphs
    return maxima,total


def conditional_controls():
    rows = ((1,2,3),(-1,4,5),(-2,4,6))
    neighborhoods = clause_neighborhoods(rows)
    sites = tuple(range(1,7))
    conditions = [({},{}),({1:0,4:1},{}),({2:0},{3:0}),({1:1,5:0},{2:0,4:1})]
    # Each bin records the flags of free, initially false sites in one literal row.
    hist = [Counter() for _ in conditions]
    counts = [0]*len(conditions)
    words = scopes = 0
    for bits in product((0,1),repeat=len(sites)):
        initial = dict(zip(sites,bits))
        initially_false = [j for j,r in enumerate(rows) if literal_score((r,),initial)]
        for order in permutations(sites):
            prefix = {v:i for i,v in enumerate(order)}
            actual = protect_and_flip(rows,initial,{v:-i for v,i in prefix.items()})
            final_false = {j for j,r in enumerate(rows) if literal_score((r,),actual)}
            assert final_false.issubset(initially_false)
            for q,(fixed,ranks) in enumerate(conditions):
                if any(initial[v]!=x for v,x in fixed.items()) or any(prefix[v]!=i for v,i in ranks.items()):
                    continue
                counts[q] += 1
                for j in initially_false:
                    mask = tuple(i for i,lit in enumerate(rows[j]) if actual[abs(lit)]!=initial[abs(lit)])
                    assert (not mask)==(j in final_false)
                    hist[q][j,mask] += 1
            words+=1
            scopes+=len(rows)
    for q,(fixed,ranks) in enumerate(conditions):
        for j,r in enumerate(rows):
            total = F(0)
            for (index,mask),n in hist[q].items():
                if j!=index:
                    continue
                weights=[THIN[len(neighborhoods[j][i])] for i in mask]
                total+=n*(1-sum(weights)+sum(a*b for a,b in combinations(weights,2)))
            assert total/counts[q]==conditional_row_bound(r,neighborhoods[j],fixed,ranks)
    assert deterministic_word(rows).failures==0
    return words,scopes,len(conditions)*len(rows)


def compare_mixed_signs(rng):
    total = 0
    table,_ = pair_envelope(4)
    for _ in range(160):
        k,l = (rng.randrange(1,4) for _ in range(2))
        left = [(2*i+1,2*i+2) for i in range(k)]
        names = list(range(1,2*k+2*l+1))
        while True:
            rng.shuffle(names)
            right = list(zip(names[:2*l:2],names[1:2*l:2]))
            if not any(len(set(a)&set(b))==2 for a in left for b in right):
                break
        right = [tuple(v*rng.choice((-1,1)) for v in edge) for edge in right]
        left_sites = {v for pair in left for v in pair}
        h = sum(v in left_sites for pair in right for v in pair)
        value=joint_free((100,101),(left,right),{},{})
        assert value<=table[k,l,h]
        total+=1
    return total


def aligned_charges(rows):
    neighborhoods = clause_neighborhoods(rows)
    counts = Counter(v for row in rows for v in row)
    owner = Counter()
    triangles = set()
    for row,branches in zip(rows,neighborhoods):
        around = [{other for pair in branch for other in pair} for branch in branches]
        for i,j in combinations(range(3),2):
            u,v=abs(row[i]),abs(row[j])
            for w in around[i]&around[j]:
                sites = tuple(sorted((u,v,abs(w))))
                assert sites not in triangles
                triangles.add(sites)
                owner[u]+=1
                owner[v]+=1
    assert all(q<=4*counts[v]*counts[-v] for v,q in owner.items())
    return len(triangles)


def slope_rows(size, degree=8):
    if size<=26 or size%2==0:
        raise ValueError("choose an odd size above 26")
    slopes=[0,1,3,4,9,10,12,13][:degree]
    assert all(a+b!=2*c for a,b in combinations(slopes,2) for c in slopes)
    return tuple((sign*(1+i),sign*(1+size+(i+d)%size),-sign*(1+2*size+(i+2*d)%size))
                 for j,d in enumerate(slopes) for sign in (1 if j<4 else -1,)
                 for i in range(size))


def native_control(rows,rng,attempts=1024):
    outputs=[]
    for decorated in (False,True):
        physical=tuple(r for group in print_native(rows,decorated)[2] for r in group)
        shuffled,_=transformed(physical,rng)
        word,model=printed_word(shuffled,rng,attempts)
        assert literal_score(shuffled,word)==model.failures
        assert 32*model.failures<3*len(rows)
        outputs.append((len(shuffled),model.failures))
    return outputs


def threshold_controls(rng):
    inside,joins=steiner_tree(31,15)
    planted,_=hidden_signs(inside,joins,[rng.randrange(2) for _ in inside])
    physical=[native_control(planted,rng)]
    # Random signs on an exact seven-occurrence projective triple system have many short cycles.
    dense=[(u,v,u^v) for u in range(1,16) for v in range(u+1,16) if v<u^v<16]
    assert len(dense)==35
    charges=0
    for _ in range(128):
        rows=[tuple(v*rng.choice((-1,1)) for v in r) for r in dense]
        charges+=aligned_charges(rows)
        assert mean_loss_bound(rows)<=F(1173771,12544000)*len(rows)
        w=passing_word(rows,rng)
        assert literal_score(rows,w.raw)==w.failures and 32*w.failures<3*len(rows)
    physical.append(native_control(rows,rng))
    exact = (1-free_probability(4))**3/8
    assert exact>F(3,32)+F(1,300)
    for size in (27,53,101):
        rows=slope_rows(size)
        assert literal_score(rows,dict.fromkeys(range(1,3*size+1),1))==0
        for row,branches in zip(rows,clause_neighborhoods(rows)):
            outside=[set(abs(v) for edge in branch for v in edge) for branch in branches]
            assert all(len(b)==4 for b in branches) and len(set.union(*outside))==24
        assert not aligned_charges(rows)
    seven=slope_rows(53,7)
    physical.append(native_control(seven,rng))
    kernel_rows=0
    for decorated in (False,True):
        blocks=print_native(slope_rows(27),decorated)[2]
        printed,_=transformed([r for block in blocks for r in block],rng)
        source,variant,names=recover_printed_junctions(printed)
        raw=signed_kernel_word(source)
        assert raw is not None and literal_score(source,raw)==0
        physical_word=_physical_word(printed,source,variant,names,raw,0)
        assert literal_score(printed,physical_word)==0
        kernel_rows+=len(printed)
    return charges,exact,physical,kernel_rows


def density_controls():
    seven,eight=F(394229,1568000),F(672601,3360000)
    mix=(39*seven+eight)/40
    assert (mix-F(1,4))/8-F(990,2**32)>F(1,65536)
    assert F(2229,12544000)-F(741,2**32)>F(1,8192)
    for minority in (0,1,2):
        for majority in range(8-minority,128):
            assert 3*site_credit(majority,minority)/(majority+minority)>=F(343,1250)
    return mix


def repeated_pair_control(rng):
    def cell(x,y,z,u,v,w):
        return [(u,y,z),(-u,y,z),(x,-y,z),(-x,v,-y),(-x,-v,-y),
                (x,w,-z),(x,-w,-z),(-x,y,-z)]
    small=cell(1,2,3,4,5,6)
    for bits in product((0,1),repeat=6):
        assert literal_score(small,dict(zip(range(1,7),bits)))==1
    cells=31
    no=[row for i in range(cells) for row in
        cell(3*i+1,3*i+2,3*i+3,3*cells+i+1,3*cells+(i-1)%cells+1,4*cells+i+1)]
    counts=Counter(abs(v) for r in no for v in r)
    assert max(counts.values())==6
    for _ in range(128):
        assert literal_score(no,{v:rng.randrange(2) for v in counts})==cells
    yes=[r if any(v>0 for v in r) else tuple(-v for v in r) for r in no]
    # Reversing all-negative rows lets the all-ones word pass while preserving each pair sign.
    assert all(tuple((u<0)^(v<0) for u,v in combinations(a,2))==
               tuple((u<0)^(v<0) for u,v in combinations(b,2)) for a,b in zip(yes,no))
    native=0
    for rows,target in ((yes,0),(no,cells)):
        raw=dict.fromkeys(counts,1)
        assert literal_score(rows,raw)==target
        for decorated in (False,True):
            blocks=print_native(rows,decorated)[2]
            shuffled,renamed=transformed([r for block in blocks for r in block],rng)
            canonical=lift_named_word(rows,raw,decorated)
            word={abs(name):canonical[v]^(name<0) for v,name in renamed.items()}
            assert literal_score(shuffled,word)==target
            native+=len(shuffled)
    return cells,len(no),native


if __name__=='__main__':
    rng=Random(712801)
    print('Finite rational certificate',verify_certificate(),flush=True)
    table,n=pair_envelope(6)
    separate,m=independent_pair_table(6)
    assert n==m and table==separate
    print('Independent adjacency graphs and envelopes',m,len(separate),flush=True)
    print('Local updates, literal scores and exact conditional prices',conditional_controls(),flush=True)
    print('Signed two-root comparisons',compare_mixed_signs(rng),flush=True)
    print('Profile and mixed eighth occurrences',density_controls(),flush=True)
    print('Signed triangles, sharp eighth mean, full prints',threshold_controls(rng),flush=True)
    print('Six-occurrence repeated-pair controls',repeated_pair_control(rng),flush=True)
