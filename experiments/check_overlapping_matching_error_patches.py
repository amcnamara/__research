"""Literal signed controls for local matching consensus and a boundary-free grid decoder."""

from itertools import combinations
from random import Random

from affine_product_side_search import solve_rows
from check_parity_scores_at_five_row_junctions import realize_source_word
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from decoding_matching_parity_errors import projected_equations
from girth_in_the_truth_heat_bath_barrier import incidence_girth
from near_parity_signs_for_blind_row_bases import cyclic_latin_scopes, sign_from_matching
from odd_bases_on_signed_source_clauses import odd_equation
from overlapping_matching_error_patches import PatchParity, indices


def direct_patterns(instance):
    """Enumerate actual local assignments in Gray order independently of dual checks."""
    word = sum(b<<i for i,b in enumerate(instance.rhs))
    patterns = {}
    site_stars = [instance.stars[v] for v in instance.names]
    for j in range(1<<len(site_stars)):
        if all(not(m&(m-1)) for star in site_stars if (m:=star&word)):
            patterns[word] = patterns.get(word,0)+1
        if j+1 < 1<<len(site_stars):
            toggle = ((j+1) & (-j-1)).bit_length()-1
            word ^= site_stars[toggle]
    return patterns


def affine_versus_exact():
    rows = [cyclic_latin_scopes(6)[i] for i in
            (0,2,4,5,6,8,11,12,13,15,16,20,23,24,25,27,29,30,31)]
    rng = Random(37091)
    native = 0
    for mask in (0,rng.getrandbits(18)):
        literal = sign_from_matching(rows,{12,13},rng)
        signed = tuple(tuple(-v if mask>>(abs(v)-1)&1 else v for v in row) for row in literal)
        rhs = [odd_equation(row)[1] for row in signed]
        i = PatchParity(rows,rhs)
        actual = direct_patterns(i)
        assert len(actual)==29 and sum(actual.values())==232
        known = sum(1<<j for j in range(19) if len({(e>>j)&1 for e in actual})==1)
        assert known==1 and all(not(e&1) for e in actual)
        assert i.consensus((1<<19)-1)==(1,0)
        for degree,rank in ((2,68),(3,745)):
            assert projected_equations(rows,rhs,degree)==((),rank)
        assert loss(literal_masks(signed),mask)==0
        native += sum(realize_source_word(signed,mask,d) for d in (False,True))
    return len(actual),sum(actual.values()),native


def independent_row_control():
    # Each clause is a vertex of this connected cubic graph, each site an edge.
    duads = tuple(combinations(range(6),2))
    triples = [t for t in combinations(duads,3) if len(set().union(*t))==6]
    rows = [[] for _ in range(30)]
    site = 0
    for j, triple in enumerate(triples,len(duads)):
        for duad in triple:
            site += 1
            rows[j].append(site)
            rows[duads.index(duad)].append(site)
    rng = Random(30619)
    signed = sign_from_matching(rows,{2,5},rng)
    switch = rng.getrandbits(45)
    signed = tuple(tuple(-v if switch>>(abs(v)-1)&1 else v for v in row) for row in signed)
    instance = PatchParity(rows,[odd_equation(row)[1] for row in signed])
    assert incidence_girth(45,rows)==16 and instance.rank==29
    patches = witnesses = 0
    for part in instance.patch_candidates(5):
        take = tuple(indices(part))
        assert instance.consensus(part)==(0,0)
        patches += 1
        for defect in (-1,*take):
            right = [instance.rhs[j]^(j==defect) for j in take]
            x, _ = solve_rows(zip((instance.rows[j] for j in take),right),45)
            assert all(((instance.rows[j]&x).bit_count()%2)==v for j,v in zip(take,right))
            witnesses += 1
    result = instance.decode(5)
    assert not result.words and result.known==0 and result.tests==patches
    return patches,witnesses


def grid(side, rng):
    """Each neighbor identifies two distinct sites. Relabel and shuffle the finished source."""
    directions = ((1,0),(0,1),(-1,0),(0,-1))
    labels = {}

    def name(x,y,color,index):
        key = (x,y,color,index)
        if color<2 and index<4:
            dx,dy = directions[index]
            neighbor = (x+dx,y+dy)
            if all(0<=c<side for c in neighbor):
                key = ("edge",color,*sorted(((x,y),neighbor)))
        return labels.setdefault(key,len(labels)+1)

    scopes = []
    defects = set()
    for x in range(side):
        for y in range(side):
            hidden = rng.randrange(3)>0
            for i in range(5):
                for j in range(5):
                    if i==j and i<4:
                        continue
                    if hidden and (i,j)==(0,1):
                        defects.add(len(scopes))
                    scopes.append((name(x,y,0,i),name(x,y,1,j),name(x,y,2,(i+j)%5)))
    assert len({v for j in defects for v in scopes[j]})==3*len(defects)
    n = len(labels)
    plant = rng.getrandbits(n)
    signed = sign_from_matching(scopes,defects,rng)
    switched = [tuple(-v if plant>>(abs(v)-1)&1 else v for v in row) for row in signed]
    names = rng.sample(range(1,n+1),n)
    order = rng.sample(range(len(scopes)),len(scopes))
    printed = [tuple((1 if v>0 else -1)*names[abs(v)-1] for v in rng.sample(switched[j],3))
               for j in order]
    actual_plant = sum(1<<(names[i]-1) for i in range(n) if plant>>i&1)
    return printed, sum(1<<i for i,j in enumerate(order) if j in defects), actual_plant


def grid_controls():
    rng = Random(82017)
    counts = []
    for side in (2,3,5):
        signed, marked, plant = grid(side,rng)
        scopes = [tuple(map(abs,row)) for row in signed]
        rhs = [odd_equation(row)[1] for row in signed]
        instance = PatchParity(scopes,rhs)
        pairs = [tuple(sorted(p)) for row in scopes for p in combinations(row,2)]
        assert len(pairs)==len(set(pairs)) and instance.rank == len(instance.names)-2
        result = instance.decode(21)
        assert result.errors==marked and len(result.words)==4 and plant in result.words
        assert result.tests<=3*side**2
        costs = sorted(loss(literal_masks(signed),w) for w in result.words)
        assert costs[0]==0 and sum(costs)==marked.bit_count() and 32*costs[-1]<3*len(scopes)
        native = sum(realize_source_word(signed,w,d) for w in result.words for d in (False,True))
        counts.append((side,len(scopes),result.tests,costs,native))
    return counts


if __name__=="__main__":
    print("genuine matching patterns unseen in both lifted projections",affine_versus_exact(),flush=True)
    print("independent connected row sets and actual local witnesses", independent_row_control(), flush=True)
    print("fully relabelled patch-grid sizes, tests, literal losses and both native lifts",
          grid_controls(), flush=True)
