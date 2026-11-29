"""Literal controls for binary pivot projection and the planted-menu obstruction."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt
from random import Random

from check_four_site_relations_after_pivot_elimination import allowed_relations
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from choosing_pivot_polarities_before_exterior_pairs import (
    complete_orientation, forest_word, matching_sides, named_two_sat, odd_literal_word,
    pair_clauses, pair_trial, parity_error, printed_trial,
)


def literal_pair(u,v,required,first_sign):
    second_sign = 1 ^ first_sign ^ required
    return (-u if first_sign else u, -v if second_sign else v)


def finish_stars(lists, n, fresh, rng):
    for pivot,bit in product(range(1,n+1),(0,1)):
        edges = lists[pivot,bit]
        assert len(edges) <= 15
        while len(edges) < 15:
            edges.append(literal_pair(fresh,fresh+1,rng.randrange(2),rng.randrange(2)))
            fresh += 2
    return [(p if not bit else -p,a,b) for (p,bit),edges in lists.items() for a,b in edges]


def square_source(n, constraints, rng):
    lists = defaultdict(list)
    first = n+1
    for p,a,q,b in constraints:
        u,v,w,x = range(first,first+4)
        first += 4
        values = [rng.randrange(2) for _ in range(3)]
        values += [1 ^ values[0] ^ values[1] ^ values[2]]
        for (key,i,j),required in zip((((p,a),u,v),((q,b),v,w),((p,a),w,x),((q,b),x,u)),values):
            lists[key].append(literal_pair(i,j,required,rng.randrange(2)))
    return finish_stars(lists,n,first,rng)


def square_controls(rng):
    tested = 0
    for a,b in product((0,1),repeat=2):
        rows = square_source(2,[(1,a,2,b)],rng)
        sides = matching_sides(rows,{1,2})
        actual = pair_clauses(sides)
        assert actual == ((-1 if a else 1,-2 if b else 2),)
        for x,y in product((0,1),repeat=2):
            edges = [pair for key in ((1,x),(2,y)) for pair in sides[key] if max(map(abs,pair))<=6]
            # Literal exhaustive signed equations on four actual square sites.
            scores = [parity_error(edges,dict(zip(range(3,7),bits))) for bits in product((0,1),repeat=4)]
            assert min(scores) == ((x,y)==(a,b))
            tested += len(scores)
    n = 14
    planted = {p:(p%5 in (0,2)) for p in range(1,n+1)}
    constraints = []
    for p in range(1,n+1):
        q = p%n+1
        for a,b in product((0,1),repeat=2):
            if (a^b) != (planted[p]^planted[q]):
                constraints.append((p,a,q,b))
    constraints.append((1,1-planted[1],3,1-planted[3]))
    rows = square_source(n,constraints,rng)
    pivots = set(planted)
    clauses,result = pair_trial(rows,pivots)
    assert len(clauses) == 2*n+1 and result.parity_errors == result.failed_rows == 0
    assert all(result.word[v]==b for v,b in planted.items())
    projection = []
    for bits in product((0,1),repeat=n):
        word = {p:b for p,b in zip(range(1,n+1),bits)}
        if not literal_score(clauses,word):
            projection.append(bits)
    assert projection == [tuple(planted.values())]
    _,relations = allowed_relations(rows,pivots)
    assert len(relations) == n*225 and all(len(allowed)==15 for allowed in relations.values())
    return rows,pivots,(tested,len(projection),2**n,len(relations))


def triangle_controls(rng):
    checked = 0
    for frustration in (0,1):
        grouped = defaultdict(list)
        for p,(u,v,parity) in enumerate(((4,5,0),(5,6,0),(6,4,frustration)),1):
            grouped[p,1].append(literal_pair(u,v,parity,rng.randrange(2)))
        rows = finish_stars(grouped,3,7,rng)
        sides = matching_sides(rows,{1,2,3})
        assert not pair_clauses(sides)
        for bits in product((0,1),repeat=3):
            active = [edge for p,b in enumerate(bits,1) for edge in sides[p,b]]
            t = parity_error(active,forest_word(active))
            assert t == (frustration and all(bits))
            returned = complete_orientation(rows,sides,dict(enumerate(bits,1)))
            assert returned.failed_rows == literal_score(rows,returned.word) == 0
            checked += len(rows)
    return checked


def cyclic_sources(prime=31):
    """Two K_(30,31) exterior graphs. A pivot sees half a translate in each graph."""
    assert prime==31
    pivots = set(range(1,63))
    rows = []
    flat = []
    for shift,half in product(range(prime),range(2)):
        p = 2*shift+half+1
        for i in range(15*half,15*half+15):
            j = (i+shift)%prime
            u,v = 63+i,93+j
            sign_a = ((i+1)&j).bit_count()%2
            sign_b = i<15
            rows.append((-p,-u if sign_a else u,-v if sign_b else v))
            flat.append((-p,u,-v))
            rows.append((p,u+61,-(v+61)))
            flat.append((p,u+61,-(v+61)))
    return rows,flat,pivots


def signed_dense_controls():
    rows,flat,pivots = cyclic_sources()
    table,result = pair_trial(rows,pivots)
    flat_table,flat_result = pair_trial(flat,pivots)
    assert not table and table==flat_table
    assert flat_result.failed_rows == 0
    assert all(result.word[p]==1 for p in pivots)
    sides = matching_sides(rows,pivots)
    perfect = complete_orientation(rows,sides,dict.fromkeys(pivots,0))
    assert perfect.parity_errors == perfect.failed_rows == 0
    width,cols = 30,31
    a_field,b_field,quadratic = Counter(),Counter(),{}
    for p,a,b in rows:
        if p<0:
            i,j = abs(a)-63,abs(b)-93
            aa,bb = 1-2*(a<0),1-2*(b<0)
            a_field[i] += aa
            b_field[j] += bb
            quadratic[i,j] = aa*bb
    assert sum(map(abs,a_field.values()))==width and not any(b_field.values())
    # Restore the deleted Walsh column and certify the exact quadratic norm bound.
    for i in range(width):
        for j in range(cols+1):
            term = (-1)**(((i+1)&j).bit_count()+(i<15))
            if j<cols:
                assert quadratic[i,j] == term
            else:
                quadratic[i,j] = term
    for i,j in product(range(width),repeat=2):
        assert sum(quadratic[i,l]*quadratic[j,l] for l in range(cols+1))==32*(i==j)
    rounded = isqrt(width*cols*(cols+1))+1
    lower = (width*cols-width-rounded+3)//4
    assert lower==182 and 32*lower>3*len(rows)
    assert result.failed_rows == literal_score(rows,result.word) >= lower
    assert odd_literal_word(rows) is None
    return rows,pivots,(len(rows),result.parity_errors,result.failed_rows,lower,flat_result.failed_rows)


def locked_dense_source(rng):
    rows,_,old_pivots = cyclic_sources()
    count = len(old_pivots)
    controller = count+1
    # Shift old exterior names to make room for the new pivot.
    lists = defaultdict(list)
    for p,a,b in rows:
        if p<0:
            aa = a + (1 if a>0 else -1)
            bb = b + (1 if b>0 else -1)
            lists[-p,1].append((aa,bb))
    used_pairs = set()
    used_quartets = set()
    def lock(source,target,bit):
        taken = {abs(v) for z in (0,1) for edge in lists[target,z] for v in edge}
        candidates = []
        for (a,b),(c,d) in combinations(lists[source,1],2):
            if ((a<0)^(b<0)) == ((c<0)^(d<0)):
                continue
            left = tuple(sorted((abs(a),abs(c))))
            right = tuple(sorted((abs(b),abs(d))))
            if not taken.isdisjoint(left+right) or left in used_pairs or right in used_pairs:
                continue
            quartets = [tuple(sorted(pair+tuple(map(abs,old))))
                        for pair in (left,right) for old in lists[target,1-bit]]
            if len(set(quartets))==len(quartets) and used_quartets.isdisjoint(quartets):
                candidates.append((left,right,quartets))
        if not candidates:
            raise ArithmeticError("no fresh square for this lock")
        left,right,quartets = candidates[0]
        used_quartets.update(quartets)
        for pair in (left,right):
            used_pairs.add(pair)
            lists[target,bit].append(literal_pair(*pair,0,rng.randrange(2)))
    for p in sorted(old_pivots):
        lock(p,p%count+1,0)
    lock(1,controller,0)
    lock(1,controller,1)
    return finish_stars(lists,controller,200,rng),set(range(1,controller+1))


def lock_controls(rng):
    rows,pivots = locked_dense_source(rng)
    clauses,result = pair_trial(rows,pivots)
    assert len(rows)==1890 and len(clauses)==64
    for p in range(1,63):
        nxt = p%62+1
        assert any(set(c)=={-p,nxt} for c in clauses)
    assert {(-1,63),(-1,-63)} <= set(clauses)
    assert result.failed_rows == result.parity_errors == 0
    assert not any(result.word[p] for p in range(1,63))
    sides = matching_sides(rows,pivots)
    default = complete_orientation(rows,sides,dict.fromkeys(pivots,1))
    assert default.failed_rows>=182 and 182*32>3*len(rows)
    assert odd_literal_word(rows) is None
    all_pairs = [tuple(sorted(map(abs,pair))) for row in rows for pair in combinations(row,2)]
    assert len(set(all_pairs))==len(all_pairs)
    _,relations = allowed_relations(rows,pivots)
    sizes = Counter(map(len,relations.values()))
    assert sizes == {15:63*225}  # Every resolvent has its own unsigned support.
    return rows,pivots,(len(clauses),len(rows),default.failed_rows,result.failed_rows,sorted(sizes.items()))


def odd_plant(scopes,pivots,rng):
    all_sites = {abs(v) for r in scopes for v in r}
    planted = {v:rng.randrange(2) for v in sorted(all_sites)}
    result = []
    for p,a,b in scopes:
        u,v = abs(a),abs(b)
        first_sign = rng.randrange(2)
        second_sign = 1 ^ (p<0) ^ planted[abs(p)] ^ planted[u] ^ planted[v] ^ first_sign
        result.append((p,-u if first_sign else u,-v if second_sign else v))
    assert not literal_score(result,planted)
    assert not pair_clauses(matching_sides(result,pivots))
    return result,planted


def literal_plant_controls(rng):
    evaluations = 0
    for j,chosen,hidden in product(range(16),(0,1),(0,1)):
        for trial in range(12):
            rows = []
            plant = {1:hidden}
            test = {1:chosen}
            predicted = 0
            for i in range(30):
                sign = i//15
                u,v = 2*i+2,2*i+3
                plant[u],plant[v] = rng.randrange(2),rng.randrange(2)
                delta = int(i%15<j)
                test[u] = rng.randrange(2)
                test[v] = plant[u]^plant[v]^test[u]^delta
                first = rng.randrange(2)
                second = first ^ 1 ^ sign ^ hidden ^ plant[u] ^ plant[v]
                rows.append((-1 if sign else 1,-u if first else u,-v if second else v))
                if sign==chosen and (delta ^ chosen ^ hidden):
                    predicted += (test[u]==first)
            assert all(sum(plant[abs(v)]^(v<0) for v in row)%2 for row in rows)
            assert literal_score(rows,test)==predicted
            evaluations += 2*len(rows)
    return evaluations


def pgf_controls():
    checked = compared = 0
    t = F(47,50)
    half = (1+t)/2
    worst = (1+half**15)/2
    for j in range(16):
        counts = Counter()
        for hidden in (0,1):
            sensitive = (1<<j)-1 if hidden==0 else ((1<<15)-(1<<j))
            for flips in range(1<<15):
                counts[(flips & sensitive).bit_count()] += 1
                checked += 1
        pgf = sum(F(n,2**16)*t**x for x,n in counts.items())
        assert pgf == (half**j+half**(15-j))/2 <= worst
        for x in range(16):
            expected = sum(comb(d,x)*2**(15-d) for d in (j,15-j) if x<=d)
            assert counts[x] == expected
            compared += 1
    def below(degree):
        # Positive integer comparison of the 16D-th powers.
        left = 2**960 * worst.numerator**(16*degree) * t.denominator**(45*degree)
        right = worst.denominator**(16*degree) * t.numerator**(45*degree)
        return left<right
    assert not below(1456) and below(1457)
    return checked,compared


def micro_controls(square,pivots,dense,dense_pivots,locked,lock_sites,rng):
    planted,_ = odd_plant(dense,dense_pivots,rng)
    returned = odd_literal_word(planted)
    assert returned is not None and literal_score(planted,returned)==0
    results = []
    total = 0
    for rows,designated,method in ((square,pivots,"pairs"),(dense,dense_pivots,"prescribed"),
                                   (planted,dense_pivots,"odd"),(locked,lock_sites,"pairs")):
        for decorated in (False,True):
            _,_,blocks = print_native(rows,decorated)
            tuples,renamed = transformed([r for block in blocks for r in block],rng)
            supplied = {abs(renamed[v]) for v in designated}
            # A gauge can interchange the two polarities of a received pivot.
            adverse = {abs(renamed[v]):int(renamed[v]>0) for v in designated} if method=="prescribed" else None
            word,score = printed_trial(tuples,supplied,use_odd=(method=="odd"),pivot_bits=adverse)
            assert set(word)=={abs(v) for row in tuples for v in row}
            assert literal_score(tuples,word)==score
            assert score>=182 if method=="prescribed" else score==0
            results.append(score)
            total += len(tuples)
    return results,total


if __name__ == "__main__":
    rng = Random(31001457)
    square,pivots,results = square_controls(rng)
    print("Square literal words, projected solutions, trials and single forbidden quartets",results,flush=True)
    print("Three-pivot projection and original ternary row checks",triangle_controls(rng),flush=True)
    dense,sites,results = signed_dense_controls()
    print("Dense old rows, active parity errors, actual loss, universal lower bound and flat control",results,flush=True)
    locked,lock_sites,lock = lock_controls(rng)
    print("Coupled Walsh binary clauses, old rows, default/projected losses and quartet table sizes",lock,flush=True)
    print("Conditional planted coin masks and exact tail coefficients",pgf_controls(),flush=True)
    print("Literal planted parity and candidate word scores",literal_plant_controls(Random(888)),flush=True)
    print("Scored native square, prescribed, odd and coupled words, plus microscopic row count",
          micro_controls(square,pivots,dense,sites,locked,lock_sites,rng),flush=True)
