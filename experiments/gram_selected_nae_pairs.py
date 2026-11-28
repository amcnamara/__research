"""Rational primal, dual and source-loss controls for the signed-triangle Gram rule."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product


def motif():
    cores = ((0,1),(1,2),(2,0))
    primaries = [(i+1,j+1,4+e) for e,(i,j) in enumerate(cores)]
    rows = list(primaries)
    for e,(i,j) in enumerate(cores):
        for site in (i,j):
            for _ in range(3):
                rows.append((site+1,-(4+e),len(rows)+4))
    assert len(rows)==21 and max(abs(a) for r in rows for a in r)==24
    return rows


def dot(v,w):
    return sum(a*b*d for a,b,d in zip(v,w,(1,F(3,4),F(15,16))))


def certificate_vectors(rows):
    vectors = [(F(1),0,0),(-F(1,2),1,0),(-F(1,2),-1,0)]
    for i,j,_ in rows[:3]:
        vectors.append(tuple(-(a+b)/F(4)+c for a,b,c in zip(vectors[i-1],vectors[j-1],(0,0,1))))
    for i,neg_z,w in rows[3:]:
        assert w==len(vectors)+1
        vectors.append(tuple(-F(2,3)*(a-b) for a,b in zip(vectors[i-1],vectors[-neg_z-1])))
    assert all(dot(v,v)==1 for v in vectors)
    return vectors


def pair_coefficients(rows):
    result = Counter()
    for row in rows:
        for i,j in combinations(row,2):
            result[tuple(sorted((abs(i),abs(j))))] += 1 if i*j>0 else -1
    return result


def primal_dual(rows):
    vectors = certificate_vectors(rows)
    objective = 0
    for t,row in enumerate(rows):
        values = [dot(vectors[abs(i)-1],vectors[abs(j)-1])*(1 if i*j>0 else -1)
                  for i,j in combinations(row,2)]
        if t<3:
            assert values==[-F(1,2),-F(1,8),-F(1,8)]
        else:
            assert values==[F(1,8),-F(3,4),-F(3,4)]
        objective += sum(values)
    assert objective==-27
    # Off-diagonals must agree as polynomials for all assignments of vectors.
    # The diagonal part adds exactly 27 on the unit elliptope.
    dual = Counter()
    def square(terms, scale):
        for i,a in terms:
            dual[i,i] += scale*a*a
        for (i,a),(j,b) in combinations(terms,2):
            dual[tuple(sorted((i,j)))] += 2*scale*a*b
    square(((1,1),(2,1),(3,1)),F(1,2))
    for i,neg_z,w in rows[3:]:
        square(((i,1),(-neg_z,-1),(w,F(3,2))),F(1,3))
    objective_matrix=pair_coefficients(rows)
    for i,j in combinations(range(1,25),2):
        assert dual[i,j]==objective_matrix[i,j]
    assert [dual[i,i] for i in range(1,25)]==[F(5,2)]*3+[F(2)]*3+[F(3,4)]*18
    assert sum(dual[i,i] for i in range(1,25))==27
    # The three predetermined core choices are inconsistent under every sign switch.
    for switch in range(64):
        costs = [sum((((word^switch)>>(i-1))^((word^switch)>>(j-1)))&1
                     for i,j,_ in rows[:3]) for word in range(8)]
        assert max(costs)==2
    assert F(3,4)/len(rows)==F(1,28)
    return 24*25//2


def older_controls():
    small=[(-1,2,3),(1,-2,3),(1,2,-3)]
    assert set(pair_coefficients(small).values())=={-1}
    headed=[(0,1,2),(0,3,6),(0,4,8),(0,5,7),(1,3,8),(4,1,7),
            (6,1,5),(3,2,7),(2,4,6),(8,2,5),(5,3,4),(7,6,8)]
    rows=[(-i-1,j+1,l+1) for i,j,l in headed]
    group={1,2,5,7}
    for switch in range(512):
        transformed=[tuple(-a if switch & (1<<(abs(a)-1)) else a for a in row) for row in rows]
        coeff=pair_coefficients(transformed)
        for i,j in combinations(range(9),2):
            sign=1 if ((switch>>i)^(switch>>j))&1==0 else -1
            expected=-1 if i==0 or (i in group)!=(j in group) else 1
            assert coeff[i+1,j+1]==sign*expected


def ordinary_fail(row, word):
    bits = [((word>>(abs(l)-1))&1)^(l<0) for l in row]
    return int(not any(bits))+int(all(bits))


def distribution(rows):
    histogram = Counter()
    for skeleton in range(64):
        primary=sum(ordinary_fail(row,skeleton) for row in rows[:3])
        ways=Counter({primary:1})
        for row in rows[3:]:
            after=Counter()
            for helper in (0,1):
                word=skeleton|(helper<<(row[2]-1))
                cost=ordinary_fail(row,word)
                for j,weight in ways.items():
                    after[j+cost]+=weight
            ways=after
        histogram.update(ways)
    assert sum(histogram.values())==1<<24
    assert sum(j*w for j,w in histogram.items())==21*(1<<22)
    assert histogram[0]>0
    for z in (F(0),F(1,7),F(1,3),F(1,2),F(2,3),F(1),F(2)):
        b=(1+z)/2
        same=(z+b**6)/2
        distinct=b**3
        trial=(same**3+3*same*distinct**2)/4
        assert sum(w*z**j for j,w in histogram.items())==trial*(1<<24)
        if z==F(1,3):
            assert 3**29*trial**8<1
    return histogram


def direct_witness(rows):
    for switch in range(64):
        varied=[tuple(-a if switch&(1<<(abs(a)-1)) else a for a in row) for row in rows]
        for cores in range(8):
            word=cores
            # The last site is fresh in all three primary and all helper rows.
            for row in varied:
                target=abs(row[2])-1
                if ordinary_fail(row,word):
                    word ^= 1<<target
                assert ordinary_fail(row,word)==0
            assert all(ordinary_fail(row,word)==0 for row in varied)
    return 64*8


if __name__=="__main__":
    rows=motif()
    entries=primal_dual(rows)
    older_controls()
    hist=distribution(rows)
    checked=direct_witness(rows)
    print(f"Verified an exact rank-three Gram and all {entries} entries of the symmetric dual certificate.")
    print("All three primary selections have margin 3/8; all 18 helper ties have correlations -3/4.")
    print("Both earlier controls have the rank-one witness optimum, including all 512 nine-site switches.")
    print(f"Integrated {sum(hist.values()):,} raw words by exact literal tables; "
          f"verified {checked} switched constructive witnesses.")
    print(f"One-block fair fallback below the maximal threshold: "
          f"{F(sum(w for j,w in hist.items() if 8*j<21),1<<24)}.")
