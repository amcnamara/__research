"""Fresh replies under a missing four-bit prefix and genuine Hall name tests."""
from collections import Counter
from itertools import combinations, permutations, product

from check_closed_masks_for_six_ordered_hall_blocks import price

P = range(5)
X = range(32)
pairs = tuple((1<<i)|(1<<j) for i,j in combinations(P,2))


def parts(mask):
    return tuple(v for v in X if v&mask==v)


def full_projection(words,axes):
    return all(len({x&p for x in words})==4 for p in pairs if p&axes==p)


def one_missing():
    # For any two classes of selected pairs, there is a cross-class
    # comparison that works regardless of the prescribed pair values.
    valid = {x for x in X if x&15}
    always = set()
    for p,q in combinations(range(10),2):
        choices = product(parts(pairs[p]),parts(pairs[q]))
        if all(any(x&pairs[p]==u and x&pairs[q]==v for x in valid) for u,v in choices):
            always.add((p,q))
    cuts = Counter(sum((c>>p ^ c>>q)&1 for p,q in always) for c in range(1,512))
    assert len(always)==12 and min(cuts)>0
    for k in range(4):
        for sign in (0,1):
            for j in set(range(4))-{k}:
                # A selected single elsewhere leaves two free axes.
                assert sum(x>>k&1==sign and x>>j&1 for x in range(1,16))==4
    print("H5 hostile squares and H6 unavoidable extensions",12*16,"crossing cuts",cuts)


def hostile():
    count = Counter()
    for k in P:
        bit = 1<<k
        axes = 31^bit
        remaining = [t for t in pairs if t&bit==0]
        for sign in (0,bit):
            space = [x for x in X if x&bit==sign and x&15]
            for picks in product(*map(parts,remaining)):
                actual = tuple(x for x in space if any(x&p==a for p,a in zip(remaining,picks)))
                # Search the whole union, including squares assembled across pairs.
                if any(sum(x&p==i for x in actual)==4 for p in remaining for i in parts(p)):
                    count["square"]+=1
                    continue
                m = next(r for r in range(4,len(actual)+1) if
                         any(full_projection(V,axes) for V in combinations(actual,r)))
                count[len(actual),m]+=1
                assert all(x&15==0 for x in picks)
                if k==4:
                    chosen = {p|sign for p in remaining}
                else:
                    assert sign==0
                    old = [1<<j for j in range(4) if j!=k]
                    forced = dict(zip(remaining,picks))
                    tags = [forced[i|16] for i in old]
                    doubles = {(axes&15)^i | a for i,a in zip(old,tags)}
                    singles = {i|(16^a) for i,a in zip(old,tags[1:]+tags[:1])}
                    chosen = singles|doubles
                assert len(chosen)==6 and chosen<=set(actual)
                assert full_projection(chosen,axes)
    assert count==Counter({"square":40926,(9,6):32,(10,6):2})
    print("complete square or family size and minimum covering subset",count)


def need(selected):
    return sum(1<<(3*i+j) for i,j in product(range(3),repeat=2)
               if selected>>i&1 and selected>>(3+j)&1)


def prior_losses():
    # Distinct holes in one row or one column, independent of the gauge
    # used later to orient the four-prefix exception to zero.
    tally = Counter()
    for i,j in permutations(range(9),2):
        if i//3!=j//3 and i%3!=j%3:
            continue
        p,q = 511^(1<<i),511^(1<<j)
        for w in range(64):
            if w.bit_count()<4:
                continue
            u = need(w)
            if u & (p&q)!=u:
                continue
            lost = [sum(price[y]==4 and y&u!=u for y in range(x+1) if x&y==y)
                    for x in (p,q)]
            assert sum(lost)>=1
            tally["old"]+=1
    for w in range(64):
        if w.bit_count()>=4:
            inside = [i for i in range(9) if need(w)>>i&1]
            assert any(i//3==j//3 or i%3==j%3 for i,j in combinations(inside,2))
            tally["fresh"]+=1
    print("actual local choices",tally)


# The table below is a direct parse of the 372 positions described at
# 755ba675. Use -1 for both holes, 0 for the first sign, 1 for its mate.
def item(s):
    d=len(s)
    blocks=tuple({-1:508,0:510,1:509}[x] for x in s)+(511,)*(6-d)
    graph = sum(1<<(18*i+j) for i,j in product(range(18),repeat=2)
                if i//3>j//3 or (i//3==j//3 and blocks[i//3]>>(3*(i%3)+j%3)&1))
    if d<4:
        h,r = 32-d,d
    elif not any(s[:4]):
        h,r = 28,None
    elif d==4:
        h,r = (28,4) if 1 in s else (27,5)
    elif s[:4]==(0,0,0,1):
        h,r = 27,None
    else:
        h,r = (27,5) if 1 in s[:3] or s[3]==0 else (26,None)
    if r is None:
        rows,cols = tuple(range(1,18)), (1,2)
    else:
        rows,cols = (3*r,*range(3*r+3,18)), tuple(range(3*r+3))
    assert len(rows)+len(cols)==19 and h>=sum(price[b] for b in blocks)+(d<4)+(d<6)
    word = sum(1<<i for i in rows)+sum(1<<(18+j) for j in cols)
    must = sum(1<<(18*i+j) for i,j in product(rows,cols))
    assert graph&must==must
    return graph,h,word,must


def previous():
    all_rows = [item(x) for d in range(6) for x in product((-1,0,1),repeat=d)]
    all_rows += [item((0,0,0)+x) for x in product((0,1),repeat=3)]
    seen=Counter()
    assert len(all_rows)==len({g for g,*_ in all_rows})==372
    for g,h,w,m in all_rows:
        for y,t,v,_ in all_rows:
            if y&g==y:
                assert t+(v!=w)<=h
                seen["pairs"]+=1
                seen["changed"]+=w!=v
                seen["voluntary"]+=w!=v and y&m==m
    assert seen==Counter(pairs=9275,changed=6325,voluntary=1219)
    assert all(h>26 for _,h,*_ in all_rows[-8:])
    print("partial raw graph family",seen)


if __name__=="__main__":
    one_missing()
    hostile()
    prior_losses()
    previous()
