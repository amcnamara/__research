"""Marked A5 braid checks, rational tangles, and bridge certificates by Fox rank."""
from itertools import combinations, permutations, product
from math import gcd, lcm
from random import Random


def compose(a,b):
    return tuple(a[i] for i in b)


elements=[p for p in permutations(range(5))
          if sum(p[i]>p[j] for i,j in combinations(range(5),2))%2==0]
elements.sort()
idx={p:i for i,p in enumerate(elements)}
table=[[idx[compose(a,b)] for b in elements] for a in elements]
C=[a for a in range(1,60) if table[a][a]==0]
assert len(C)==15


def power(a,j):
    r=0
    for _ in range(j%30):r=table[r][a]
    return r


def twist(x,y,k):
    h=table[x][y]
    return table[x][power(h,k)],table[x][power(h,k+1)]


def crossing(x,y,sign):
    if sign==1:return y,table[y][table[x][y]]
    return table[x][table[y][x]],x


def literal_step(pair,k):
    for _ in range(abs(k)):pair=crossing(*pair,1 if k>=0 else -1)
    return pair


def clustered(raw):
    """Accumulate exponents on maximal consecutive occurrences of one generator."""
    runs=[]
    for symbol in raw:
        i,k=abs(symbol)-1,1 if symbol>0 else -1
        if runs and runs[-1][0]==i:runs[-1]=(i,k+runs[-1][1])
        else:runs.append((i,k))
    return runs


def negative_chain(b,raw):
    """Linear syntactic recognizer and negative proof for the standard-cap chains."""
    runs=clustered(raw)
    if {i for i,k in runs}!={2*j-1 for j in range(1,b)}:return False
    by_column={i:0 for i,k in runs}
    for i,k in runs:by_column[i]+=k
    return all(gcd(k,30)==1 for k in by_column.values())


def apply_word(values,runs):
    w=list(values)
    for i,k in runs:w[i:i+2]=twist(w[i],w[i+1],k)
    return w


def caps(b,cycle=False):
    return [((2*j+int(cycle))%(2*b),(2*j+int(cycle)+1)%(2*b)) for j in range(b)]


def knot_components(b,runs,cycle=False):
    pair=caps(b,cycle)
    w=list(range(2*b))
    for i,k in runs:
        if k%2:w[i],w[i+1]=w[i+1],w[i]
    sets=[{i} for i in range(2*b)]
    def join(i,j):
        a=next(q for q in sets if i in q)
        c=next(q for q in sets if j in q)
        if a!=c:a.update(c);sets.remove(c)
    for i,j in pair:join(i,j);join(w[i],w[j])
    return len(sets)


def direct_count(b,runs,cycle=False):
    pair=caps(b,cycle)
    count=0
    for colors in product(C,repeat=b):
        w=[None]*(2*b)
        for (i,j),c in zip(pair,colors):w[i]=w[j]=c
        out=apply_word(w,runs)
        count+=all(out[i]==out[j] for i,j in pair)
    return count


def fox_dimension(b,runs,p,cycle=False):
    pair=caps(b,cycle)
    rows=[[0]*b for _ in range(2*b)]
    for j,(x,y) in enumerate(pair):rows[x][j]=rows[y][j]=1
    for i,k in runs:
        x,y=rows[i],rows[i+1]
        rows[i]=[(a+k*(v-a))%p for a,v in zip(x,y)]
        rows[i+1]=[(a+(k+1)*(v-a))%p for a,v in zip(x,y)]
    equations=[[(a-c)%p for a,c in zip(rows[i],rows[j])] for i,j in pair]
    rank=0
    for j in range(b):
        pivot=next((i for i in range(rank,b) if equations[i][j]),None)
        if pivot is None:continue
        equations[rank],equations[pivot]=equations[pivot],equations[rank]
        pivotrow=equations[rank]
        for row in equations[rank+1:]:
            ratio=row[j]*pow(pivotrow[j],-1,p)%p
            for k in range(j,b):row[k]=(row[k]-ratio*pivotrow[k])%p
        rank+=1
    return b-rank


def slope(program):
    d,k=1,0
    for op in program:
        if op is None:d,k=k,-d
        else:k+=op*d
    return d,k


def rational_check(program):
    """Bottom signed twist or counterclockwise rotation; check raw four ports."""
    d,k=slope(program)
    for a,b in product(C,repeat=2):
        t=table[a][b]
        x,y,z,w=a,b,a,b
        for op in program:
            if op is None:x,y,z,w=y,w,x,z
            else:z,w=literal_step((z,w),op)
        assert table[x][y]==power(t,d) and table[x][z]==power(t,k)
        assert table[y][w]==power(t,k) and table[z][w]==power(t,d)
    return d,k


def cyclic_rational_count(programs,p=None):
    """Trace the actual four-port relations; p=2 detects the component count."""
    colors=C if p is None else range(p)
    tables=[]
    for prog in programs:
        rows={}
        for a,b in product(colors,repeat=2):
            x,y,z,w=a,b,a,b
            for op in prog:
                if op is None:x,y,z,w=y,w,x,z
                elif p is None:z,w=twist(z,w,op)
                else:z,w=(z+op*(w-z))%p,(z+(op+1)*(w-z))%p
            rows.setdefault((x,z),[]).append((y,w))
        tables.append(rows)
    total=0
    for start in tables[0]:
        counts={start:1}
        for rows in tables:
            new={}
            for boundary,n in counts.items():
                for out in rows.get(boundary,()):new[out]=new.get(out,0)+n
            counts=new
        total+=counts.get(start,0)
    return total


def mixed_tangle_tests():
    rng=Random(129)
    n_pos=n_neg=n_rich=0
    samples=[[[2],[3],[5]],[[2],[-3],[5]]]
    for _ in range(400):
        samples.append([[rng.choice((None,None,1,-3,2,5)) for _ in range(4)] for i in range(5)])
    for progs in samples:
        slopes=[slope(prog) for prog in progs]
        extra_nonidentity=0
        for p,count in ((2,30),(3,60),(5,120)):
            if all(k%p for _,k in slopes) and sum(d*pow(k,-1,p) for d,k in slopes)%p==0:
                extra_nonidentity+=count
        z_identity=0
        for mult,eigs in ((1,(2,4,8)),(4,(2,-1,-2)),(5,(-1,2,-2)),(5,(-1,-2,2))):
            term=mult
            for _,k in slopes:
                term*=1+sum(v for p,v in zip((2,3,5),eigs) if k%p==0)
            z_identity+=term
        actual=cyclic_rational_count(progs)
        assert actual==z_identity+extra_nonidentity
        if cyclic_rational_count(progs,2)!=2:continue
        nonunit=sum(gcd(k,30)>1 for _,k in slopes)
        e=[]
        for p in (3,5):
            r=sum(k%p==0 for _,k in slopes)
            extra=r-1 if r else int(sum(d*pow(k,-1,p) for d,k in slopes)%p==0)
            assert cyclic_rational_count(progs,p)==p**(extra+1)
            e.append(extra)
        positive=actual>15
        assert positive==(nonunit>=3 or sum(e)>0)
        n_rich+=positive and not sum(e)
        if not sum(e):assert actual in (15,135)
        n_pos+=positive;n_neg+=not positive
    assert n_rich and n_neg
    return n_pos,n_neg,n_rich


def check_order_algebra():
    pairs={(x,y):next(p for p in (1,2,3,5) if power(table[x][y],p)==0)
           for x,y in product(C,repeat=2)}
    triples=0
    for x,y in product(C,repeat=2):
        p=pairs[x,y]
        def entry(i,j):return sum(pairs[x,z]==i and pairs[z,y]==j for z in C)
        assert entry(2,2)==2*(p==1)+(p==2)
        assert entry(2,3)==entry(3,2)==(p==5)
        assert entry(3,3)==4*(p==1)+(p in (3,5))
        if p==2:triples+=entry(5,3)
    assert triples==120
    return triples


if __name__=='__main__':
    periods=set()
    for x,y in product(C,repeat=2):
        h=table[x][y]
        period=next(j for j in range(1,31) if not power(h,j))
        periods.add(period)
        for k in range(-32,33):
            assert literal_step((x,y),k)==twist(x,y,k)
    assert periods=={1,2,3,5}
    for b in (3,4,7,19,80):
        raw=[2*i for _ in range(7) for i in range(1,b)]
        runs=clustered(raw)
        assert negative_chain(b,raw) and knot_components(b,runs)==1
        assert fox_dimension(b,runs,7)==b
        if b<=4:assert direct_count(b,runs)==15
    print('literal twist identities',225*65,'chain bridge checks through',80)
    h=[2,4,4,-3,-1]
    neg=[2,4]
    pos=h+neg+[-v for v in reversed(h)]
    s=1+2*lcm(*range(1,15))
    assert s==720721 and s%71==0 and s%30==1
    for word,expected in ((neg,15),(pos,135)):
        runs=clustered(word)
        scaled=[(i,k*s) for i,k in runs]
        assert direct_count(3,runs)==expected==direct_count(3,scaled)
        assert fox_dimension(3,scaled,71)==3 and knot_components(3,scaled)==1
    assert negative_chain(3,neg) and not negative_chain(3,pos)
    print('marked control counts pre/post inflation',15,135,'multiplier',s)
    for ks in [(7,7,7),(7,-7,7),(11,17,19),(7,7,7,7),(7,11,17,19)]:
        b=len(ks);runs=[(2*i,k) for i,k in enumerate(ks)]
        E=sum(pow(k,-1,30) for k in ks)
        predicted=15+60*(E%3==0)+120*(E%5==0)+30*(E%2==0)
        assert direct_count(b,runs,True)==predicted
        if all(k%7==0 for k in ks):assert fox_dimension(b,runs,7,True)==b
        assert knot_components(b,runs,True)==(1 if b%2 else 2)
    for prog in product((None,1,-2,3),repeat=4):rational_check(prog)
    print('cyclic unit census, five exact spectra; rational port checks',256*225)
    print('mixed rational knot criterion, positive / negative / positive with trivial Fox 3,5',
          mixed_tangle_tests())
    print('full marked link spectra checked',402,'ordered 2,3,5 triples',check_order_algebra())
