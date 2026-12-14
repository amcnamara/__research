"""Check explicit row-error reports against the partial matching domain.

The larger inputs use row numbers of host(), with direct access to every
active clause and both restrictions on each observed letter. No Boolean
reprint or dense matrix on these larger inputs is needed.
"""
from itertools import combinations, product
from random import Random
from collections import Counter
from math import comb

from fixed_prime_rows_for_an_arbitrary_public_sat_input import grouped_word, host
from mixed_field_local_communication_on_functional_pigeonholes import extends_matching

def chain(m,seed):
    rng=Random(seed)
    holes=range(1,m)
    A=[]
    for i in range(m):
        a={i,i+1}&set(holes)
        a.update(rng.sample(sorted(set(holes)-a),3-len(a)))
        A.append(tuple(sorted(a)))
    return A

def closures(A,cap,queries):
    ns=[sum(1<<i for i in a) for a in A]
    seen={key:set() for key in queries}
    for t in range(1,cap+1):
        for indices in combinations(range(len(A)),t):
            once=mult=0
            for i in indices:
                mult|=once&ns[i]
                once=(once|ns[i])&~mult
            assert once
            for key,mask in queries.items():
                if not once&~mask:
                    seen[key].update(indices)
    return seen

def cast(m,seed):
    a=chain(m,seed)
    P=range(m//2-6,m//2+7)
    b=set().union(*(a[i] for i in P))
    touched=[(i,i) for i in P]
    C=closures(a,3,{0:sum(1<<j for j in b)})[0]
    return a,C,P,b,touched

def source(A):
    m = len(A)
    n = 4*m+4
    s, z = 1, n-2
    rows = [tuple(-x if b else x for x, b in zip((z,z+1,z+2), bits))
            for bits in product(range(2), repeat=3) if any(bits)]
    by_hole = [[] for _ in range(m)]
    edges = []
    for i, ns in enumerate(A):
        a,b,c = side = tuple(range(3*i+2, 3*i+5))
        edges.append(side)
        y = 3*m+2+i
        rows.extend([(-s,a,y),(-y,b,c),(-y,s,z),(-y,-a,z)])
        rows.extend((-x,s,z) for x in side)
        for x,h in zip(side,ns):
            by_hole[h].append(x)
    for group in edges+by_hole:
        rows.extend((-x,-y,z) for x,y in combinations(group,2))
    return n,rows,edges


def active(n,row):
    u = sorted(row,key=abs)
    a,b,c = map(abs,u)
    rank = comb(n,3)-comb(n-a+1,3)+comb(n-a,2)-comb(n-b+1,2)+c-b-1
    j = sum((x>0) << (2-i) for i,x in enumerate(u))
    co = {47*rank+23+8*i+j: 1 if x>0 else 12 for i,x in enumerate(u)}
    return (119*rank+111+j, co, sum(x>0 for x in u)), list(map(abs,u))


def restrictions(n,i):
    assert 1<=i<=n
    rank = max(i-3,0)
    base = 47*rank
    slot = min(2,i-1)*8
    for j,h in enumerate((2,12)):
        t = 2*slot+j
        yield (119*rank+63+t,
               {base+23+slot:1,base+7+t%8:1,base+15+(t+t//8)%8:1},h)


def origin(i):
    return (31*i*i+11*i+5)%13


def residual(row,offsets):
    _,weights,c = row
    h = (c+sum(origin(i)*w for i,w in weights.items()))%13
    z = [(origin(i)+x)%13 for i,x in zip(weights,offsets,strict=True)]
    return (sum(w*x for w,x in zip(weights.values(),z))-h)%13


def window(e):
    return (e**5-5*e**3+4*e)%13


def native_rows():
    A=chain(4,7)
    n,src,edges=source(A)
    rows,h=host(n,src)
    chosen = [active(n,r)[0] for r in src]
    chosen.extend(row for i in range(1,n+1) for row in restrictions(n,i))
    for j,co,c in chosen:
        assert (rows[j],h[j])==(co,c)
    # Sum all native errors, eliminate the letters, then add a report
    # observing one pigeon. Count support AFTER pulling back to edge bits.
    coeff = Counter()
    error = [2]*len(rows)
    center = []
    for row,c in zip(rows,h,strict=True):
        center.append((c+sum(w*origin(i) for i,w in row.items()))%13)
        for i,w in row.items():
            coeff[i]-=2*w
    constant = 2*sum(center) - 1
    for edge in edges[0]:
        restriction,_ = restrictions(n,edge)
        error[restriction[0]]+=1
        constant+=2
    # Evaluate the affine form symbolically on all Boolean source bits.
    # Include origin shifts for the reference and the copies separately.
    pulled=Counter({0:constant})
    copy=grouped_word(n,{i:i for i in range(1,n+1)})
    for i,w in coeff.items():
        pulled[0]+=w*origin(i)
        if copy[i]: pulled[copy[i]]+=w
    for r in range(len(rows)):
        pulled[0]-=error[r]*center[r]
        for i,w in rows[r].items():
            pulled[0]+=error[r]*w*origin(i)
            if copy[i]: pulled[copy[i]]+=error[r]*w
    linear={i:c%13 for i,c in pulled.items() if c%13}
    assert linear=={0:12,2:1,3:1,4:1}
    print("row matches, observed errors, nonzero letter terms, source support",
          len(chosen),len(error),sum(w%13!=0 for w in coeff.values()),linear)


def check(A,omitted):
    # Omit any one pigeon, use both sides of the path, then remove
    # additional edges. Every subset except the full set is realizable.
    n,rows,edges=source(A)
    m=len(A)
    j=min(omitted)
    x={i:0 for i in range(1,n+1)}
    x[1]=1
    occupied=[]
    for i in range(m):
        if i not in omitted:
            hole = i+int(i<j)
            occupied.append(hole)
            x[edges[i][A[i].index(hole)]]=1
        x[3*m+2+i]=1-x[edges[i][0]]
    assert len(occupied)==len(set(occupied))<m
    missed=set()
    for row in rows:
        entry,ids=active(n,row)
        e=residual(entry,[x[i] for i in ids])
        if window(e):
            assert e==10 and window(e)==10
            missed.add(-row[0]-(3*m+2))
        else:
            assert any(x[abs(lit)]==(lit>0) for lit in row)
    assert missed==set(omitted)
    recovered=[]
    for i,group in enumerate(edges):
        total=0
        for edge in group:
            y,z=[residual(r,[x[edge],0,0]) for r in restrictions(n,edge)]
            assert not window(y) and not window(z)
            assert (z-y-3)%13==0 and (y+2)%13==x[edge]
            total+=(y+2)%13
        recovered.append(total)
    assert recovered==[int(i not in omitted) for i in range(m)]
    return recovered


def zero_sum(weights,primes):
    """Return a nonempty omission preserving every requested total."""
    seen={}
    for i,v in enumerate(weights):
        add={tuple(v):[i]}
        for a,S in seen.items():
            t=tuple((x+y)%p for x,y,p in zip(a,v,primes,strict=True))
            add[t]=S+[i]
        seen.update(add)
        if (0,)*len(primes) in seen:
            return seen[(0,)*len(primes)]


def reports():
    rng=Random(9014)
    for m,seed in [(12,106),(13,106),(25,19),(26,5),(27,0)]:
        A=chain(m,seed)
        masks={i:sum(1<<v for v in a) for i,a in enumerate(A)}
        c=closures(A,3 if m<25 else 4,masks)
        assert c=={i:{i} for i in range(m)}
        # The block sums of at most twelve demands admit no nonempty omission.
        k=(m+11)//12
        assert zero_sum([tuple(int(i//12==j) for j in range(k))
                         for i in range(m)],(13,)*k) is None
        one=zero_sum([(1,)]*m,(13,))
        both=zero_sum([(1,1)]*m,(13,2))
        assert (one is None)==(m<13)
        assert (both is None)==(m<26)
        for S in (one,both):
            if S: check(A,S)
        count=0
        for primes in [(13,),(13,13),(13,2)]:
            if m<=({(13,):12,(13,13):24,(13,2):25}[primes]):
                continue
            for _ in range(24):
                w=[tuple(rng.randrange(p) for p in primes) for _ in A]
                drop=zero_sum(w,primes)
                assert drop
                T=check(A,drop)
                for j,p in enumerate(primes):
                    assert sum(a[j]*(1-t) for a,t in zip(w,T))%p==0
                assert sum(T)<m
                count+=1
        print("pigeons, block outputs, omitted for 13 and 26, weighted collisions",
              m,k,len(one or []),len(both or []),count)


def change_of_field():
    A,C,P,b,ports=cast(50,0)
    assert 0 not in C and 49 not in C
    ns=list(map(set,A))
    domain=[u for u in range(1<<13) if extends_matching(ns,C,ports,u)]
    assert len(domain)==4916 and 0 in domain and (1<<13)-1 in domain
    ambiguity=Counter()
    for word in domain:
        weight=word.bit_count()
        ambiguity[weight%13,weight%2]+=1
    assert sum(n!=0 for n in ambiguity.values())==14
    assert ambiguity[0,0]==ambiguity[0,1]==1
    for t in (0,49):
        check(A,[t])
    print("sites, touched holes, closure, legal assignments, native-zero polarities",
          len(P),len(b),len(C),len(domain),ambiguity[0,0],ambiguity[0,1])


if __name__=="__main__":
    native_rows()
    reports()
    change_of_field()
