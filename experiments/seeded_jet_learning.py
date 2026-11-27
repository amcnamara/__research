"""Direct finite checks for the seeded 3-CNF hidden-jet learner."""
from itertools import combinations, product
from random import Random


def submasks(mask,limit):
    sites = [i for i in range(mask.bit_length()) if mask>>i&1]
    for k in range(min(len(sites),limit)+1):
        for t in combinations(sites,k):
            yield sum(1<<i for i in t)


def meet(a,b):
    m,x = a
    k,y = b
    if (x^y)&m&k:
        return None
    return m|k,x|y


def incube(w,C):
    return w&C[0] == C[1]


def words(n,C):
    m,x = C
    return (x^v for v in submasks(((1<<n)-1)^m,n))


def restrict(F,C):
    m,x = C
    return [(k&~m,y&~m) for k,y in F if not ((x^y)&k&m)]


def accepted(F,w):
    return not any(incube(w,c) for c in F)


def jet(terms,w):
    v=0
    for (m,x),coeff in terms:
        bad=(w^x)&m
        v ^= sum((s&m)==bad and (s&~m&w)==(s&~m) for s in coeff)%2
    return v


def slices(terms,D):
    options=[]
    for (m,x),_ in terms:
        vals=[(m,x^s) for s in submasks(m,D)]
        vals += [(s,(x^s)&s) for s in submasks(m,D+1) if s.bit_count()==D+1]
        options.append(vals)
    for cs in product(*options):
        C=(0,0)
        for k in cs:
            C=meet(C,k)
            if C is None:
                break
        if C is not None:
            yield C


def poly_hit(n,C,D,f):
    m,x=C
    for a in submasks(((1<<n)-1)^m,D):
        if f(x^a):
            return x^a
    return None


def two_sat_model(n,G,C):
    # Literal node 2*i+b means the bit value b is true.
    def consistent(pins):
        adjacency=[{i} for i in range(2*n)]
        clauses=G+[(1<<i,(1<<i) if not (pins[1]>>i&1) else 0)
                   for i in range(n) if pins[0]>>i&1]
        for m,x in clauses:
            lits=[2*i+int(not (x>>i&1)) for i in range(n) if m>>i&1]
            if not lits:
                return False
            l,r=lits[0],lits[-1]
            adjacency[l^1].add(r)
            adjacency[r^1].add(l)
        for k in range(2*n):
            for row in adjacency:
                if k in row:
                    row.update(adjacency[k])
        return not any(i^1 in adjacency[i] and i in adjacency[i^1] for i in range(0,2*n,2))
    if not consistent(C):
        return None
    m,x=C
    for i in range(n):
        if not (m>>i&1):
            m |= 1<<i
            if not consistent((m,x)):
                x |= 1<<i
    return x


def two_sat_hit(n,G,C,D,p):
    H=restrict(G,C)
    assert all(m.bit_count()<=2 for m,_ in H)
    if poly_hit(n,C,D,p) is None:
        return None
    b=C[1] if accepted(H,C[1]) else two_sat_model(n,H,C)
    if b is None:
        return None
    rules=[(m,(x^b)&m) for m,x in H]
    free=((1<<n)-1)^C[0]
    for s in submasks(free,D):
        old=None
        while old!=s:
            old=s
            for mask,t in rules:
                if mask.bit_count()==2 and t.bit_count()==1 and s&t:
                    s |= mask^t
        v=b^s
        if accepted(H,v) and p(v):
            return v
    return None


def equivalence(n,F,terms,D,seeds,moves):
    g=lambda w: jet(terms,w)
    for v in seeds:
        if not g(v):
            return v
    parts=list(slices(terms,D))
    for clause in F:
        for C in parts:
            P=meet(clause,C)
            if P is not None:
                h=poly_hit(n,P,D,g)
                if h is not None:
                    return h
    boxes=set()
    def cover(C):
        if poly_hit(n,C,D,g) is None:
            return
        H=restrict(F,C)
        if not H:
            boxes.add(C)
            return
        mask=0
        matching=0
        for k,_ in H:
            assert k
            if not mask&k:
                mask|=k
                matching+=1
        assert matching<=D
        for v in submasks(mask,n):
            cover(meet(C,(mask,v)))
    for C in parts:
        cover(C)
    for m,x in boxes:
        for a in [0]+moves:
            B=(m,x^(a&m))
            for C in parts:
                P=meet(B,C)
                if P is not None:
                    v=two_sat_hit(n,F,P,D,lambda u: 1^g(u))
                    if v is not None:
                        return v
    return None


def candidate_centers(n,truth,w,b,t):
    """Actual contraction and pure residual probes used by SJ-LEARN."""
    allbits=(1<<n)-1
    found=set()
    for contracted in submasks(allbits,b):
        sites=[1<<i for i in range(n) if contracted>>i&1]
        for lines in product((1,2,3),repeat=len(sites)):
            testvals=[u for u in submasks(contracted,n)
                      if all(c>>(bool(u&i))&1 for c,i in zip(lines,sites))]
            def evaluate(v):
                return sum(truth(v^u) for u in testvals)%2
            rest=allbits^contracted
            for flips in submasks(rest,t):
                v=(w&rest)^flips
                if not evaluate(v):
                    continue
                fixed=sum(s for s in [1<<i for i in range(n)] if s&rest and not evaluate(v^s))
                for dom in submasks(contracted,n):
                    for val in submasks(dom,n):
                        mask=fixed|dom
                        x=(v&fixed)|val
                        if ((x^w)&mask).bit_count()<=t:
                            found.add((mask,x))
    return found


def test():
    rng=Random(710)
    n=5
    moves=[1<<i for i in range(n)]
    cases=0
    for k in range(450):
        F=[]
        for _ in range(rng.randrange(1,9)):
            m=sum(1<<i for i in rng.sample(range(n),rng.randrange(1,4)))
            F.append((m,rng.randrange(1<<n)&m))
        if k%3==0:
            F=[(m,m) for m,_ in F]
        points={v for v in range(1<<n) if accepted(F,v)}
        seeds=[]
        unseen=set(points)
        while unseen:
            v=min(unseen)
            seeds.append(v)
            work=[v]
            unseen.remove(v)
            while work:
                x=work.pop()
                for a in moves:
                    if x^a in unseen:
                        unseen.remove(x^a)
                        work.append(x^a)
        D=rng.randrange(3)
        terms=[]
        for _ in range(rng.randrange(1,4)):
            m=rng.randrange(1<<n)
            x=rng.randrange(1<<n)&m
            coeff=[u for u in submasks((1<<n)-1,D) if rng.randrange(4)==0]
            terms.append(((m,x),coeff))
        # Supply exactly matching hypotheses as well as under/over and mixed cases.
        if k%5==0:
            D=0
            terms=[(((1<<n)-1,v),[0]) for v in points]
            if len(terms)>6:
                continue
        mismatch={v for v in range(1<<n) if jet(terms,v)!=int(v in points)}
        hit=equivalence(n,F,terms,D,seeds,moves)
        assert (hit in mismatch) if mismatch else (hit is None)
        cases+=1
    return cases


def closure_cases():
    rng=Random(119)
    n=7
    tests=0
    for _ in range(300):
        G=[]
        for _ in range(9):
            m=sum(1<<i for i in rng.sample(range(n),rng.randrange(1,3)))
            G.append((m,rng.randrange(1<<n)&m))
        for d in range(4):
            coeff=[s for s in submasks((1<<n)-1,d) if rng.randrange(5)==0]
            P=lambda w: sum(w&s==s for s in coeff)%2
            hit=two_sat_hit(n,G,(0,0),d,P)
            truth=[w for w in range(1<<n) if P(w) and accepted(G,w)]
            assert (hit in truth) if truth else (hit is None)
            tests+=1
    return tests


def learn_cases():
    rng=Random(668)
    n=6
    count=0
    for _ in range(40):
        m=rng.randrange(1<<n)
        x=rng.randrange(1<<n)&m
        d=1
        coeff=[s for s in submasks((1<<n)-1,d) if rng.randrange(2)]
        if not coeff:
            coeff=[0]
        t=[((m,x),coeff)]
        truth=lambda w: jet(t,w)
        seed=next(v for v in range(1<<n) if truth(v))
        assert (m,x) in candidate_centers(n,truth,seed,d,d)
        count+=1
    return count


def remote_frontier():
    # The unplanted model lies 60 flips from the named zero word, but is
    # adjacent to the far corner of the known valid cube. Only width-two
    # implication-graph instances are used to find it.
    n=60
    allbits=(1<<n)-1
    F=[(1|(1<<i),1) for i in range(1,n)]
    base=[((1,0),[0])]
    moves=[1<<i for i in range(n)]
    hit=equivalence(n,F,base,0,[0],moves)
    assert hit==allbits
    candidate=base+[((allbits,allbits),[0])]
    assert equivalence(n,F,candidate,0,[0],moves) is None
    return hit.bit_count()


def horn_cases():
    rng=Random(133747)
    n=7
    count=0
    for _ in range(250):
        # Each rule is a premise set and either one consequent or no consequent.
        rules=[(rng.randrange(1<<n),rng.choice([0]+[1<<i for i in range(n)]))
               for _ in range(rng.randrange(1,12))]
        d=rng.randrange(4)
        coeff=[s for s in submasks((1<<n)-1,d) if rng.randrange(4)==0]
        p=lambda w: sum(w&s==s for s in coeff)%2
        def valid(w):
            return all(w&a!=a or w&b for a,b in rules)
        positive=any(valid(w) and p(w) for w in range(1<<n))
        found=False
        for mask in submasks((1<<n)-1,d):
            old=None
            while mask!=old:
                old=mask
                for a,b in rules:
                    if mask&a==a:
                        mask|=b
            found |= bool(valid(mask) and p(mask))
        assert positive==found
        count+=1
    return count


if __name__=="__main__":
    print("Known-jet equivalence checks against exact CNF membership:",test())
    print("Bounded-degree 2-CNF closure tests:",closure_cases())
    print("Actual hidden-center recovery from contraction probes:",learn_cases())
    print("Hamming distance to the recovered remote model:",remote_frontier())
    print("Horn least-model polynomial witnesses:",horn_cases())
