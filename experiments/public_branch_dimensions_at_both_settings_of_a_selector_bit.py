"""Pin one Boolean variable, project the whole-slot system and compare both sizes.

The exact small-system entry uses FiberPins and literal unit conflicts.
An independent parser recognizes stars of guarded pigeon systems in permuted
and switched input clauses. Their initial dimensions have a closed formula.
"""
from collections import Counter,defaultdict
from dataclasses import dataclass
from itertools import product

from check_protected_offsets_by_full_binary_prism_tensors import gate_space
from local_prime_equations_for_a_first_public_prism_pair import pins,reduce_rows
from pinning_public_field_lists_through_all_selector_slots import FiberPins
from whole_slot_affine_buckets_for_a_public_selector import restrict,read


def held(row,word):
    return any(word[abs(i)]==int(i>0) for i in row)


def matrix_problem(clauses,d):
    """Include every conflicting pair detected by Boolean propagation."""
    sites=sorted({abs(i) for row in clauses for i in row})
    fixed=pins(clauses)
    if fixed is None:
        return None
    groups,clash=gate_space(clauses)
    domains=[{i:b} for i in sites for b in (0,1)]
    for row in clauses:
        scope=sorted(map(abs,row))
        for v in product((0,1),repeat=3):
            r=dict(zip(scope,v))
            if held(row,r):
                domains.append(r)

    def conflict(i,j):
        if clash(i,j):
            return True
        both=domains[i]|domains[j]
        if any(both[x]!=fixed[x] for x in both.keys()&fixed.keys()):
            return True
        return reduce_rows(clauses,both|fixed) is None
    return sites,FiberPins(groups,conflict,d)


def pin(P,assign):
    columns=[0]*P.length
    t=0
    for j,(i,b) in enumerate(sorted(assign.items())):
        columns[i]=1<<j
        t|=b<<j
    return columns,t


def sizes(P,selected,indices):
    def dimension(i,b):
        s=restrict(P,*pin(P,selected|{i:b}))
        return None if s is None else len(s.directions)
    return {i:(dimension(i,0),dimension(i,1)) for i in indices}


def smallest(offers):
    # Compare only bits with both settings still feasible.
    return min(((r,i,b) for i,pair in offers.items() if None not in pair
                for b,r in enumerate(pair)),default=None)


def greedy(clauses,d,cap=1):
    """Full elimination on a public proper formula. None means no verified word."""
    clauses=tuple(map(tuple,clauses))
    if not clauses:
        return {},[]
    data=matrix_problem(clauses,d)
    if not data:
        return None,[]
    sites,P=data
    selected={}
    order=[]
    while True:
        words=read(P,*pin(P,selected),cap)
        if words is not None:
            if not words:
                return None,order
            w={v:words[0][2*j+1] for j,v in enumerate(sites)}
            assert all(held(row,w) for row in clauses)
            return w,order
        best=smallest(sizes(P,selected,range(1,2*len(sites),2)))
        if best is None:
            return None,order
        r,i,b=best
        assert i not in selected
        selected[i]=b
        order.append((sites[i//2],b,r))


def check(condition):
    if not condition:
        raise ValueError("outside the signed star chart")


def key(*lits):
    return tuple(sorted(lits))


@dataclass
class Star:
    q: int
    root: int
    side: dict
    size: dict  # signed literal -> (owner mode, number of colors setting it)

    def dimension(self):
        return (1+len(self.side))*self.q**2

    def offers(self):
        """All variable dimensions within this component, including signs."""
        q=self.q
        B=q*q
        a=sum(t==0 for t in self.side.values())
        b=len(self.side)-a
        def on(k):
            check(1<=k<=q)
            return k-1+q*(q-1-int(k==1))
        def dims(m,k):
            # Compare not seeing this positive literal with seeing it.
            # k=q only for the local mode itself.
            off=self.dimension()-B
            if k!=q:
                off+=on(q-k)+1
            if m==self.root:
                return (a*B if k==q else off,b*B+on(k))
            return off,((a-1)*B+on(k) if self.side[m]==0 else
                        (b-1)*B+on(q)+on(k))
        return {abs(x):dims(m,k)[::1 if x>0 else -1]
                for x,(m,k) in self.size.items()}


def identify(clauses,d):
    """Use only the signed triples. All split, collision and switch edges checked."""
    check(d>=2)
    fixed=pins(clauses)
    check(fixed is not None and len(fixed)==3)
    fixed_rows=[r for r in clauses if set(map(abs,r))==set(fixed)]
    check(len(fixed_rows)==7)
    body=[r for r in clauses if set(map(abs,r))!=set(fixed)]
    folded=reduce_rows(body,fixed)
    check(folded is not None and folded[0]==fixed and len(folded[1])==len(body))
    triples=[r for r in folded[1] if len(r)==3]
    pairs=[key(*r) for r in folded[1] if len(r)==2]
    check(len(triples)+len(pairs)==len(body) and len(set(pairs))==len(pairs))
    touched=defaultdict(list)
    for r in triples:
        for i in r:
            touched[abs(i)].append(r)
    roots={i for i,rows in touched.items() if len(rows)>2}
    check(roots)
    q=len(touched[min(roots)])-1
    check(q>=d*(2*d+1)+2)
    orient={}
    expected=set()
    features={}
    colors={}
    for i in sorted(roots):
        m=-next(x for x in touched[i][0] if abs(x)==i)
        orient[i]=m
        check(len(touched[i])==q+1)
        kmap={m:(m,q)}
        for j,initial in enumerate(touched[i]):
            row=initial
            p=m
            for width in range(q,1,-1):
                check(-p in row)
                x,y=sorted((x for x in row if x!=-p),key=lambda x:len(touched[abs(x)]))
                check(abs(x) not in orient and abs(y) not in orient)
                orient[abs(x)]=x
                orient[abs(y)]=y
                check(len(touched[abs(x)])==1)
                check(len(touched[abs(y)])==1+int(width>2))
                kmap[x]=(m,1)
                kmap[y]=(m,width-1)
                colors[x]=(m,j)
                expected.update((key(-x,p),key(-y,p),key(-x,-y)))
                if width==2:
                    colors[y]=(m,j)
                    break
                other=[r for r in touched[abs(y)] if r!=row]
                check(len(other)==1)
                row,p=other[0],y
        features[m]=kmap
    check(set(orient)==set(touched))
    check(len(triples)==len(roots)*(q+1)*(q-1))
    check(expected<=set(pairs))
    # Each color is a clique containing one atom from each pigeon.
    mates=defaultdict(set)
    mode_edges=[]
    for x,y in set(pairs)-expected:
        if -x in colors and -y in colors:
            mates[-x].add(-y)
            mates[-y].add(-x)
        else:
            check(abs(x) in roots and abs(y) in roots)
            mode_edges.append((x,y))
    left=set(colors)
    while left:
        v=left.pop()
        part={v}|mates[v]
        check(len(part)==q+1 and mates[v]<=left)
        left-=mates[v]
        check({colors[i] for i in part}=={(colors[v][0],j) for j in range(q+1)})
        check(all(mates[i]==part-{i} for i in part))

    degree=Counter(abs(i) for r in mode_edges for i in r)
    stars={orient[i]:{} for i in roots if degree[i]>=2}
    for x,y in mode_edges:
        if degree[abs(x)]==1:
            x,y=y,x
        c,m=orient[abs(x)],orient[abs(y)]
        check(c in stars and y==-m and degree[abs(y)]==1)
        stars[c][m]=int(x==c)
    check(len(stars)+len(mode_edges)==len(roots))
    result=[]
    for c,side in sorted(stars.items()):
        local={i:item for m in (c,*side) for i,item in features[m].items()}
        result.append(Star(q,c,side,local))
    return fixed,result


def root_steps(clauses,d,cap=1):
    """Fast replay through complete component commitments on recognized inputs.

    Return the choices made by the full minimum rule while it finishes
    components at each step. Stop early on a partial component or on a
    non-singleton request for enumeration. No negative inference.
    """
    clauses=tuple(map(tuple,clauses))
    if cap<1 or not clauses:
        raise ValueError("nonempty input and positive cap required")
    try:
        word,stars=identify(clauses,d)
    except ValueError:
        return None,[]
    chosen=[]
    while stars:
        total=sum(s.dimension() for s in stars)
        if total<cap.bit_length():
            return None,chosen
        trials={}
        owner={}
        for i,s in enumerate(stars):
            for v,p in s.offers().items():
                trials[v]=tuple(t+total-s.dimension() for t in p)
                owner[v]=i
        r,v,b=smallest(trials)
        chosen.append((v,b,r))
        s=stars.pop(owner[v])
        if r!=total-s.dimension():
            return None,chosen
        fixed=reduce_rows(clauses,word|{v:b})
        if fixed is None:
            return None,chosen
        word=fixed[0]
        check(all(abs(x) in word for x in s.size))
    if not all(held(row,word) for row in clauses):
        raise ArithmeticError("bad public candidate")
    return word,chosen
