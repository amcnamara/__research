"""Construct Pauli observables for a signed binary parity system by central phase elimination."""

from itertools import combinations, product

from forest_phase_characters import echelon as affine_echelon
from rounding_linear_assignments_on_signed_literals import echelon, reduce_form
from rounding_named_pauli_clause_measurements import draw_word, multiply, ordinary_loss, symplectic, y_count


def support(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b


def evaluate_mod4(pair,low,high):
    a,b=pair
    return ((a&low).bit_count()+2*((a&high).bit_count()+(b&low).bit_count()))%4


def solve_mod4(equations):
    """Two bit masks store the low and high coefficient bits of a row over Z/4."""
    rows=list(dict.fromkeys((a,b,t%4) for a,b,t in equations))
    pivots=[]
    while True:
        index=next((j for j,(a,_,_) in enumerate(rows) if a),None)
        if index is None:
            break
        a,b,t=rows.pop(index)
        p=a&-a
        if b&p:
            b^=a
            t=-t%4
        pivots.append((p,a,b,t))
        new=[]
        for c,d,v in rows:
            n=(int(bool(c&p))+2*int(bool(d&p)))%4
            if n:
                l=a if n%2 else 0
                h=(a^b if n==1 else a if n==2 else b)
                d^=h^(c&l)
                c^=l
                v=(v-n*t)%4
            if c or d or v:
                new.append((c,d,v))
        rows=new
    if any(t%2 for _,_,t in rows):
        return None
    basis=affine_echelon((b,t//2) for _,b,t in rows)
    if basis is None:
        return None
    low=high=0
    for i,(row,target) in sorted(basis.items()):
        if (row&low).bit_count()%2!=target:
            low|=1<<i
    for p,a,b,t in reversed(pivots):
        value=(t-evaluate_mod4((a,b),low,high))%4
        if value&1:
            low|=p
        if value&2:
            high|=p
    return low,high


def symplectic_generators(rows):
    """Realize the supplied alternating commutator form on exactly half its rank many qubits."""
    rows=list(rows)
    xs=[0]*len(rows)
    zs=[0]*len(rows)
    k=0
    while any(rows):
        i=next(i for i,w in enumerate(rows) if w)
        j=next(support(rows[i]))
        x,z=rows[j],rows[i]
        for h in range(len(rows)):
            if (x>>h)&1:
                xs[h]|=1<<k
                rows[h]^=z
            if (z>>h)&1:
                zs[h]|=1<<k
                rows[h]^=x
        k+=1
    return k,[(x<<k)|z for x,z in zip(xs,zs)]


def full_literal_parities(clauses):
    return [(tuple(abs(v) for v in row),1^(sum(v<0 for v in row)%2)) for row in clauses]


def selected_literal_parities(clauses,masks):
    if len(masks)!=len(clauses) or any(not 1<=a<=7 for a in masks):
        raise ValueError("expected one nonempty three-bit literal mask per clause")
    return full_literal_parities([tuple(row[j] for j in support(mask)) for row,mask in zip(clauses,masks)])


def quotient_labels(names,relations):
    index={v:i for i,v in enumerate(names)}
    quot=echelon(sum(1<<index[v] for v in scope) for scope,_ in relations)
    free=[i for i in range(len(names)) if i not in quot]
    labels={}
    for v in names:
        reduced=reduce_form(1<<index[v],quot)
        labels[v]=sum(((reduced>>i)&1)<<j for j,i in enumerate(free))
    return labels,len(free)


def infer(clauses,relations=None,*,real=False):
    """Produce a compressed Hermitian Pauli system, or certify no solution for these parities.

    The 'real' option produces real matrices, using at most one extra qubit after compression.
    """
    if not clauses or any(len(row)!=3 or len(set(map(abs,row)))!=3 or 0 in row for row in clauses):
        raise ValueError("expected a nonempty proper ternary formula")
    relations=full_literal_parities(clauses) if relations is None else relations
    relations=set((tuple(sorted(scope)),bit) for scope,bit in relations)
    names=sorted({abs(v) for row in clauses for v in row})
    known=set(names)
    if any(len(set(scope))!=len(scope) or not set(scope)<=known or bit not in (0,1)
           for scope,bit in relations):
        raise ValueError("invalid binary parity on the named sites")
    n=len(names)
    index={v:i for i,v in enumerate(names)}
    labels,k=quotient_labels(names,relations)
    pairs=list(combinations(range(k),2))
    comm_index={p:n+j for j,p in enumerate(pairs)}
    def cocycle(left,right):
        return sum(1<<comm_index[j,i] for i in support(left) for j in support(right) if j<i)
    rows=[]
    for v,l in labels.items():
        p=1<<index[v]
        rows.append((0,p^cocycle(l,l),0))
    neighbors={tuple(sorted((abs(v),abs(w)))) for row in clauses for v,w in combinations(row,2)}
    neighbors.update(pair for scope,_ in relations for pair in combinations(sorted(scope),2))
    for v,w in sorted(neighbors):
        a,b=labels[v],labels[w]
        rows.append((0,cocycle(a,b)^cocycle(b,a),0))
    for scope,bit in sorted(relations):
        accumulated=term=0
        for v in scope:
            term^=cocycle(accumulated,labels[v])
            accumulated^=labels[v]
        assert not accumulated
        rows.append((sum(1<<index[v] for v in scope),term,2*bit))
    solution=solve_mod4(rows)
    if solution is None:
        return None
    low,high=solution
    assert all(evaluate_mod4((a,b),low,high)==t for a,b,t in rows)
    comm=[0]*k
    for pair,j in comm_index.items():
        if low&(1<<j):
            a,b=pair
            comm[a]|=1<<b
            comm[b]|=1<<a
    width,generators=symplectic_generators(comm)
    result={}
    for v,l in labels.items():
        phase=((low>>index[v])&1)+2*((high>>index[v])&1)
        p=0
        for j in support(l):
            phase+=multiply(p,generators[j],width)
            p^=generators[j]
        assert phase%2==0
        result[v]=p,(phase//2)%2
    if real and any(y_count(p,width)%2 for p,_ in result.values()):
        # P tensor Y on imaginary Hermitian strings, P tensor I on real ones.
        d=1<<width
        real_result={}
        for v,(p,sign) in result.items():
            x,z=divmod(p,d)
            h=y_count(p,width)%2
            real_result[v]=(((2*x+h)<<(width+1))|(2*z+h),sign)
        return width+1,real_result
    return width,result


def infer_within(clauses,relations,qubits):
    """Exact width cap, in time poly(input) times 4^(qubits * unsigned nullity)."""
    if qubits<0:
        raise ValueError("negative width")
    relations=list(relations)
    unconstrained=infer(clauses,relations)
    if unconstrained is None or unconstrained[0]<=qubits:
        return unconstrained
    names=sorted(unconstrained[1])
    index={v:i for i,v in enumerate(names)}
    labels,k=quotient_labels(names,relations)
    neighbors={tuple(sorted((abs(v),abs(w)))) for row in clauses for v,w in combinations(row,2)}
    neighbors.update(pair for scope,_ in relations for pair in combinations(sorted(scope),2))
    for images in product(range(1<<(2*qubits)),repeat=k):
        directions={}
        for v,l in labels.items():
            p=0
            for j in support(l):
                p^=images[j]
            directions[v]=p
        if any(symplectic(directions[a],directions[b],qubits) for a,b in neighbors):
            continue
        eqs=[]
        for scope,bit in relations:
            p=phase=mask=0
            for v in scope:
                phase+=multiply(p,directions[v],qubits)
                p^=directions[v]
                mask|=1<<index[v]
            assert not p and phase%2==0
            eqs.append((mask,bit^(phase//2%2)))
        basis=affine_echelon(eqs)
        if basis is None:
            continue
        signs=0
        for j,(mask,bit) in sorted(basis.items()):
            if (mask&signs).bit_count()%2!=bit:
                signs|=1<<j
        return qubits,{v:(p,(signs>>index[v])&1) for v,p in directions.items()}
    return None


def verify(clauses,relations,width,operators):
    for row in clauses:
        if any(symplectic(operators[abs(v)][0],operators[abs(w)][0],width) for v,w in combinations(row,2)):
            return False
    for scope,target in relations:
        if any(symplectic(operators[v][0],operators[w][0],width) for v,w in combinations(scope,2)):
            return False
        p=phase=0
        for v in scope:
            q,sign=operators[v]
            phase+=2*sign+multiply(p,q,width)
            p^=q
        if p or phase%4!=2*target:
            return False
    return True


def passing_word(clauses,rng,*,masks=None,attempts=70):
    from rounding_an_almost_commuting_pauli_clause_table import cover_word
    constraints=full_literal_parities(clauses) if masks is None else selected_literal_parities(clauses,masks)
    field=infer(clauses,constraints)
    if field is None:
        return None
    width,operators=field
    if width<=5:
        for _ in range(attempts):
            word=draw_word(operators,width,rng)
            if 32*ordinary_loss(clauses,word)<3*len(clauses):
                return word
    word,_,_,_=cover_word(clauses,width,operators)
    return word if 32*ordinary_loss(clauses,word)<3*len(clauses) else None


def passing_printed_word(printed,rng,*,attempts=70):
    from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
    from recovering_signed_five_row_paths import recover_printed_junctions
    clauses,decorated,mapping=recover_printed_junctions(printed)
    word=passing_word(clauses,rng,attempts=attempts)
    if word is None:
        return None
    full=lift_named_word(clauses,word,decorated)
    named={abs(v):full[u]^(v<0) for u,v in mapping.items()}
    if ordinary_loss(printed,named)!=ordinary_loss(clauses,word):
        raise ArithmeticError("the emitted word changed its failure count on the received native rows")
    return named
