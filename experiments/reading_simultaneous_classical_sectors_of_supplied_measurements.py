"""Recover perfect classical sectors and round an explicitly given near-optimal quantum measurement game."""

from itertools import product
from math import lcm

from sympy import ImmutableMatrix as IM, Matrix, Rational, eye, zeros


def independent_equations(rows):
    if not rows:
        return ()
    _,pivots=Matrix(rows).T.rref()
    return tuple(rows[j] for j in pivots)


def common_sectors(measurements):
    """All local deterministic outcome tables and their exact rational multiplicities."""
    first=next(iter(next(iter(measurements.values())).values()))
    dimension=first.rows
    identity=eye(dimension)
    kinds=set()
    states=[()]
    for outcomes in measurements.values():
        effects=frozenset(IM(p) for p in outcomes.values() if p!=zeros(dimension))
        if effects in kinds:
            continue
        kinds.add(effects)
        children=[]
        for p in effects:
            constraints=tuple(tuple(row) for row in (p-identity).tolist())
            for rows in states:
                basis=independent_equations(rows+constraints)
                if len(basis)<dimension:
                    children.append(basis)
        states=children
        if not states:
            break
    answer=[]
    for rows in states:
        basis=Matrix(rows).nullspace() if rows else [identity[:,i] for i in range(dimension)]
        v=basis[0]
        table={}
        for q,effects in measurements.items():
            labels=[a for a,p in effects.items() if p*v==v]
            if len(labels)!=1:
                raise ValueError("the supplied effects do not give a unique certain outcome")
            table[q]=labels[0]
        answer.append((table,len(basis),v))
    return answer


def old_word_sectors(operators):
    # Equal named observables share a measurement and can be expanded after the computation.
    keys={v:IM(a) for v,a in operators.items()}
    unique={op for op in keys.values()}
    ident=eye(next(iter(unique)).rows)
    effects={op:{0:(ident+op)/2,1:(ident-op)/2} for op in unique}
    return [({v:t[op] for v,op in keys.items()},mult,vec) for t,mult,vec in common_sectors(effects)]


def strictly_positive(matrix):
    """Check positive leading minors with fraction-free symmetric elimination."""
    n=matrix.rows
    entries=matrix.tolist()
    common=lcm(*(int(Rational(x).q) for row in entries for x in row))
    a=[[int(common*x) for x in row] for row in entries]
    previous=1
    for k in range(n):
        pivot=a[k][k]
        if pivot<=0:
            return False
        for i in range(k+1,n):
            for j in range(i,n):
                v=(pivot*a[i][j]-a[k][i]*a[k][j])//previous
                a[i][j]=a[j][i]=v
        previous=pivot
    return True


def near_ground_density(h,precision):
    """Return a rational density of energy at most lambda_min(h) + precision, for 0 <= h <= I."""
    dim=h.rows
    precision=Rational(precision)
    if precision<=0 or h.cols!=dim or h!=h.T:
        raise ValueError("expected a symmetric rational game cost and positive tolerance")
    ident=eye(dim)
    lo,hi=Rational(-1),Rational(1)
    while dim*(hi-lo)>precision:
        mid=(lo+hi)/2
        shifted=h-mid*ident
        if strictly_positive(shifted):
            lo=mid
        else:
            hi=mid
    # The lower endpoint stays strictly below the least eigenvalue, including at an exact dyadic root.
    resolvent=(h-lo*ident).inv()
    return resolvent/resolvent.trace(),(lo,hi)


def rational_gram(effect):
    """Factor a real rational positive semidefinite effect as a sum of rational row squares."""
    residual=Matrix(effect)
    rows=[]
    while any(residual):
        pivot=next((i for i,p in enumerate(residual.diagonal()) if p>0),None)
        if pivot is None:
            raise ValueError("a nonzero positive semidefinite residual needs a positive diagonal")
        p=residual[pivot,pivot]
        direction=residual[:,pivot]/p
        numerator,denominator=map(int,p.as_numer_denom())
        units=numerator*denominator
        for i in range(units.bit_length()):
            if units & (1<<i):
                row=(Rational(1<<(i//2),denominator)*direction).T
                rows.extend([row]*(1+(i%2)))
        residual-=p*direction*direction.T
    return Matrix.vstack(*rows) if rows else zeros(0,effect.cols)


def common_dilation(measurements):
    """Realize all supplied rational POVMs projectively on one polynomial-size rational space."""
    stacks={}
    for q,effects in measurements.items():
        pieces=[(label,rational_gram(effect)) for label,effect in effects.items()]
        v=Matrix.vstack(*(p for _,p in pieces))
        if v.T*v!=eye(v.cols):
            raise ValueError("measurements must sum to the identity")
        stacks[q]=(v,[a for a,p in pieces for _ in range(p.rows)])
    size=max(v.rows for v,_ in stacks.values())
    result={}
    for q,(v,labels) in stacks.items():
        d=v.cols
        v=v.col_join(zeros(size-v.rows,d))
        reflection=zeros(d).row_join(v.T).col_join(v.row_join(eye(size)-v*v.T))
        first=next(iter(measurements[q]))
        partition=[first]*d+labels+[first]*(size-len(labels))
        result[q]={}
        for a in measurements[q]:
            rows=[i for i,label in enumerate(partition) if label==a]
            block=reflection.extract(rows,range(d+size))
            result[q][a]=block.T*block
    return result


def conditional_effects(measurements,order,checks):
    """Precompute the cost effects for all scan prefixes, retaining only earlier tested outcomes."""
    dimension=next(iter(measurements[order[0]].values())).rows
    ident=eye(dimension)
    stages=[[] for _ in range(len(order)+1)]
    index={q:i for i,q in enumerate(order)}
    for (q,s),price in checks.items():
        names=tuple(sorted({q,s},key=index.__getitem__))
        indices=(names.index(q),names.index(s))
        values={}
        for bits in product(*(measurements[x] for x in names)):
            values[bits]=price.get(tuple(bits[i] for i in indices),0)*ident
        known=names
        for k in range(len(order),-1,-1):
            stages[k].append((known,values))
            if k==0:
                break
            z=order[k-1]
            next_values={}
            if known and z==known[-1]:
                known=known[:-1]
                for past in product(*(measurements[x] for x in known)):
                    next_values[past]=sum((p*values[past+(a,)]*p for a,p in measurements[z].items()),
                                          zeros(dimension))
            else:
                for past,effect in values.items():
                    next_values[past]=sum((p*effect*p for p in measurements[z].values()),zeros(dimension))
            values=next_values
    return stages


def deterministic_read(measurements,order,checks,rho):
    """Resolve every outcome by conditional expectation of the final, actual two-question cost."""
    stages=conditional_effects(measurements,order,checks)
    table={}
    def cost(stage,state):
        total=sum((values[tuple(table[q] for q in names)] for names,values in stages[stage]),zeros(rho.rows))
        return (state*total).trace()/state.trace()
    initial=cost(0,rho)
    previous=initial
    for k,q in enumerate(order,1):
        chosen=None
        for a,p in measurements[q].items():
            candidate=p*rho*p
            if not candidate.trace():
                continue
            table[q]=a
            value=cost(k,candidate)
            if chosen is None or value<chosen[0]:
                chosen=(value,a,candidate)
        if chosen is None:
            raise ValueError("the measurement has no positive-probability outcome")
        previous,a,rho=chosen
        table[q]=a
    actual=sum(prices.get((table[q],table[s]),0) for (q,s),prices in checks.items())
    assert actual==previous and actual<=initial
    return table,initial,actual
