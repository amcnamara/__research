"""From printed signed triples to a degree-three binary Hall refutation.

The sole input to compile_hall is the order of the actual signed clauses.
The terminal certificate contains gate descriptions and arithmetic on old
lines. No chart, menus, local promises or lifted witness go to its verifier.
"""
from collections import Counter
from itertools import combinations

from checking_every_gate_on_the_exclusive_choice_pin import grouped
from counting_holes_by_binary_gates_on_the_signed_words import (
    Trace, Span, ZERO, ONE, bit, total, times, degree, corner, positions, products)
from local_prime_equations_for_a_first_public_prism_pair import pins
from matching_the_affine_syndromes_of_hidden_choice_blocks import (
    acquire, add, choices, match, data, finest, local_rows,
    polar, pullback, right_inverse, roots, solver, thin, units, values)
from counting_holes_by_binary_gates_on_the_signed_words import add as plus, conv, splits


class Logged(Trace):
    def __init__(self, rows):
        super().__init__(rows,3)
        self.recipe = {}

    def prove(self,target,*pieces):
        fresh = target not in self.lines
        p = super().prove(target,*pieces)
        if fresh:
            self.recipe[target] = [t if isinstance(t,tuple) else (t,ONE)
                                   for t in pieces]
        return p

    def certificate(self, rows, goals=None):
        if goals is None:
            assert ONE in self.recipe
        else:
            assert goals and all(p in self.lines for p in goals)
        base = [ZERO] + [corner(r) for r in list(rows)+self.new_rows]
        base += [bit(i)^times(bit(i),bit(i)) for i in sorted(self.depth)]
        pos = {p:i for i,p in enumerate(base)}
        need = {ONE} if goals is None else set(goals)
        for p in reversed(self.recipe):
            if p in need and p not in pos:
                need.update(q for q,t in self.recipe[p] if t)
        steps = []
        for p,terms in self.recipe.items():
            if p in pos or p not in need:
                continue
            steps.append([(pos[q],sorted(t)) for q,t in terms if t])
            pos[p]=len(base)+len(steps)-1
        result = dict(gates=self.gates,pad=self.pad,steps=steps)
        if goals is None:
            assert pos[ONE]==len(base)+len(steps)-1
        else:
            result['outputs'] = [pos[p] for p in goals]
        return result


def prepare(proof, printed, span=Span):
    """Recover unsigned primary positions in the public parser order."""
    fixed = pins(printed)
    pools={}
    for row in printed:
        pools.setdefault(tuple(sorted(map(abs,row))),set()).add(tuple(sorted(row)))
    pads=[]
    for i,v in sorted(fixed.items()):
        pad = -i if v else i
        pads.append(pad)
        group=next(M for names,M in pools.items() if len(M)==7 and i in names)
        proof.prove(bit(pad),*(corner(r) for r in sorted(group) if -pad in r))
    proof.pad=pads[0]
    for row in printed:
        p = [x for x in row if abs(x) in fixed]
        if len(p)==1 and (p[0]>0)!=fixed[abs(p[0])]:
            a,b = [x for x in row if x!=p[0]]
            q = times(bit(-a),bit(-b))
            proof.prove(q,corner(row),(bit(p[0]),q))
    groups = grouped(printed,fixed)
    links = set(map(frozenset,groups[2]))
    defs = []
    for row in sorted(groups[3]):
        c, = [x for x in row if all(frozenset((-x,-y)) in links for y in row if x!=y)]
        a,b = [-x for x in row if x!=c]
        defs.append((a,b,c))
    keys = sorted({abs(i) for a,b,c in defs for i in (a,b)})
    S=span(proof,keys)
    for a,b,c,d in sorted(groups['xor']):
        S.reduce(proof.xor_line(a,b,-c if d else c))
    for a,b,c in defs:
        S.reduce(proof.and_line(a,b,c))
    for a in keys:
        S.reduce(proof.field(a))
    return keys,S,pads


def row_value(ids):
    return total(map(bit,ids))


def equation(f, wire, axis):
    """Produce a local quadratic from the pulled-back physical row."""
    rows = []
    change = []
    target = []
    for m in f:
        support = list(positions(m))
        if not support:
            rows.append(ONE)
            target.append(ONE)
        elif len(support)==1:
            i, = support
            rows.append(axis[i])
            target.append(bit(wire[i]))
            change.append(bit(wire[i])^axis[i])
        else:
            i,j = support
            x,y = bit(wire[i]),bit(wire[j])
            rows.append(times(axis[i],axis[j]))
            target.append(times(x,y))
            change.extend(((x^axis[i],y),(y^axis[j],axis[i])))
    return total(rows), total(target), change


class Closure:
    """Formal degree-three PC on the proved local coordinates."""
    def __init__(self, proof, wire, equations):
        self.proof=proof
        self.piv={}
        todo=equations+[proof.field(i) for i in wire]
        while todo:
            row=todo.pop()
            v,path=self.reduce(row)
            if not v:
                continue
            self.piv[self.lead(v)]=proof.prove(v,row,*path)
            if degree(v)<=2:
                for i in wire:
                    todo.append(proof.prove(times(v,bit(i)),(v,bit(i))))

    @staticmethod
    def lead(p):
        return max(p,key=lambda x:(len(x),x))

    def reduce(self,p):
        v=p
        path=[]
        while v:
            q=self.piv.get(self.lead(v))
            if not q:
                break
            path.append(q)
            v^=q
        return v,path

    def demand(self,row):
        v,path=self.reduce(row)
        assert not v, ('unproved',row,v)
        return self.proof.prove(row,*path)


def parity(a,b):
    return (a&b).bit_count()%2


def alignment(n,F):
    """Repeat just the linear maps of choices to retain the support bases."""
    table = choices(n,F)
    if table is None:
        return None
    menus,y,back = table
    if back is None:
        return None
    origin = roots(menus)
    if not origin:
        return None
    centers,labels = origin
    F,word,_ = data(n,F)
    parts = finest(n,thin(n,[polar(f) for f in F]))
    U = [a for group in parts for a in group]
    rels = solver([word(polar(f)) for f in F])[1]
    A=[add(F,q) for q in rels]
    H=[add(A,z>>len(U)) for z in solver(U+[sum(f) for f in A])[1]]
    assert y==values(H,0)
    lift=right_inverse(n,U)
    cols=[values(H,lift(1<<i))^y for i in range(len(U))]
    for c in centers:
        y^=c
    target=solver(labels)[0](y)
    if target is None:
        return None
    required=[x for i,x in enumerate(labels) if target>>i&1]
    sets=[{x^c for x in M} for M,c in zip(menus,centers)]
    _,cut=match(sets,required)
    if cut is None:
        return None
    Q,N=cut
    assert len(Q)==len(N)+1 and N
    assert set(N)=={j for j,M in enumerate(sets) if M.intersection(Q)}
    dual=solver([sum(parity(x,e)<<i for i,x in enumerate(labels)) for e in units(len(H))])[0]
    directions=[dual(1<<labels.index(d)) for d in Q]
    assert all(d is not None and parity(d,y)==1 for d in directions)
    return parts,lift,cols,centers,directions,N,len(required),sets,Q


def new_indicator(proof,pads,terms,b):
    """Always allocate a separate output, including on an empty incidence."""
    used=list(terms)
    if len(used)<2:
        used+=pads[:2-len(used)]
    if b:
        used[0]=-used[0]
    code=proof.xor(used)
    proof.prove(bit(code)^row_value(terms)^(ONE if b else ZERO),
                bit(code)^row_value(used),*(bit(i) for i in pads[:max(0,2-len(terms))]))
    return code


def indicators(proof,printed,n,F,view):
    parts,lift,cols,centers,directions,N,_,sets,Q=view
    keys,S,pads=prepare(proof,printed)
    assert len(keys)==n
    all_rows=[[] for _ in Q]
    all_proofs=[[] for _ in Q]
    certificates={}
    off=0
    stats=Counter()
    m=len(N)
    for j,B in enumerate(parts):
        s=len(B)
        sources=[[keys[i] for i in positions(a)] for a in B]
        axis=[row_value(names) for names in sources]
        wire=[proof.xor(names) for names in sources]
        assert len(set(map(abs,wire)))==s
        equations=[]
        for row in local_rows(n,F,B):
            f=pullback(s,row,lambda x:lift(x<<off))
            g,t,change=equation(f,wire,axis)
            S.reduce(g,True)
            equations.append(proof.prove(t,g,*change))
        close=Closure(proof,wire,equations)
        stats['axes']+=s
        stats['local_pivots']+=len(close.piv)
        raw=[]
        names=[]
        for a,d in enumerate(directions):
            pos=[i for i in range(s) if parity(d,cols[off+i])]
            b=parity(d,centers[j])
            f=row_value(wire[i] for i in pos)^(ONE if b else ZERO)
            g=total(axis[i] for i in pos)^(ONE if b else ZERO)
            all_rows[a].append(g)
            proof.prove(f^g,*(bit(wire[i])^axis[i] for i in pos))
            if Q[a] not in sets[j]:
                close.demand(f)
                stats['absent']+=1
            if j in N:
                z=new_indicator(proof,pads,[wire[i] for i in pos],b)
                all_proofs[a].append(proof.prove(bit(z)^g,bit(z)^f,f^g))
                names.append(z)
                raw.append(f)
            else:
                all_proofs[a].append(proof.prove(g,f^g,f))
        if j in N:
            for i,h in combinations(range(m+1),2):
                a,b=bit(names[i]),bit(names[h])
                med=close.demand(times(raw[i],raw[h]))
                proof.prove(times(a,b),med,(a^raw[i],b),(b^raw[h],raw[i]))
                stats['pairs']+=1
            certificates[j]=names
        off+=s
    for i in range(m+1):
        g=ONE^total(all_rows[i])
        S.reduce(g,True)
        proof.prove(ONE^row_value(certificates[j][i] for j in N),g,*all_proofs[i])
    return [v for j in N for v in certificates[j]],dict(stats)


def reject(proof,X,k):
    """Every one of k+1 labels has a derived odd sum over k holes."""
    Q=products(proof,X,k,k)
    for i in range(k+1):
        b=Q[i,i]
        row=[bit(X[(k+1)*j+i]) for j in range(k)]
        proof.prove(b[0], (ONE^total(row),b[0]), *(times(b[0],x) for x in row))
        if i:
            a,c=Q[0,i-1],Q[0,i]
            rule=plus(c,conv(a,b))
            for d in range(i+1):
                proof.prove(c[d],rule[d],*((a[u],b[v]) if u<i else (b[v],a[u])
                                           for u,v in splits(a,b,d)))
    c=Q[0,k]
    return proof.prove(ONE, ONE^total(c),*c)


def compile_hall(rows):
    """Called on a signed file. Return None outside a witnessed Hall cut."""
    rows=tuple(map(tuple,rows))
    if not rows or any(len(r)!=3 or len(set(map(abs,r)))!=3 or 0 in r for r in rows):
        return
    # Canonical numbering avoids bit shifts proportional to an external ID.
    index={x:i+1 for i,x in enumerate(sorted({abs(v) for row in rows for v in row}))}
    rows=tuple(tuple(index[abs(v)] if v>0 else -index[abs(v)] for v in row) for row in rows)
    parsed=acquire(rows)
    if parsed is None:
        return
    n,F,_,_,_=parsed
    view=alignment(n,F)
    if not view:
        return
    if not pins(rows):
        return
    proof=Logged(rows)
    X,stats=indicators(proof,rows,n,F,view)
    m=len(view[5])
    reject(proof,X,m)
    stats.update(places=len(view[0]),required=view[6],cut=(m+1,m),
                 depth=max(proof.depth.values()),gates=dict(proof.kind),
                 definitions=len(proof.new_rows),all_operations=proof.steps)
    return proof.certificate(rows),stats
