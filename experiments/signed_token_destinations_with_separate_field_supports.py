"""Acquire signed token-to-site alternatives on ordinary source triples.

No position order, shifts, field alphabet, token names or preset matching.
The compatibility promise uses at most one token per site and no extra contacts.
"""
from collections import defaultdict
from itertools import product
from math import prod
from secrets import randbits as fresh

from a_first_public_pair_by_completing_an_unmarked_demand_sum import (
    Selector,check,orient_print,partition_tokens,tell,
)
from near_uniform_protected_syndromes_by_affine_sampling import Field


def at_two_shores(options,*,first=False):
    """Indices occurring in a perfect matching, keeping parallel edges."""
    import networkx as nx
    n=len(options)
    # Iterative augmentations avoid dependence on the Python recursion limit.
    left=[-1]*n
    right=[-1]*n
    for start in range(n):
        queue=[start]
        pred={}
        end=-1
        for a in queue:
            for b,_ in options[a]:
                if b in pred:
                    continue
                pred[b]=a
                if right[b]<0:
                    end=b
                    break
                queue.append(right[b])
            if end>=0:
                break
        check(end>=0)
        while end>=0:
            a=pred[end]
            right[end]=a
            left[a],end=end,left[a]
    if first:
        return tuple(left)
    g=nx.DiGraph()
    g.add_edges_from((i,right[j]) for i,t in enumerate(options) for j,b in t)
    scc={i:k for k,comp in enumerate(nx.strongly_connected_components(g))
         for i in comp}
    return tuple(tuple(x for x in row if scc[i]==scc[right[x[0]]])
                 for i,row in enumerate(options))


def reduce_tags(m):
    """Keep independent original equations modulo both incidence systems."""
    incidence=defaultdict(dict)
    for i,row in enumerate(m.options):
        for j,(site,b) in enumerate(row):
            incidence[i][i,j]=1
            incidence[~site][i,j]=1
    retained=[]
    valid=set(m.targets)
    for q in (3,5):
        pivots={}
        def insert(row,targets):
            while row:
                key=max(row)
                if key not in pivots:
                    z=pow(row[key],-1,q)
                    pivots[key]=({k:v*z%q for k,v in row.items()},
                                 {k:v*z%q for k,v in targets.items()})
                    return True
                coeff=row[key]
                old,rhs=pivots[key]
                for k,v in old.items():
                    t=(row.get(k,0)-coeff*v)%q
                    if t:
                        row[k]=t
                    else:
                        row.pop(k,None)
                for b in targets:
                    targets[b]=(targets[b]-coeff*rhs[b])%q
            valid.difference_update(b for b,v in targets.items() if v)
            return False

        for row in incidence.values():
            insert(row.copy(),dict.fromkeys(m.targets,1))
        for k,p in enumerate(m.orders):
            if q!=p:
                continue
            row={(i,j):tag[k] for i,edges in enumerate(m.tags)
                 for j,tag in enumerate(edges) if tag[k]}
            if insert(row,{b:t[k] for b,t in m.targets.items()}):
                retained.append(k)
    def keep(tag):
        return tuple(tag[k] for k in retained)
    m.orders=keep(m.orders)
    m.targets={b:keep(t) for b,t in m.targets.items() if b in valid}
    m.tags=tuple(tuple(map(keep,row)) for row in m.tags)



class Charges:
    def __init__(self,clauses,*,defer_cap=False):
        self.raw=tuple(map(tuple,clauses))
        rows,self.flip,self.tables,pads,self.values,tags=orient_print(
            self.raw,multiple=True)
        self.rows=rows
        names={abs(i) for r in rows for i in r}
        equations=[(q,e) for q,(residual,_) in self.tables.items() for e in residual]
        self.orders=tuple(q for q,e in equations)
        self.initial=self.orders
        signals={i for q,e in equations for i in e if i!=-1}
        rest=[r for r in rows if not any(abs(i) in tags for i in r)]
        self.fixed=tell(rest,dict.fromkeys(pads,0))
        wires=defaultdict(list)
        for r in rest:
            inside=[x for x in r if abs(x) in signals]
            outside=[x for x in r if abs(x) not in signals and abs(x) not in pads]
            if len(inside)==len(outside)==1:
                wires[abs(inside[0])].append((inside[0],outside[0]))
        self.marker,=[i for i,w in wires.items()
                      if len(w)==2 and w[1]==tuple(-x for x in w[0])]
        copy=abs(wires[self.marker][0][1])
        self.offset,=(signals & self.fixed.keys())-{self.marker}
        self.sites=tuple(sorted(signals-{self.marker,self.offset}))
        n=len(self.sites)
        check(n>=1)
        self.labels={i:tuple(e.get(i,0) for q,e in equations) for i in self.sites}
        self.targets={b:tuple((-e.get(-1,0)-e.get(self.marker,0)*b
                               -e.get(self.offset,0)*self.fixed[self.offset])%q
                              for q,e in equations)
                      for b in range(2) if self.fixed.get(self.marker,b)==b}
        private=names-set(pads)-signals-tags-{copy}
        parts=partition_tokens(rest,private)
        token=defaultdict(dict)
        for j,i in enumerate(self.sites):
            for d,lane in wires[i]:
                choices=token[parts[abs(lane)]]
                check(j not in choices)
                choices[j]=(int(d>0),lane)
        check(set(token)==set(parts.values()))
        self.tokens=tuple(token[t] for t in sorted(token))
        self.free=sorted(private-parts.keys())
        self.options=tuple(tuple((j,b) for j,(b,lane) in sorted(t.items()))
                           for t in self.tokens)
        # The two values at an unfilled site are separate parallel edges.
        self.options+=(tuple(product(range(n),range(2))),)*(n-len(self.tokens))
        check(len(self.options)==n)
        self.available=self.options
        self.options=at_two_shores(self.options)
        zero=(0,)*len(self.orders)
        self.tags=tuple(tuple(self.labels[self.sites[j]] if b else zero
                              for j,b in opts) for opts in self.options)
        reduce_tags(self)
        # Check the public resource cap before building any group arrays.
        if not defer_cap:
            check(prod(self.orders)<=len(self.raw))

    def lift(self,b,choices):
        vals=dict(self.fixed)
        vals[self.marker]=b
        check(len(choices)==len(self.sites))
        for i,a in enumerate(choices):
            j,x=self.options[i][a]
            check(self.sites[j] not in vals)
            vals[self.sites[j]]=x
            if i<len(self.tokens):
                for k,(_,lane) in self.tokens[i].items():
                    vals[abs(lane)]=int(lane>0)^int(j==k)
        vals.update(dict.fromkeys(self.free,0))
        for q,(_,basis) in self.tables.items():
            y=vals|{-1:1}
            for g in sorted(z for z in self.values if len(z)==q):
                eq=basis.get(g,{g:1})
                check(eq[g]==1)
                y[g]=-sum(v*y[j] for j,v in eq.items() if j!=g)%q
                for name,t in self.values[g].items():
                    vals[name]=int(y[g]==t)
        tell(self.rows,vals)
        word={i:v^self.flip.get(i,0) for i,v in vals.items()}
        check(all(any(word[abs(x)]==int(x>0) for x in r) for r in self.raw))
        return word

class Binary:
    """GF(16^a) with a primitive fifteenth root. Tables take linear space."""
    def __init__(self,n):
        q=16
        while q<2*n:
            q*=16
        f=Field(q)
        self.q=q
        self.width=f.width
        for a in range(2,q):
            powers=[1]
            b=a
            while b!=1:
                powers.append(b)
                b=f.mul(b,a)
            if len(powers)==q-1:
                break
        check(len(powers)==q-1)
        log=[0]*q
        for j,x in enumerate(powers):
            log[x]=j
        self.powers=powers*2
        self.log=log
        self.roots=powers[::(q-1)//15]
        self.inv=[0]+[self.powers[q-1-log[x]] for x in range(1,q)]

    def mul(self,x,y):
        return self.powers[self.log[x]+self.log[y]] if x and y else 0

    def cofactors(self,a):
        """Maximal minors of a with one more column than rows."""
        n=len(a)+1
        left=set(range(n))
        pivots=[]
        det=1
        times=self.mul
        for i,r in enumerate(a):
            j=next((j for j in left if r[j]),None)
            if j is None:
                return [0]*n
            left.remove(j)
            pivots.append(j)
            det=times(det,r[j])
            scale=self.inv[r[j]]
            vals=[(k,times(r[k],scale)) for k in left if r[k]]
            for k,b in vals:
                r[k]=b
            r[j]=1
            for h,t in enumerate(a):
                if h!=i and t[j]:
                    for k,b in vals:
                        t[k]^=times(t[j],b)
                    t[j]=0
        f,=left
        out=[0]*n
        out[f]=det
        for j,row in zip(pivots,a,strict=True):
            out[j]=times(det,row[f])
        return out


class Fourier:
    """One shared tape across all characters, targets and submatrices."""
    def __init__(self,model,bits=fresh):
        self.model=model
        n=len(model.sites)
        if hasattr(model,"raw"):
            check(prod(model.orders)<=len(model.raw))
        self.field=field=Binary(n)
        self.characters=tuple(product(*(range(q) for q in model.orders)))
        def lookup(value):
            return [field.roots[sum(x*y*(15//q) for x,y,q in zip(value,c,model.orders))%15]
                    for c in self.characters]
        self.values={tag:lookup(tag) for tag in set(t for row in model.tags for t in row)}
        self.coins=0
        self.matrices=[]
        self.weights=[]
        for row in model.options:
            self.coins+=len(row)*field.width
            self.weights.append([bits(field.width) for _ in row])
        for h in range(len(self.characters)):
            a=[[0]*n for _ in range(n)]
            for i,opts in enumerate(model.options):
                for j,(site,b) in enumerate(opts):
                    a[i][site]^=field.mul(self.weights[i][j],self.values[model.tags[i][j]][h])
            self.matrices.append(a)

    def choose(self,target):
        """Keep an edge with nonzero contribution to the current coefficient."""
        m=self.model
        n=len(m.sites)
        times=self.field.mul
        left=list(range(n))
        out=[]
        # In even characteristic, 1/|Gamma|=1 and determinant signs vanish.
        inverse=[self.field.roots[-sum(x*y*(15//q) for x,y,q
                  in zip(target,c,m.orders))%15] for c in self.characters]
        for i,opts in enumerate(m.options):
            index={site:j for j,site in enumerate(left)}
            cof=[self.field.cofactors([[r[j] for j in left] for r in a[i+1:]])
                 for a in self.matrices]
            total=0
            hit=None
            for j,(site,bit) in enumerate(opts):
                if site not in index:
                    continue
                val=0
                c=index[site]
                character=self.values[m.tags[i][j]]
                for k,p in enumerate(inverse):
                    val^=times(cof[k][c],times(p,character[k]))
                contribution=times(val,self.weights[i][j])
                if contribution:
                    total^=contribution
                    if hit is None:
                        hit=(j,site,character)
            if not total:
                check(not out)
                return None
            j,site,character=hit
            out.append(j)
            left.remove(site)
            inverse=[times(a,b) for a,b in zip(inverse,character)]
        check(all(sum(m.tags[i][j][k] for i,j in enumerate(out))%q==target[k]
                  for k,q in enumerate(m.orders)))
        return tuple(out)


def produce(clauses,bits=fresh):
    """Single bounded trial. Every nonempty output has passed every clause."""
    try:
        model=Charges(clauses)
        trial=Fourier(model,bits)
        for b,target in model.targets.items():
            choices=trial.choose(target)
            if choices is not None:
                return model.lift(b,choices)
    except (AssertionError,KeyError,ValueError,StopIteration,IndexError):
        return None
    return None


def paired(clauses,bits=fresh):
    rows=tuple(map(tuple,clauses))
    word=produce(rows,bits)
    return None if word is None else tuple(Selector(word,rows,s) for s in (0,1))
