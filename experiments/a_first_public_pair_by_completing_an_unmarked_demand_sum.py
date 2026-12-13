"""From signed source clauses alone, acquire the shared total and a literal lift.

Numbers and counting are promised on the two charge families and their
site-switched, name- and row-permuted versions. On unrecognized inputs the
public entry can refuse. Any nonempty word is checked on the supplied rows.
No planted marker, graph, positions, field charts, forest or assignment.
"""
from collections import Counter,defaultdict
from itertools import combinations
from math import comb,perm,prod

from check_one_numbered_demand_support_by_two_independent_eliminations import reader,tell
from compressed_public_address_on_a_verified_sat_assignment import Selector
from local_prime_equations_for_a_first_public_prism_pair import pins


def check(ok):
    if not ok:
        raise ValueError("outside the shared-demand family")


def orient_print(clauses,*,multiple=False):
    """Undo flips on padding and one-hot groups, including their prefix gates."""
    check(__debug__)  # the archived table recognizer uses checked assertions
    check(clauses and all(len(r)==len(set(map(abs,r)))==3 and 0 not in r
                          for r in clauses))
    fixed=pins(clauses)
    check(fixed is not None and len(fixed)==3)
    flip=fixed.copy()
    body={tuple(sorted(r)) for r in clauses if not any(abs(x) in fixed for x in r)}
    pairs=Counter(p for r in body for p in combinations(r,2))
    for (x,y),count in pairs.items():
        if count>=2:
            for j in (x,y):
                check(flip.setdefault(abs(j),int(j>0))==int(j>0))
    atoms=set(flip)-set(fixed)
    # In the remaining ungauged groups the only clause already containing
    # two positive indicators and an unknown site is a sum gate.
    for _ in range(3):
        for r in body:
            if sum(abs(x) in flip and flip[abs(x)]==int(x<0) for x in r)==2:
                for j in r:
                    if abs(j) not in flip:
                        flip[abs(j)]=int(j>0)
    rows=[tuple(sorted(-i if flip.get(abs(i)) else i for i in row)) for row in clauses]
    tags=set(flip)-set(fixed)
    part=[r for r in rows if all(abs(i) in fixed for i in r)
          or any(abs(i) in tags for i in r)]
    # c0ed6528 fits both Latin operations and eliminates their columns.
    data,pads,value=reader(part,multiple=multiple)
    check(set(x for g in value for x in g)==atoms and set(pads)==set(fixed))
    return rows,flip,data,pads,value,tags


def partition_tokens(rows,private):
    """Prefix triples connect all but the last edge of each token.

    The last edge has a complementary two-row gate. Between tokens there
    is just one exclusion per pair. Free dummy sites give no component.
    """
    pair=defaultdict(set)
    neighbors=defaultdict(set)
    for r in rows:
        z=sorted(x for x in r if abs(x) in private)
        if len(z)==3:
            for x,y in combinations(map(abs,z),2):
                neighbors[x].add(y)
                neighbors[y].add(x)
        if len(z)==2:
            pair[tuple(sorted(map(abs,z)))].add(tuple(z))
    for (x,y),labels in pair.items():
        if len(labels)>1:
            neighbors[x].add(y)
            neighbors[y].add(x)
    parts={}
    for root in sorted(neighbors):
        if root in parts:
            continue
        parts[root]=root
        stack=[root]
        while stack:
            x=stack.pop()
            for y in neighbors[x]:
                if y not in parts:
                    parts[y]=root
                    stack.append(y)
    return parts


def subset(order,weight,r):
    """Unrank one subset and leave the higher digits unchanged."""
    j,index=divmod(r,comb(len(order),weight))
    out={}
    for i,x in enumerate(order):
        left=len(order)-i-1
        zero=comb(left,weight)
        take=int(index>=zero)
        index-=take*zero
        weight-=take
        out[x]=take
    check(weight==index==0)
    return out,j


class Unmarked:
    """Number and lift literal assignments on the recognized family."""

    def __init__(self,clauses):
        self.clauses=tuple(map(tuple,clauses))
        rows,flip,data,pads,value,tags=orient_print(self.clauses)
        self.flip=flip
        self.rows=rows
        self.tables=data
        self.value=value
        self.names={abs(x) for row in rows for x in row}
        support=set(data[3][0])-{-1}
        check(support and support==set(data[5][0])-{-1})
        self.reverse={}
        self.residues={}
        self.nullity={}
        for q,(eq,basis) in data.items():
            inv=pow(eq[min(support)],-1,q)
            for x in support:
                a=inv*eq[x]%q
                check(a in (1,q-1))
                check(self.reverse.setdefault(x,int(a!=1))==int(a!=1))
            self.residues[q]=(sum(self.reverse.values())-inv*eq.get(-1,0))%q
            self.nullity[q]=sum(len(g)==q and g not in basis for g in value)
        self.field_count=prod(q**s for q,s in self.nullity.items())

        rest=[r for r in rows if not any(abs(i) in tags for i in r)]
        fixed=tell(rest,dict.fromkeys(pads,0))
        self.fixed=fixed
        wires=defaultdict(list)
        for r in rest:
            inside=[x for x in r if abs(x) in support]
            outside=[x for x in r if abs(x) not in support and abs(x) not in pads]
            if len(inside)==len(outside)==1:
                wires[abs(inside[0])].append((inside[0],outside[0]))
        self.marker,=[i for i,edges in wires.items() if len(edges)==2 and
                      tuple(-u for u in edges[0])==edges[1]]
        copy=abs(wires[self.marker][0][1])
        self.offset,=(fixed.keys()&support)-{self.marker}
        self.sites=tuple(sorted(support-{self.marker,self.offset}))
        n=len(self.sites)
        check(n>=1)
        private=self.names-set(pads)-support-tags-{copy}
        parts=partition_tokens(rest,private)
        token={}
        for site in self.sites:
            for d,lane in wires[site]:
                side=int(d>0)^self.reverse[site]
                edges=token.setdefault((side,parts[abs(lane)]),{})
                check(site not in edges)
                edges[site]=lane
        check(len(set(parts.values()))==len(token))
        check(all(len(edges)==n for edges in token.values()))
        self.dummy=sorted(private-parts.keys())
        self.token=token
        self.k=k=len(token)//2
        check(sum(s for s,t in token)==k and 2*k==len(token))
        self.sectors={}
        for bit in (0,1):
            if self.marker in fixed and fixed[self.marker]!=bit:
                continue
            a=(fixed[self.offset]^self.reverse[self.offset])+(bit^self.reverse[self.marker])
            for w in range(k,n-k+1):
                if all((a+w)%q==z for q,z in self.residues.items()):
                    self.sectors[bit,w]=comb(n,w)*perm(w,k)*perm(n-w,k)

    @property
    def multiplicity(self):
        return self.field_count<<len(self.dummy)

    @property
    def count(self):
        return sum(self.sectors.values())*self.multiplicity

    def lift(self,bit,w,index=0):
        """Use a requested *received* marker bit, normalized weight and rank."""
        if not 0<=index<self.sectors.get((bit,w),0)*self.multiplicity:
            return None
        assignment=dict(self.fixed)
        assignment[self.marker]=bit
        choose,index=subset(self.sites,w,index)
        available=[[],[]]
        for j,val in choose.items():
            assignment[j]=val^self.reverse[j]
            available[val].append(j)
        for side,t in sorted(self.token):
            index,digit=divmod(index,len(available[side]))
            hit=available[side].pop(digit)
            for j,lane in self.token[side,t].items():
                assignment[abs(lane)]=int(lane>0)^int(j==hit)
        for q,(_,basis) in self.tables.items():
            x=assignment|{-1:1}
            for g in sorted(k for k in self.value if len(k)==q):
                if g not in basis:
                    index,v=divmod(index,q)
                else:
                    e=basis[g]
                    check(e[g]==1)
                    v=-sum(c*x[j] for j,c in e.items() if j!=g)%q
                x[g]=v
                for j,t in self.value[g].items():
                    assignment[j]=int(v==t)
        for i in self.dummy:
            index,assignment[i]=divmod(index,2)
        check(index==0)
        tell(self.rows,assignment)
        check(set(assignment)==self.names)
        word={x:b^self.flip.get(x,0) for x,b in assignment.items()}
        check(all(any(word[abs(i)]==int(i>0) for i in row) for row in self.clauses))
        return word

    def unrank(self,index):
        if not 0<=index<self.count:
            return None
        for sector,v in self.sectors.items():
            size=v*self.multiplicity
            if index<size:
                return self.lift(*sector,index)
            index-=size
        raise ArithmeticError("missing weight sector")


def public(clauses):
    """Receive a proper signed formula. Empty or unrecognized inputs can decline."""
    try:
        return Unmarked(clauses).unrank(0)
    except (AssertionError,KeyError,ValueError,StopIteration,IndexError):
        return None


def addresses(clauses):
    """Two compressed public half-chain encoders with the two prescribed signs.

    Each .first_address() generates the first syndrome. Its mate is obtained
    by toggling the prescribed two core rows on that sign's layout.
    """
    rows=tuple(map(tuple,clauses))
    word=public(rows)
    return None if word is None else tuple(Selector(word,rows,s) for s in (0,1))
