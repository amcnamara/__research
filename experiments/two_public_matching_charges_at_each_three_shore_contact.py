"""Six projection witnesses from signed clauses alone, with equal local laws."""
from collections import Counter,defaultdict
from copy import copy
from itertools import product
import networkx as nx

from signed_token_destinations_with_separate_field_supports import (
    Charges,check,at_two_shores,
)
from join_matching_images_across_public_charge_cuts import acquire,add


def three_factors(edges):
    """One label per edge, including labels on parallel edges."""
    g=nx.Graph(edges.values())
    color=nx.bipartite.color(g)
    sides=[sorted(i for i in g if color[i]==v) for v in (0,1)]
    left,right=sides
    check(len(left)==len(right))
    items=defaultdict(list)
    for label,(a,b) in edges.items():
        check(color[a]!=color[b])
        items[(b,a) if color[a] else (a,b)].append(label)
    for _ in range(3):
        opts=[[(j,1) for j,v in enumerate(right) if items[u,v]] for u in left]
        cols=at_two_shores(opts,first=True)
        yield {items[u,right[v]].pop() for u,v in zip(left,cols,strict=True)}
    check(not any(items.values()))


def restrict(m,q):
    """Retain all common rows. Delete just the other alphabet with its gates."""
    a=copy(m)
    tri={i for g in m.values if len(g)==3 for i in g}
    five=set(m.flip)-set(m.fixed)-tri
    erase=five if q==3 else tri
    a.raw=[r for r in m.raw if all(abs(x) not in erase for x in r)]
    a.rows=[r for r in m.rows if all(abs(x) not in erase for x in r)]
    a.tables={q:m.tables[q]}
    check(len(a.raw)==len(a.rows))
    return a


class Margins:
    """Grant the signed dictionary grammar, then test each actual contact."""
    def __init__(self,clauses,*,paired_endpoints=False):
        self.m=m=Charges(clauses,defer_cap=True)
        self.bit,=m.targets
        self.blocks=acquire(m)
        self.parts=[]
        site={}
        base=(0,)*len(m.orders)
        for i,p in enumerate(self.blocks):
            check(len(p.left)==3 and all(len(row)==3 for row in p.opts))
            base=add(base,p.offset,m.orders)
            by_value=defaultdict(list)
            for t in product(range(3),repeat=3):
                sites={m.sites[j]:b for h,u in zip(p.left,t)
                       for j,b in [m.options[h][u]]}
                if len(sites)==3:
                    by_value[p.total(t)].append((t,sites))
                    for v in sites:
                        check(site.setdefault(v,i)==i)
            check(sum(map(len,by_value.values()))==6)
            self.parts.append(dict(by_value))
        self.target=add(m.targets[self.bit],base,m.orders,-1)
        self.arity,={len(img) for img in self.parts}
        check(self.arity in (2,3))
        self.paired_endpoints=paired_endpoints
        self.all_or_none=set()
        check(not paired_endpoints or self.arity==2)
        self.slots={}
        for q in (3,5):
            rows=[]
            for e in m.tables[q][0]:
                const=e.get(-1,0)+sum(e.get(k,0)*v for k,v in m.fixed.items())
                touched=sorted({site[k] for k in e if k in site and e[k]%q})
                repeated=self.arity==3 and q==3
                mult=Counter(site[k] for k in e if k in site and e[k]%q)
                if not repeated:
                    mult=Counter(touched)
                check(sum(mult.values())==3)
                flags=[]
                costs={}
                for i in touched:
                    mass=Counter()
                    label={}
                    for key,options in self.parts[i].items():
                        value,={sum(e.get(j,0)*b for j,b in bits.items())%q
                                for word,bits in options}
                        mass[value]+=len(options)
                        label[key]=value
                    costs[i]=label
                    active,=[v for v,n in mass.items() if n==2*mult[i]]
                    flags.extend((i,k) for k,v in label.items() if v==active)
                check(len(flags)==3)
                accepted=set()
                for z in product(*(self.parts[i] for i in touched)):
                    values=list(zip(touched,z))
                    s=const+sum(costs[i][k] for i,k in values)
                    accepted.add((len(set(values).intersection(flags)),s%q==0))
                if paired_endpoints and q==3 and (0,True) in accepted:
                    self.all_or_none.add(len(rows))
                    check(all(v==(h in (0,3)) for h,v in accepted))
                else:
                    check(all(v==(h==1) for h,v in accepted))
                rows.append(tuple(flags))
            self.slots[q]=rows
        check({flag for row in self.slots[3] for flag in row}==
              {flag for row in self.slots[5] for flag in row})

    def rounds(self,q):
        """Each of three profiles is used twice. Vary local permutations."""
        rows=self.slots[q]
        hits=defaultdict(list)
        for j,row in enumerate(rows):
            for i,key in row:
                hits[i,key].append(j)
        if self.arity==2:
            check(len(hits)==len(self.parts))
            check(len({i for (i,key) in hits})==len(self.parts))
            if q==3 or self.paired_endpoints:
                check(all(len(v)==1 for v in hits.values()))
                chosen=[{x for i,r in enumerate(rows) for k,x in enumerate(r)
                         if (0 if q==3 and i in self.all_or_none else k)==j}
                        for j in range(3)]
            else:
                check(all(len(v)==2 for v in hits.values()))
                chosen=list(three_factors({k:tuple(v) for k,v in hits.items()}))
        else:
            check(len(hits)==3*len(self.parts))
            chosen=list(three_factors({(i,k):((0,i),(1,v)) for (i,k),(v,) in hits.items()}))
        pools=[{k:list(opts) for k,opts in part.items()} for part in self.parts]
        for take in chosen*2:
            for i,r in enumerate(rows):
                h=len(take.intersection(r))
                check(h in (0,3) if q==3 and i in self.all_or_none else h==1)
            dest=dict(take)
            check(len(dest)==len(take))
            assignment=[None]*len(self.m.options)
            for i,p in enumerate(self.blocks):
                if i not in dest:
                    k,=[k for k in pools[i] if (i,k) not in hits]
                else:
                    k=dest[i]
                word,_=pools[i][k].pop()
                for h,s in zip(p.left,word):
                    assignment[h]=s
            yield tuple(assignment)
        check(all(not any(p.values()) for p in pools))

    def witnesses(self,q):
        a=restrict(self.m,q)
        for w in self.rounds(q):
            yield w,a.lift(self.bit,w)
