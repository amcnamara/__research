"""One signed-clause trial. Charge both local image computation and the join."""
from collections import deque
from itertools import product
from math import prod
from secrets import randbits as fresh
from types import SimpleNamespace
import networkx as nx

from signed_token_destinations_with_separate_field_supports import (
    Charges, Fourier, Selector, check,
)


def add(x,y,orders,sign=1):
    return tuple((a+sign*b)%q for a,b,q in zip(x,y,orders,strict=True))


class Span:
    """A pair of linear spans. Every pivot lives at a single prime."""
    def __init__(self,orders,rows=()):
        self.orders=orders
        self.basis={}
        self.size=1
        for row in rows:
            for p in (3,5):
                x=self.reduce(tuple(b if q==p else 0 for b,q in zip(row,orders)))
                for i,t in enumerate(x):
                    if t:
                        inv=pow(t,-1,p)
                        self.basis[i]=tuple((inv*b)%p for b in x)
                        self.size*=p
                        break

    def reduce(self,x):
        for i in sorted(self.basis):
            if x[i]:
                x=add(x,self.basis[i],self.orders,-x[i])
        return x

    def __add__(self,other):
        ans=Span(self.orders)
        ans.basis=self.basis.copy()
        ans.size=self.size
        # Insert only novel rows of the second argument.
        for y in other.basis.values():
            x=ans.reduce(y)
            for i,t in enumerate(x):
                if t:
                    p=self.orders[i]
                    inv=pow(t,-1,p)
                    ans.basis[i]=tuple(inv*b%p for b in x)
                    ans.size*=p
                    break
        return ans

    def overlap(self,other):
        return self.size*other.size//(self+other).size


class Piece:
    def __init__(self,m,left):
        self.left=tuple(sorted(left))
        self.orders=m.orders
        self.zero=(0,)*len(self.orders)
        # Center signs by potentials on a spanning tree of the allowed edges.
        adj={}
        sites=set()
        for i in self.left:
            for j,(v,bit) in enumerate(m.options[i]):
                cost=m.tags[i][j]
                adj.setdefault(i,[]).append((~v,cost))
                adj.setdefault(~v,[]).append((i,cost))
                sites.add(v)
        queue=[self.left[0]]
        pot={queue[0]:self.zero}
        for x in queue:
            for y,t in adj[x]:
                if y not in pot:
                    pot[y]=add(t,pot[x],self.orders,-1)
                    queue.append(y)
        check(len(pot)==len(adj) and len(sites)==len(left))
        self.offset=self.zero
        for x in pot.values():
            self.offset=add(self.offset,x,self.orders)
        local={j:u for u,j in enumerate(sorted(sites))}
        self.opts=tuple(tuple((local[j],bit) for j,bit in m.options[i]) for i in self.left)
        self.deltas=tuple(tuple(add(t,add(pot[i],pot[~v],self.orders),self.orders,-1)
                                for (v,_),t in zip(m.options[i],m.tags[i]))
                          for i in self.left)
        self.span=Span(m.orders,(x for row in self.deltas for x in row))
        check(self.span.size<=len(m.raw))
        pivots=sorted(self.span.basis)
        self.project=lambda x:tuple(x[i] for i in pivots)
        self.small=SimpleNamespace(sites=self.left, options=self.opts,
            orders=self.project(self.orders),
            tags=tuple(tuple(map(self.project,row)) for row in self.deltas))

    def total(self,word):
        check(len(word)==len(self.left))
        check(len({row[k][0] for row,k in zip(self.opts,word)})==len(self.left))
        y=self.zero
        for row,k in zip(self.deltas,word):
            y=add(y,row[k],self.orders)
        return y

    def image(self,bits,*,force_random=False):
        answer={}
        if len(self.left)<=5 and not force_random:
            for word in product(*(range(len(row)) for row in self.opts)):
                if len({row[k][0] for row,k in zip(self.opts,word)})==len(self.left):
                    answer[self.total(word)]=word
            return answer,0
        draw=Fourier(self.small,bits)
        for label in product(*(range(p) for p in self.small.orders)):
            word=draw.choose(label)
            if word is not None:
                value=self.total(word)
                check(self.project(value)==label)
                answer[value]=word
        return answer,draw.coins


def acquire(m):
    graph=nx.Graph()
    graph.add_edges_from((i,~v) for i,row in enumerate(m.options) for v,b in row)
    blocks=[Piece(m,[x for x in c if x>=0]) for c in nx.connected_components(graph)]
    edges={i:[] for i in range(len(blocks))}
    for i,p in enumerate(blocks):
        for j in range(i):
            if p.span.overlap(blocks[j].span)>1:
                edges[i].append(j)
                edges[j].append(i)
    order=[]
    left=set(edges)
    while left:
        a=min(left,key=lambda i:(len(edges[i]),blocks[i].left))
        queue=deque([a])
        left.remove(a)
        while queue:
            x=queue.popleft()
            order.append(blocks[x])
            for j in sorted(edges[x]):
                if j in left:
                    left.remove(j)
                    queue.append(j)
    return order


class Joined:
    def __init__(self,clauses):
        self.m=m=Charges(clauses,defer_cap=True)
        self.blocks=acquire(m)
        self.zero=(0,)*len(m.orders)
        self.suffix=[Span(m.orders)]
        for p in reversed(self.blocks):
            self.suffix.append(self.suffix[-1]+p.span)
        self.suffix.reverse()
        self.width=[1]
        pre=Span(m.orders)
        self.base=self.zero
        for i,p in enumerate(self.blocks,1):
            pre=pre+p.span
            self.width.append(pre.overlap(self.suffix[i]))
            self.base=add(self.base,p.offset,m.orders)
        check(max(self.width)<=len(m.raw))

    def build(self,bits,*,force_random=False):
        self.images=[]
        self.coins=0
        # For a given true label per piece, each tape misses with probability
        # at most one half. Cover every local label by a union bound.
        repeats=(2*sum(p.span.size for p in self.blocks)-1).bit_length()
        for p in self.blocks:
            found={}
            for _ in range(repeats):
                out,c=p.image(bits,force_random=force_random)
                found.update(out)
                self.coins+=c
                if not c:
                    break
            self.images.append(found)

    def join(self,bit):
        m=self.m
        residual=add(m.targets[bit],self.base,m.orders,-1)
        layers=[{residual:None}]
        if any(self.suffix[0].reduce(residual)):
            return None
        for i,image in enumerate(self.images,1):
            future=self.suffix[i]
            layer={}
            for x in layers[-1]:
                for y,local in image.items():
                    z=add(x,y,m.orders,-1)
                    if not any(future.reduce(z)):
                        layer[z]=(x,local)
            check(len(layer)<=self.width[i])
            layers.append(layer)
        if self.zero not in layers[-1]:
            return None
        z=self.zero
        choices=[None]*len(m.sites)
        for p,layer in reversed(list(zip(self.blocks,layers[1:]))):
            z,word=layer[z]
            for i,j in zip(p.left,word,strict=True):
                choices[i]=j
        check(z==residual)
        return m.lift(bit,choices)


def public(clauses,bits=fresh):
    try:
        joined=Joined(clauses)
        joined.build(bits)
        for b in joined.m.targets:
            ans=joined.join(b)
            if ans is not None:
                return ans
    except (AssertionError,KeyError,ValueError,StopIteration,IndexError):
        return None
    return None


def paired(clauses,bits=fresh):
    rows=tuple(map(tuple,clauses))
    answer=public(rows,bits)
    return None if answer is None else tuple(Selector(answer,rows,sign) for sign in (0,1))
