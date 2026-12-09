"""Choose one signed bank per star by the conditional price of a fractional matching."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import comb, lcm

import networkx as nx


@cache
def binomial_cdf(free):
    running=0
    result=[]
    for j in range(free+1):
        running+=comb(free,j)
        result.append(running)
    return tuple(result)


class ReciprocalBankMatching:
    def __init__(self,banks,hosts):
        self.edges=[]
        self.arms=[]
        self.incident=defaultdict(list)
        for i,pair in enumerate(banks):
            current=[[],[]]
            for s,arm in enumerate(pair):
                for a,b in arm:
                    u,v=abs(a),abs(b)
                    e=len(self.edges)
                    current[s].append(e)
                    self.edges.append((i,s,u,v,1^(a<0)^(b<0)))
                    self.incident[u].append(e)
                    self.incident[v].append(e)
            self.arms.append(current)
        self.degree=max(map(len,hosts.values()))
        self.common=lcm(*range(1,self.degree+2))
        self.denominator=self.common << (2*self.degree+1)
        self.free={v:len(h) for v,h in hosts.items()}
        self.load=Counter()
        self.pins={}
        self.cache={}

    def reciprocal(self,a,b):
        # a and b each contain a fixed load and the number of free star coins,
        # excluding the owner of this row. Those coins are disjoint.
        key=tuple(sorted((a,b)))
        if key not in self.cache:
            (x,k),(y,h)=key
            cx,cy=binomial_cdf(k),binomial_cdf(h)
            prev=total=0
            for t in range(max(x,y),max(x+k,y+h)+1):
                value=cx[min(t-x,k)]*cy[min(t-y,h)]
                total+=(value-prev)*(self.common//(t+2))
                prev=value
            self.cache[key]=total << (2*self.degree+1-k-h)
        return self.cache[key]

    def price(self,e):
        owner,s,u,v,_=self.edges[e]
        value=self.pins.get(owner)
        if value is None:
            return self.reciprocal((self.load[u],self.free[u]-1),
                                   (self.load[v],self.free[v]-1))//2
        if value!=s:
            return 0
        return self.reciprocal((self.load[u]-1,self.free[u]),
                               (self.load[v]-1,self.free[v]))

    def compute(self):
        weights=[self.price(e) for e in range(len(self.edges))]
        start=sum(weights)
        for i,arms in enumerate(self.arms):
            changed=set()
            for s,arm in enumerate(arms):
                for e in arm:
                    _,_,u,v,_=self.edges[e]
                    for z in (u,v):
                        self.free[z]-=1
                        self.load[z]+=(s==0)
                        changed.update(self.incident[z])
            self.pins[i]=0
            before=sum(weights[e] for e in changed)
            zeros={e:self.price(e) for e in changed}
            if sum(zeros.values())>=before:
                for e in changed:
                    weights[e]=zeros[e]
            else:
                self.pins[i]=1
                for s,arm in enumerate(arms):
                    for e in arm:
                        _,_,u,v,_=self.edges[e]
                        self.load[u]+=2*s-1
                        self.load[v]+=2*s-1
                for e in changed:
                    weights[e]=2*weights[e]-zeros[e]
        graph=nx.Graph()
        for i,s,u,v,diff in self.edges:
            if self.pins[i]==s:
                graph.add_edge(u,v,difference=diff)
        actual=sum(self.denominator//(1+max(graph.degree(u),graph.degree(v))) for u,v in graph.edges)
        if actual!=sum(weights) or actual<start:
            raise ArithmeticError("final reciprocal matching weight failed its certificate")
        edges=nx.max_weight_matching(graph,maxcardinality=True)
        if len(edges)*self.denominator<actual:
            raise ArithmeticError("integral matching fell below its feasible fractional weight")
        matching={(min(u,v),max(u,v)):graph[u][v]["difference"] for u,v in edges}
        return matching,(Fraction(start,self.denominator),Fraction(actual,self.denominator))


def uniform_density(degree):
    cdf=binomial_cdf(degree-1)
    previous=0
    answer=Fraction(0)
    for j,value in enumerate(cdf):
        current=value*value
        answer+=Fraction(current-previous,j+2)
        previous=current
    return 15*answer/4**(degree-1)
