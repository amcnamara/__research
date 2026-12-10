"""Check all small balanced monotone truth tables against every simple marked graph and TV endpoints."""
from fractions import Fraction
from itertools import combinations

import networkx as nx

from degree_one_calibrators_for_a_signed_prism_vacancy_census import PositiveVacancyReadout


class BinaryTape:
    def __init__(self, word):
        self.word = word

    def randrange(self, bound):
        assert bound == 2
        bit = self.word & 1
        self.word >>= 1
        return bit


def monotone_balanced(size):
    words=1<<size
    covers=[(u,u^(1<<j)) for u in range(words) for j in range(size) if not (u>>j)&1]
    for truth in range(1<<words):
        if truth.bit_count()==words//2 and all((truth>>u)&1<=(truth>>v)&1 for u,v in covers):
            yield truth


def next_bit_histories(vacancies,n):
    for mask in range(1<<n):
        counts={}
        for w in vacancies:
            for j in range(n):
                if mask>>j&1:
                    continue
                key=(mask&w,j)
                values=counts.setdefault(key,[0,0])
                values[(w>>j)&1]+=1
        assert all(one>=zero for zero,one in counts.values())
        yield len(counts)


def all_graphs():
    cases, histories, strict, costly_upper=0,0,0,0
    for n in range(1,5):
        tables=tuple(monotone_balanced(n))
        full=(1<<n)-1
        edges=list(combinations(range(n),2))
        for chosen in range(1<<len(edges)):
            graph=nx.empty_graph(n)
            graph.add_edges_from(e for i,e in enumerate(edges) if chosen>>i&1)
            model=PositiveVacancyReadout(graph,range(n))
            fixed=sum((not v)<<j for j,v in enumerate(model.isolated))
            available=[full^w for w in range(1<<n) if all(not ((w>>u)&(w>>v)&1) for u,v in graph.edges)]
            histories+=sum(next_bit_histories(available,n))
            hi=[w for w in range(1<<n) if w&fixed==fixed]
            for t in tables:
                prob=Fraction(sum((t>>w)&1 for w in available),len(available))
                upper=Fraction(sum((t>>w)&1 for w in hi),len(hi))
                coin=(Fraction(1,2)+upper)/2
                def readout(flags):
                    index = sum(bit << j for j, bit in enumerate(flags))
                    return (t >> index) & 1
                tapes = 1 << (n+1)
                assert Fraction(sum(model.bit(readout,BinaryTape(w)) for w in range(tapes)),tapes)==coin
                eps=Fraction(1,2**(n+2))
                assert Fraction(1,2)<=prob<=upper
                assert max(coin-max(0,prob-eps),min(1,prob+eps)-coin)<=Fraction(1,4)
                if upper==1:
                    assert prob-Fraction(1,2)>=Fraction(1,2*len(available))
                    costly_upper+=1
                strict+=int(prob>Fraction(1,2))
                cases+=1
            if n%2:
                p=Fraction(sum(2*w.bit_count()>n for w in available),len(available))
                majority=Fraction(3,4) if fixed else Fraction(1,2)
                assert max(majority-max(0,p-eps),min(1,p+eps)-majority)<=Fraction(1,4)
    triangle=nx.complete_graph(3)
    assert all(any(v not in s for v in pair) for s in ({0},{1},{2}) for pair in triangle.edges)
    print("balanced monotone graph cases, conditional vacancy histories, strict cases, upper equal to one",
          cases,histories,strict,costly_upper,flush=True)


if __name__=="__main__":
    all_graphs()
