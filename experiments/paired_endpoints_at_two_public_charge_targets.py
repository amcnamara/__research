"""Signed two-contact readers. One selected subset per changed ternary target set."""
from itertools import combinations
from math import comb

from signed_token_destinations_with_separate_field_supports import (
    Selector,at_two_shores,check,
)
from two_public_matching_charges_at_each_three_shore_contact import Margins,three_factors


class PairedEnds(Margins):
    def __init__(self,clauses):
        super().__init__(clauses,paired_endpoints=True)
        self.ends={}
        for q,rows in self.slots.items():
            ports=[(key,i) for i,row in enumerate(rows) for key in row]
            a=dict(ports)
            check(len(a)==len(ports)==len(self.parts))
            check({i for i,key in a}==set(range(len(self.parts))))
            self.ends[q]=a
        self.n=len(self.slots[3])
        check(self.n==len(self.slots[5]))
        self.edges={k:(i,self.ends[5][k]) for k,i in self.ends[3].items()}
        check(len(set(self.edges.values()))==len(self.edges))

    def active(self):
        """Cap the enumerated subsets in advance, on both signs."""
        tied=self.all_or_none
        r=len(tied)
        if r%3:
            return None
        check(comb(r,r//3)<=len(self.m.raw))
        left=sorted(set(range(self.n))-tied)
        for chosen in combinations(sorted(tied),r//3):
            forced={edge for edge,(u,v) in self.edges.items() if u in chosen}
            deleted={self.edges[edge][1] for edge in forced}
            if len(deleted)!=r:
                continue
            right=sorted(set(range(self.n))-deleted)
            by_pair={pair:key for key,pair in self.edges.items()}
            opts=[[(j,1) for j,y in enumerate(right) if (x,y) in by_pair]
                 for x in left]
            try:
                cols=at_two_shores(opts,first=True)
            except ValueError:
                continue
            return forced|{by_pair[x,right[j]] for x,j in zip(left,cols,strict=True)}
        return None

    def lift(self,take):
        """Choose actual local permutations and restore both alphabets."""
        assignment=[None]*len(self.m.options)
        for i,key in self.edges:
            opts=self.parts[i]
            matches=[v for k,v in opts.items() if (k==key)==((i,key) in take)]
            pool,=matches
            local,_=pool[0]
            for j,val in zip(self.blocks[i].left,local):
                assignment[j]=val
        return self.m.lift(self.bit,assignment)

    def word(self):
        take=self.active()
        return None if take is None else self.lift(take)

    def joint_six(self):
        """When there are no changes, cover all six permutations jointly."""
        check(not self.all_or_none)
        edges={key:((0,i),(1,j)) for key,(i,j) in self.edges.items()}
        pools=[{k:list(opts) for k,opts in part.items()} for part in self.parts]
        for take in list(three_factors(edges))*2:
            assignment=[None]*len(self.m.options)
            for i,key in self.edges:
                local,=[k for k in pools[i] if (k==key)==((i,key) in take)]
                window,_=pools[i][local].pop()
                for j,val in zip(self.blocks[i].left,window):
                    assignment[j]=val
            yield self.m.lift(self.bit,assignment)
        check(all(not any(p.values()) for p in pools))


def public(clauses):
    try:
        return PairedEnds(clauses).word()
    except (AssertionError,KeyError,IndexError,ValueError,StopIteration):
        return None


def pair(clauses):
    rows=tuple(map(tuple,clauses))
    w=public(rows)
    if w is not None:
        return tuple(Selector(w,rows,sign) for sign in (0,1))
