"""Compile bounded-occurrence ternary clauses to balanced squares with independent four-color sites."""

from collections import defaultdict
from dataclasses import dataclass

from propagating_color_lines_on_numbered_sat_squares import compatible


@dataclass
class IndependentSquares:
    old: tuple
    owners: tuple
    directions: tuple
    rows: tuple

    @property
    def size(self):
        return 2*len(self.owners)+len(self.old)

    def extend(self,word):
        b = len(self.owners)
        colors = [d*word[v] for v,d in zip(self.owners,self.directions,strict=True)] + [0]*b
        for j,row in enumerate(self.old):
            centers = (0,0,1)
            terms = [(colors[3*j+i],p,i+1 if lit>0 else 0) for i,(lit,p) in
                     enumerate(zip(row,centers,strict=True))]
            color = min(range(4),key=lambda c: sum(not compatible(c,x,p,q) for x,p,q in terms))
            colors.append(color)
        return colors


def independent_squares(old):
    old = tuple(tuple(row) for row in old)
    if not old or any(len(row) != 3 or 0 in row or len(set(map(abs,row))) != 3 for row in old):
        raise ValueError("expected nonempty proper signed ternary clauses")
    owners,dirs = [],[]
    occurrences = defaultdict(list)
    for row in old:
        for d,lit in enumerate(row,1):
            occurrences[abs(lit)].append(len(owners))
            owners.append(abs(lit))
            dirs.append(d)
    if max(map(len,occurrences.values())) > 5:
        raise ValueError("each original variable must occur at most five times")
    equality = []
    for v,sites in occurrences.items():
        for a,b in zip(sites,sites[1:]):
            path = [a,b]
            if dirs[a] == dirs[b]:
                path.insert(1,len(owners))
                owners.append(v)
                dirs.append(1 if dirs[a] != 1 else 2)
            for h,j in zip(path,path[1:]):
                equality.extend(((h,j,dirs[h],0),(h,j,0,dirs[j])))
    b = len(owners)
    rows = []
    for i,d in enumerate(dirs):
        rows.extend(((i,i+b,0,0),(i,i+b,0,d),(i,i+b,d,0)))
        rows.append((i+b,b+(i+1)%b,0,0))
    rows += equality
    for j,row in enumerate(old):
        h = 2*b+j
        for i,(lit,p) in enumerate(zip(row,(0,0,1),strict=True)):
            rows.append((h,3*j+i,p,i+1 if lit>0 else 0))
    return IndependentSquares(old,tuple(owners),tuple(dirs),tuple(rows))
