"""Check a printed signed vote graph in PGL(2,13) and certify the spectral readout constants."""

from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations
from math import gcd
from random import Random

from check_unconditioned_three_occurrence_native_sources import literal_score
from decoding_exterior_differences_from_three_shared_sites import (
    best_orientation, difference_votes, rational_power_words, sufficient_power_rounds,
)
from exterior_pair_waves_before_pivot_repair import role_rows
from one_marked_row_comparison_at_every_lifted_pivot import exterior_pair


class ProjectiveGroup:
    def __init__(self,q):
        self.q = q
        root = next(z for z in range(q) if z*z%q==q-1)
        self.identity = (1,0,0,1)
        self.forward = [self.canonical(m) for m in (
            (1+2*root,0,0,1-2*root),(1,2,-2,1),(1,2*root,2*root,1))]
        moves = self.forward+[self.canonical((d,-b,-c,a)) for a,b,c,d in self.forward]
        self.nodes = [self.identity]
        self.number = {self.identity:0}
        queue = deque(self.nodes)
        while queue:
            g = queue.popleft()
            for s in moves:
                new = self.multiply(g,s)
                if new not in self.number:
                    self.number[new] = len(self.nodes)
                    self.nodes.append(new)
                    queue.append(new)
        assert len(set(moves))==6

    def canonical(self,entries):
        q = self.q
        scale = pow(next(v%q for v in entries if v%q),-1,q)
        return tuple((v*scale)%q for v in entries)

    def multiply(self,g,s):
        a,b,c,d = g
        u,v,x,y = s
        return self.canonical((a*u+b*x,a*v+b*y,c*u+d*x,c*v+d*y))

    def column(self,s):
        return tuple(1+self.number[self.multiply(g,s)] for g in self.nodes)


def finite_templates(group,generators,seed):
    rng = Random(seed)
    available = sorted(set(group.nodes)-{group.identity,*group.forward})
    rng.shuffle(available)
    templates = []
    for generator in generators:
        a,b,c = (available.pop() for _ in range(3))
        for active,passive in (((group.identity,a),(b,c)),((generator,b),(a,c))):
            rest = [(available.pop(),available.pop()) for _ in range(28)]
            templates.append([active]+rest[:14]+[passive]+rest[14:])
    return templates


def print_channels(group,generators,templates,bad,plant):
    n,k = len(group.nodes),len(generators)
    columns = {s:group.column(s) for star in templates for pair in star for s in pair}
    compensated = [set() for _ in generators]
    for i,j in bad:
        compensated[j].add(columns[templates[2*j+1][15][0]][i])
    rows,marks = [],{}
    for i in range(n):
        for j in range(k):
            for leg in (0,1):
                star = []
                p = n+1+2*(k*i+j)+leg
                for b,(left,right) in enumerate(templates[2*j+leg]):
                    u,v = columns[left][i],columns[right][i]
                    a = -u if plant[u] else u
                    c = -v if plant[v] else v
                    if b<15:
                        row = p,a,-c
                    else:
                        sign = -1 if b<22+leg else 1
                        flip = (leg==1 and b==15 and (i,j) in bad) or (
                            leg==0 and b==29 and u in compensated[j])
                        row = -p,(-sign if flip else sign)*a,sign*c
                    star.append(row)
                marks[p] = exterior_pair(star[0]),exterior_pair(star[15])
                rows.extend(star)
    return rows,marks


def bounds():
    # A scalar certificate for the registered weighted six-regular Cayley gap above 1/4.
    k = 29761
    s = F(3*(k//3),k)
    assert 5 < (3*(1-F(1,4)/s))**2
    error,precision = F(1,1024),F(1,8192)
    ratio = (error+precision/2)*4
    assert ratio < F(1,64) and 16*ratio == F(17,256) < F(3,32)
    tables = 0
    for m in (4,11,40,80,250):
        offsets = [0,1,4,9]+[32*(2*(m+1)*j*j+j) for j in range(1,m+1)]
        diffs = {v-u for u,v in combinations(offsets,2)}
        assert len(diffs)==len(offsets)*(len(offsets)-1)//2 and gcd(offsets[2],offsets[3])==1
        tables += len(diffs)
    return tables,ratio,sufficient_power_rounds(2184,precision)


def printed_expander():
    group = ProjectiveGroup(13)
    n = len(group.nodes)
    generators = group.forward*2
    assert n==2184
    columns = [group.column(s) for s in generators]
    rng = Random(16704)
    plant = {u:rng.randrange(2) for u in range(1,n+1)}
    templates = finite_templates(group,generators,14300)
    # Two complete edge-label reversals, two split channel votes, and four further single faults.
    bad = {(7,0),(7,3),(19,2),(19,5),(41,0),(59,1),(80,2),(91,0),(107,1),(109,2)}
    rows,marks = print_channels(group,generators,templates,bad,plant)
    counts = Counter(v for _,a,b in rows for v in (a,b))
    assert set(counts.values())=={60*len(generators)}
    truth = plant | dict.fromkeys(marks,0)
    assert literal_score(rows,truth)==0
    even = sum(sum(truth[abs(v)]^(v<0) for v in row)%2==0 for row in rows)
    assert even==2*len(bad)
    names,votes = difference_votes(role_rows(rows),marks)
    expected = {}
    for j,column in enumerate(columns):
        for i,v in enumerate(column):
            u = i+1
            edge = tuple(sorted((u,v)))
            label = plant[u]^plant[v]^((i,j) in bad)
            expected.setdefault(edge,[0,0])[label]+=1
    assert votes==expected
    # The finite run uses only the received signed counts. The theoretical work cap can be larger.
    exterior = next(rational_power_words(names,votes,72))
    errors = sum(exterior[v]!=plant[v] for v in names)
    errors = min(errors,n-errors)
    word,cost = best_orientation(rows,exterior)
    assert cost == literal_score(rows,word) and 32*cost < 3*len(rows)
    return n,len(votes),len(marks),len(rows),even,errors,cost


if __name__ == "__main__":
    print("Certified differences, error/gap ratio and sufficient power count",bounds())
    print("Cayley sites, vote edges, marked pivots, ordinary rows, even rows, recovered bit errors and loss",
          printed_expander())
