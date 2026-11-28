"""Exact parity-orientation and perfect-matching checks for the finite-field readout."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product


def omission_counts(rows,allowed=None):
    degree=Counter(i for row in rows for i in row)
    target=sum(1<<i for i,d in degree.items() if d%2)
    counts={0:1}
    for c,row in enumerate(rows):
        nxt=defaultdict(int)
        for mask,a in counts.items():
            for j,i in enumerate(row):
                if allowed is None or j in allowed.get(c,range(3)):
                    nxt[mask^(1<<i)]+=a
        counts=nxt
    return counts.get(target,0)


def graph(rows):
    adjacency=[set() for _ in rows]
    ports=defaultdict(list)
    named={}
    def vertex():
        adjacency.append(set())
        return len(adjacency)-1
    def edge(i,j):
        adjacency[i].add(j)
        adjacency[j].add(i)
    for c,row in enumerate(rows):
        for j,i in enumerate(row):
            ports[i].append((c,j))
    for occurrences in ports.values():
        d=len(occurrences)
        parts=[[vertex() for _ in range(min(3,d))] for _ in range(max(1,d-2))]
        for part in parts:
            for a,b in combinations(part,2):
                edge(a,b)
        reserved=set()
        for left,right in zip(parts,parts[1:]):
            edge(left[-1],right[0])
            reserved.update((left[-1],right[0]))
        available=[v for part in parts for v in part if v not in reserved]
        assert len(available)==d
        for (c,j),v in zip(occurrences,available):
            edge(c,v)
            named[c,j]=v
    assert max(map(len,adjacency))<=3
    return adjacency,named


def match_count(adjacency,removed=frozenset()):
    @lru_cache(None)
    def go(unused):
        if not unused:
            return 1
        v=min((i for i in range(len(adjacency)) if unused&(1<<i)),
              key=lambda i:sum(bool(unused&(1<<j)) for j in adjacency[i]))
        return sum(go(unused^(1<<v)^(1<<j)) for j in adjacency[v]
                   if unused&(1<<j) and (min(v,j),max(v,j)) not in removed)
    return go((1<<len(adjacency))-1)


def matching_controls():
    count=0
    for rows in [[(0,1,2)],[(0,1,2),(0,1,3),(0,2,3)],
                 [(0,1,2),(0,2,3),(0,3,4),(0,4,5),(0,5,1)],
                 [(0,1,2)]*3]:
        adj,ports=graph(rows)
        assert match_count(adj)==omission_counts(rows)
        for c,row in enumerate(rows):
            for k in range(3):
                removed=frozenset((c,ports[c,j]) for j in range(3) if j!=k)
                assert match_count(adj,removed)==omission_counts(rows,{c:[k]})
                count+=1
    return count


def term_scans(rows,n):
    good=0
    by_minor=Counter()
    bad_c=Counter()
    for word in product((-1,1),repeat=n):
        failures=[c for c,row in enumerate(rows) if len({word[i] for i in row})==1]
        if not failures:
            good+=1
            for c,row in enumerate(rows):
                for k in range(3):
                    if word[row[(k+1)%3]]==word[row[(k+2)%3]]:
                        by_minor[c,k]+=1
        if len(failures)==1:
            bad_c[failures[0]]+=1
    scale=(-1)**len(rows)*2**n
    assert (scale*omission_counts(rows)-good)%3==0
    for c,row in enumerate(rows):
        for k in range(3):
            edge=omission_counts(rows,{c:[k]})
            assert (scale*edge+2*by_minor[c,k]-good+bad_c[c])%3==0
    return good


def dynamic_controls():
    rows=[r for r in combinations(range(6),3) if r[0]<3<=r[-1]]
    assert term_scans(rows,6)==2
    for i in range(5):
        term_scans(rows[i+1:],6)
    # A complete polarity link still holds after both redundant probe rows
    # are removed. Their first position is positive or opposite the reference.
    rows += [(1,0,3),(4,0,3)]
    scale=(-1)**len(rows)*2**6
    for a,b in product((-1,1),repeat=2):
        allowed={len(rows)-2:(0,1) if a==1 else (0,2),
                 len(rows)-1:(0,1) if b==1 else (0,2)}
        assert (scale*omission_counts(rows,allowed)-8*int(a==1 and b==-1))%3==0


if __name__=='__main__':
    print(f'{matching_controls()} restricted subcubic matching counts agreed with parity choices.')
    dynamic_controls()
    print('All tested port residues, redundant probes, and evidence deletions passed.')
