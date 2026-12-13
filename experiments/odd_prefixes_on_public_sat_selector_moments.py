"""Try actual SAT words at odd record prefixes of a public moment table.

The first entry takes a public moment evaluator. The second constructs its
evaluator from the written signed clauses on the bounded private-cell chart.
No selector, syndrome or target assignment is supplied to the latter.
"""
from functools import lru_cache
from itertools import product

import numpy as np

from sparse_public_pivots_for_a_first_verified_prism_pair import zero_first


def search(read,d,breadth=None):
    """read(prefix) returns an actual word or three odd record extensions."""
    if d<2:
        raise ValueError("order at least two")
    if breadth is None:
        breadth=d//2-1
    if not 0<=breadth<=d-2:
        raise ValueError("invalid branching depth")
    def descend(prefix):
        nonlocal visits
        visits+=1
        word,choices=read(prefix)
        if word is not None:
            return word,prefix
        if len(prefix)==d-2 or len(choices)<3:
            return None
        for choice in choices[:3 if len(prefix)<breadth else 1]:
            answer=descend(prefix+(choice,))
            if answer is not None:
                return answer
        return None
    visits=0
    return descend(()),visits


def extract(clauses,degree,moment,breadth=None):
    """Canonical variable blocks then clause blocks, as in gate_space.

    moment(S) accepts sorted distinct zero-based label indices. Its value
    is the contraction on S with all remaining slots filled by block totals.
    Return ((variable assignment, prefix), visits), or (None, visits).
    """
    clauses=tuple(tuple(row) for row in clauses)
    variables=sorted({abs(x) for row in clauses for x in row})
    if any(not v for v in variables):
        raise ValueError("literal zero")
    i=2*len(variables)
    packets=[]
    for row in clauses:
        scope=sorted(map(abs,row))
        if len(set(scope))!=3 or len(row)!=3:
            raise ValueError("proper triples only")
        ids=[]
        for values in product(range(2),repeat=3):
            w=dict(zip(scope,values,strict=True))
            if holds(row,w):
                ids.append(i)
                i+=1
        packets.append(ids)

    def read(prefix):
        def bit(i):
            return moment(tuple(sorted(set(prefix+(i,)))))
        w={x:bit(2*j+1) for j,x in enumerate(variables)}
        for row,labels in zip(clauses,packets,strict=True):
            if not holds(row,w):
                return None,[i for i in labels if bit(i)]
        return w,[]
    return search(read,degree,breadth)


def holds(row,w):
    return any(w[abs(x)]==int(x>0) for x in row)


def losses(clauses,bits):
    bad=0
    for i in range(0,len(clauses),1<<15):
        a=clauses[i:i+(1<<15)]
        bad+=int((~np.any(bits[np.abs(a)]==(a>0),axis=1)).sum())
    return bad


def project(row,word):
    return tuple(word[abs(x)-1] for x in sorted(row[1:],key=abs))


class Cell:
    """A fixed hub followed by up to four consecutive private variables.

    Each normalized local row is (is_hub_true, signed local x, signed local y).
    All variables have priority, then actual local record indicators in row
    order and lexicographic record order. A total contraction has odd mass.
    """
    def __init__(self,width,rows):
        self.width=width
        self.rows=rows
        self.domain=tuple(w for w in product(range(2),repeat=width)
                          if all(a or holds((x,y),(None,)+w) for a,x,y in rows))
        self.full=(1<<len(self.domain))-1
        if not self.full:
            return
        self.values=[sum(w[j]<<i for i,w in enumerate(self.domain))
                     for j in range(width)]
        self.records=[]
        coordinates=[m for b in self.values for m in (self.full^b,b)]
        for row in rows:
            tests=tuple(sum(1<<i for i,w in enumerate(self.domain)
                            if project(row,w)==pair) for pair in product(range(2),repeat=2))
            self.records.append(tests)
            coordinates.extend(tests)
        # One real row separates states. Thus the factorization into the
        # local pivots is also the product elimination on this chart.
        if not any(max(v.bit_count() for v in test)<=1 for test in self.records):
            raise ValueError("no separating local record")
        self.pivot=zero_first(self.full,coordinates)
        self.count=self.pivot.bit_count()
        assert self.count%2==1
        self.base=self.read(self.pivot)

    @lru_cache(maxsize=512)
    def read(self,mask):
        assert mask.bit_count()%2 and not (mask&~self.full)
        chosen=tuple((mask&b).bit_count()%2 for b in self.values)
        for row,records in zip(self.rows,self.records,strict=True):
            a,x,y=row
            if not a and not holds((x,y),(None,)+chosen):
                children=tuple(mask&r for r in records if (mask&r).bit_count()%2)
                assert len(children)==3
                return chosen,children
        return chosen,()


@lru_cache(maxsize=128)
def local(width,rows):
    return Cell(width,rows)


def hub_cells(clauses):
    """Load the chart from an int array in the displayed public row order."""
    if (clauses.ndim!=2 or clauses.shape[1]!=3 or clauses.dtype.kind!='i'
            or len(clauses)<4 or not np.all((clauses>=-3*len(clauses))
                                            &(clauses<=3*len(clauses)))):
        raise ValueError("wrong signed layout")
    first=int(clauses[0,0])
    if abs(first)!=1 or {tuple(x) for x in clauses[:4]}!={
            (first,x,y) for x in (2,-2) for y in (3,-3)}:
        raise ValueError("missing hub clauses")
    prev=3
    i=4
    while i<len(clauses):
        seen=set()
        block=[]
        while i<len(clauses):
            h,x,y=map(int,clauses[i])
            names={abs(x),abs(y)}
            if seen and names.isdisjoint(seen):
                break
            if (abs(h)!=1 or len(names)!=2 or min(names)<=prev or len(block)>=8):
                raise ValueError("overlap or nonlocal scope")
            seen.update(names)
            block.append((h==first,x-prev if x>0 else x+prev,y-prev if y>0 else y+prev))
            i+=1
        if len(seen)>4 or max(seen)!=prev+len(seen):
            raise ValueError("private name order")
        yield prev+1,local(len(seen),tuple(block))
        prev+=len(seen)


def public(clauses,d=20,breadth=None):
    """Received-only chart entry. The prefix uses (cell, filtered mask).

    The second split clause with its fixed first gate realizes each label.
    The final bits are indexed by positive variable name. Index zero is unused.
    Refuse outside the chart, on an empty cell or if the branch budget expires.
    """
    cells=[]
    pending=[]
    n=3
    counts={}
    try:
        for start,cell in hub_cells(clauses):
            if not cell.full:
                return None,{"empty":start}
            if cell.base[1]:
                pending.append(len(cells))
            counts[cell.count]=counts.get(cell.count,0)+1
            cells.append((start,cell))
            n+=cell.width
    except ValueError:
        return None,{"unsupported":True}
    base=np.zeros(n+1,dtype=np.uint8)
    base[1]=int(clauses[0,0]>0)
    for start,cell in cells:
        base[start:start+cell.width]=cell.base[0]

    def read(prefix):
        live=dict(prefix)
        bad=next((i for i in pending if i not in live),len(cells))
        for i,mask in live.items():
            if cells[i][1].read(mask)[1]:
                bad=min(bad,i)
        if bad==len(cells):
            word=base.copy()
            for i,mask in live.items():
                start,cell=cells[i]
                word[start:start+cell.width]=cell.read(mask)[0]
            return word,[]
        cell=cells[bad][1]
        children=cell.read(live.get(bad,cell.pivot))[1]
        return None,[(bad,mask) for mask in children]

    answer,visits=search(read,d,breadth)
    receipt=dict(cells=len(cells),counts=counts,visits=visits,bad=losses(clauses,base))
    if answer is None:
        return None,receipt
    word,path=answer
    receipt.update(path=path,loss=losses(clauses,word))
    if receipt["loss"]:
        raise ArithmeticError("bad literal return")
    return word,receipt

def eliminate(clauses,d,reverse=False):
    """The full, uncompressed square-free elimination order at fixed d.

    Return a public evaluator with repeated arguments contracted out.
    No low rank or low weight condition is supplied to the elimination.
    """
    from check_protected_offsets_by_full_binary_prism_tensors import Space,gate_space
    if d<2 or not clauses:
        raise ValueError("need nonempty clauses and order at least two")
    cells,conflict=gate_space(clauses)
    T=Space(cells,conflict,d)
    def equation(i):
        return sum(((m&i).bit_count()%2)<<j for j,m in enumerate(T.basis))
    total=equation(T.mu)
    if not total:
        return None
    rows={tuple(sorted(set(js))):equation(col) for js,col in T.units.items()}
    order=sorted(rows,key=lambda s:((-1 if reverse else 1)*len(s),s))
    bits=zero_first(total,(rows[s] for s in order))
    def moment(indices):
        if len(indices)>d:
            raise ValueError("too many slots")
        return (rows.get(indices,0)&bits).bit_count()%2 if indices else 1
    return moment


def unrestricted(clauses,d=20,reverse=False,breadth=None):
    """Start at the signed formula with zero-first ordinary moments."""
    clauses=tuple(tuple(row) for row in clauses)
    if not clauses:
        return ({},()),1
    moment=eliminate(clauses,d,reverse)
    if moment is None:
        return None,0
    return extract(clauses,d,moment,breadth)
