"""Recover the variable triples of the sparse charge observation without any conflicts.

Columns are sorted sets of binary coefficients, 0 denoting the constant.
Neither the width nor the sparse order of those coordinates identifies a role.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import product

LINES = ((1,2,3),(1,4,5),(1,6,7),(2,4,6),(2,5,7),(3,4,7),(3,5,6))


def inv(f):
    return f[1:] if f and f[0]==0 else (0,)+f


def plus(*fs):
    value = set()
    for f in fs:
        value.symmetric_difference_update(f)
    return tuple(sorted(value))


def insert(basis, vector, new):
    """If dependent return its coordinates, else insert new as a basis name."""
    v = set(vector)
    which = set()
    while v:
        p = max(v)
        if p not in basis:
            which.add(new)
            basis[p] = v,which
            return (new,)
        old,coeff = basis[p]
        v.symmetric_difference_update(old)
        which.symmetric_difference_update(coeff)
    return tuple(sorted(which))


def reduce_modulo(rows, vector):
    left = []
    v = set(vector)
    while v:
        i = max(v)
        if i in rows:
            v.symmetric_difference_update(rows[i])
        else:
            left.append(i)
            v.remove(i)
    return tuple(left)


@dataclass(slots=True)
class Plane:
    basis: tuple
    freq: tuple
    atoms: tuple
    scope: tuple

    def copies(self):
        return min(self.freq[1:])


class Quotient:
    def __init__(self,columns,marker):
        self.length = len(columns)
        found = {f:i for i,f in enumerate(columns)}
        self.marker = found[marker]
        self.repetitions = {f:k for f,k in Counter(columns).items() if k>1}
        self.opposite = opp = {i:found[inv(f)] for i,f in enumerate(columns) if inv(f) in found}
        assert all(opp[j]==i for i,j in opp.items())
        assert self.marker in opp
        del found
        self.literal = literal = {columns[i]:i for i in opp}
        self.cols = {i:columns[i] for i in opp}
        self.base = {i:min(i,j) for i,j in opp.items()}
        subspace = {0:{0}}
        for i,j in opp.items():
            if i<j:
                v = reduce_modulo(subspace,columns[i])
                assert v
                subspace[v[0]] = v

        # Only multiplicities and linear independence drive the pivot rule.
        tag = {}
        freq,atoms,pts = [],[],[]
        for i,f in enumerate(columns):
            if i in opp:
                continue
            key = reduce_modulo(subspace,f)
            assert key
            k = tag.get(key)
            if k is None:
                tag[key] = k = len(freq)
                pts.append(key)
                freq.append(0)
                atoms.append([])
            freq[k] += 1
            if f not in atoms[k]:
                atoms[k].append(f)
                assert len(atoms[k])<=8
        del tag,subspace
        basis = {}
        pid = {}
        for i in sorted(range(len(pts)),key=lambda j:(-freq[j],len(pts[j]),j)):
            support = insert(basis,pts[i],i)
            assert 1<=len(support)<=3 and support not in pid
            pid[support] = i
        self.rank,self.classes = len(basis),len(pts)
        del basis,pts
        self.planes = {}
        for names in pid:
            if len(names)!=3:
                continue
            keys = [None]+[pid[tuple(t for a,t in enumerate(names) if j>>a&1)]
                           for j in range(1,8)]
            rows = tuple(tuple(atoms[i]) if i is not None else () for i in keys)
            counts = tuple(freq[i] if i is not None else 0 for i in keys)
            variables = set()
            for i,j,k in LINES:
                for triple in product(rows[i],rows[j],rows[k]):
                    label = literal.get(plus(*triple))
                    if label is not None:
                        variables.add(self.base[label])
            assert len(variables)==3
            s = tuple(sorted(variables))
            assert s not in self.planes
            self.planes[s] = Plane(names,counts,rows,s)
