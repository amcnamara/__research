"""Eliminate one whole affine restriction before enumerating any assignments.

A diagonal is counted only when a single normalized tensor satisfies all
its bits and all the imposed slot equations. A budget miss is a refusal.
"""
from dataclasses import dataclass

from check_protected_offsets_by_full_binary_prism_tensors import gate_space,locations
from pinning_public_field_lists_through_all_selector_slots import FiberPins,basis,evaluate,span


@dataclass
class Diagonals:
    origin: int
    directions: dict

    @property
    def size(self):
        return 1<<len(self.directions)


def restrict(P,columns,t):
    """Columns are the h-bit values of singleton indicators under M.

    t is the h-bit target. The inputs P.coordinates are an affine base
    tensor and the normalized direction kernel, one row per tensor.
    """
    if len(columns)!=P.length or t<0 or any(x<0 for x in columns):
        raise ValueError("nonnegative columns and target required")
    if not P.coordinates:
        return None
    extent=max(x.bit_length() for _,_,row in P.coordinates for x in row)
    h=max(max(columns),t).bit_length()
    masks=[sum(1<<i for i,c in enumerate(columns) if (c>>j)&1) for j in range(h)]
    pattern=sum(1<<(extent*j) for j in locations(t))

    def pack(entry):
        diag,total,slices=entry
        z=sum(evaluate(slices,m)<<(extent*j) for j,m in enumerate(masks))
        # Each copy of total is shorter than 2^extent, so shifts are disjoint.
        return z^(pattern*total),diag

    pivots={}
    def reduce(x,diag):
        while x and x.bit_length() in pivots:
            a,v=pivots[x.bit_length()]
            x^=a
            diag^=v
        return x,diag

    directions=[]
    for term in P.coordinates[1:]:
        x,diag=reduce(*pack(term))
        if x:
            pivots[x.bit_length()]=x,diag
        else:
            directions.append(diag)
    x,origin=reduce(*pack(P.coordinates[0]))
    return None if x else Diagonals(origin,basis(directions))


def read(P,columns,t,cap):
    """Empty tuple for no hit, None when there are too many diagonals."""
    if cap<1:
        raise ValueError("positive budget required")
    found=restrict(P,columns,t)
    if found is None:
        return ()
    if found.size>cap:
        return None
    genuine=[]
    for mask in span(found.origin,found.directions):
        assert evaluate(columns,mask)==t
        v=tuple(mask>>i&1 for i in range(P.length))
        if P.selector(v):
            genuine.append(v)
    return tuple(genuine)


def public(clauses,degree,trials,cap):
    """Try a fixed finite sequence of (columns, target) from the public law."""
    clauses=tuple(tuple(row) for row in clauses)
    names=sorted({abs(x) for row in clauses for x in row})
    if not clauses:
        return {}
    if not all(len(set(map(abs,row)))==len(row)==3 and 0 not in row for row in clauses):
        raise ValueError("proper ternary input")
    P=FiberPins(*gate_space(clauses),degree)
    for columns,t in trials:
        hit=read(P,columns,t,cap)
        if hit:
            word={v:hit[0][2*i+1] for i,v in enumerate(names)}
            if not all(any(word[abs(x)]==(x>0) for x in row) for row in clauses):
                raise ArithmeticError("literal check failed")
            return word
    return None


def fresh(length,h,attempts,rng):
    """Independent affine buckets. attempts and h must be polynomially capped."""
    for _ in range(attempts):
        yield tuple(rng.getrandbits(h) for _ in range(length)),rng.getrandbits(h)
