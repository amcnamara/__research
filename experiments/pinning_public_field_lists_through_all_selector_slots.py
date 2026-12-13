"""Public field tests with one pinned parity in every remaining selector fiber.

The reference routine treats binary tensor slots exactly by elimination.
No verifier, address or unknown word is supplied in making the lists.
"""

from fractions import Fraction as F
from functools import reduce
from itertools import combinations, combinations_with_replacement, product
from operator import xor

from check_protected_offsets_by_full_binary_prism_tensors import Space, gate_space, locations
from interpolating_public_field_lists_before_a_paired_verification import recover
from near_uniform_protected_syndromes_by_affine_sampling import Field
from weak_literal_advice import Field as TableField


def evaluate(values, x):
    return reduce(xor, (values[i] for i in locations(x)), 0)


def residual(rows, x):
    while x and x.bit_length() in rows:
        x ^= rows[x.bit_length()]
    return x


def basis(items):
    pivots={}
    for x in items:
        x=residual(pivots,x)
        if x:
            pivots[x.bit_length()]=x
    return pivots


def span(origin,pivots):
    result=[origin]
    for p in pivots.values():
        result += [x^p for x in result]
    return result


class FiberPins:
    """One program per public instance. No positive running-time promise needed."""
    def __init__(self, groups, conflict, d):
        if d<2 or not groups or any(not group for group in groups):
            raise ValueError("nonempty label blocks and tensor order at least two")
        T=Space(groups,conflict,d)
        self.length=T.n
        self.groups=groups
        self.conflict=conflict
        one=next((u for u in T.basis if (u&T.mu).bit_count()%2),0)
        self.coordinates=[]
        if not one:
            return
        # One point of the normalized space and a basis for the zero-total kernel.
        terms=[one]+[u^one if (u&T.mu).bit_count()%2 else u for u in T.basis if u!=one]
        fibers=tuple(tuple(T(i,*J) for i in range(T.n))
                     for J in combinations_with_replacement(range(T.n),d-1))
        for tensor in terms:
            diag=sum(1<<i for i in range(T.n) if T(*([i]*d))&tensor)
            # Flatten coefficient i into one bit vector over all remaining tuples.
            columns=[sum(1<<j for j,f in enumerate(fibers) if f[i]&tensor)
                     for i in range(T.n)]
            block=reduce(xor,(columns[i] for i in groups[0]))
            self.coordinates.append((diag,block,columns))

    def lists(self,field,z):
        """Return the affine and constrained lists in one field row."""
        if not self.coordinates:
            return set(),set()
        powers=tuple(field.powers(z,self.length))
        values=[evaluate(powers,t[0]) for t in self.coordinates]
        plain=set(span(values[0],basis(values[1:])))
        # Since each symbol is a packed tuple of binary linear forms, use
        # one bit plane per form when comparing to the block contractions.
        extent=max(1,max(t.bit_length() for _,_,row in self.coordinates for t in row))
        masks=[sum(1<<j for j,x in enumerate(powers) if (x>>h)&1)
               for h in range(field.width)]
        lhs=[sum(evaluate(row,s)<<(h*extent) for h,s in enumerate(masks))
             for _,_,row in self.coordinates]
        pinned=set()
        for y in plain:
            # Shift a bit pattern by multiples of extent. The copies have
            # disjoint support, so ordinary integer multiplication is exact.
            pattern=sum(1<<(h*extent) for h in locations(y))
            rows=[b^(r*pattern) for b,(_,r,_) in zip(lhs,self.coordinates,strict=True)]
            if not residual(basis(rows[1:]),rows[0]):
                pinned.add(y)
        return plain,pinned

    def selector(self,v):
        picked=[i for i,b in enumerate(v) if b]
        return (len(v)==self.length and all(sum(v[i] for i in g)==1 for g in self.groups)
                and not any(self.conflict(i,j) for i,j in combinations(picked,2)))


def public(clauses,d,field,guess):
    """None means insufficient score. Only actual selections may leave this stage."""
    problem=FiberPins(*gate_space(clauses),d)
    choices=[problem.lists(field,a)[1] for a in range(field.q)]
    candidates=recover(TableField(field.modulus),problem.length,choices,guess)
    if candidates is None:
        return None
    return tuple(v for v in candidates if problem.selector(v))


def strength(choices):
    return sum(F(1,len(s)) for s in choices)


def real():
    # Deliberately small field on literal SAT clauses. Also check NO behavior.
    E=Field(256)
    for sign in (1,-1):
        sat=((sign,2,-3),)
        problem=FiberPins(*gate_space(sat),3)
        truth={tuple(int(i in pick) for i in range(problem.length))
               for pick in product(*problem.groups)
               if all(not problem.conflict(i,j) for i,j in combinations(pick,2))}
        ordinary,pinned=zip(*(problem.lists(E,a) for a in range(E.q)))
        assert len(truth)==7
        assert all(c=={E.eval(v,z) for v in truth} for z,c in enumerate(pinned))
        assert strength(ordinary)<problem.length-1<=strength(pinned)
        table=TableField(E.modulus)
        assert recover(table,problem.length,ordinary,1) is None
        assert all(problem.selector(v) for v in truth)
        print("literal sign,L,Q,strengths,verified true words",sign,problem.length,E.q,
              strength(ordinary),strength(pinned),len(truth),flush=True)
    # Short decoder control. Give no high coefficients to either method.
    E=Field(16)
    sat=((1,2),)
    P=FiberPins(*gate_space(sat),3)
    plain,pinned=zip(*(P.lists(E,a) for a in range(E.q)))
    assert strength(plain)==F(13,2) < 7 <= strength(pinned)==F(15,2)
    assert recover(TableField(E.modulus),P.length,plain,0) is None
    got=public(sat,3,E,0)
    truth=tuple(v for v in product((0,1),repeat=P.length) if P.selector(v))
    assert len(truth)==3 and tuple(sorted(got))==truth
    assert public(((1,),(-1,)),2,E,0)==()
    print("decoder, Q=16, no guesses",strength(plain),strength(pinned),got)

if __name__=="__main__":
    real()
