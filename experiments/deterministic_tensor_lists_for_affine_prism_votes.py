"""Binary tensor lists for the protected affine layout.

For each fixed order, enumerate boundedly many row anchors and their listed
strings. The proof uses random anchors only to bound this deterministic loop.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import chain, combinations, product

from majority_on_uniform_reached_regular_syndromes import LinearForms, Product, cost
from weak_literal_advice import Field, interpolate, polynomial_roots

BASE = F(63,128)
TARGET = F(27,64)


def hard_distance(x,y):
    return sum(a!=b for a,b in zip(x,y,strict=True))


def scalar_interpolate(code, row, radius):
    """For the ample fields use multiplicity interpolation over their exact basis."""
    q = code.q
    # In this polynomial basis X times X^(log Q - 1) is the low part of the modulus.
    field = Field(q ^ code.mul[2][q//2])
    assert field.table == code.mul
    degree = max(1,code.length-1,q//64)
    num = [[q-2*hard_distance(row[q*i:q*(i+1)],v) for v in code.forms.words]
           for i in range(q)]
    if not 0 <= radius <= F(43,100):
        raise ValueError("unproved scalar radius")
    # A vanishing polynomial of weighted degree D gives at most D/degree
    # coefficient series. Try smaller scales only with the same guarantee.
    for scale in (2,4,8,16,32,64,128,256):
        ms = [{y:s for y,c in enumerate(r) if (s:=scale*c//q-1)>0} for r in num]
        budget = sum(s*(s+1)//2 for r in ms for s in r.values())
        upper = (scale*(1-2*radius)-2)*q
        if upper<=0:
            continue
        v = -(-upper.numerator//upper.denominator)-1
        h = v//degree
        if (h+1)*(v+1)-degree*h*(h+1)//2 > budget:
            break
    else:
        raise ValueError("scalar multiplicities require a larger field")
    bound,poly = interpolate(ms,degree+1,field)
    assert bound < upper
    roots = polynomial_roots(poly,code.length,field)
    return tuple(code.encoding(a) for a in sorted(roots)
                 if max(a)<=1 and hard_distance(code.encoding(a),row)<=radius*code.width)


def anchor_count(total, bad, good, slack, cap):
    """First r with total*(bad/good)^r < slack, capped by a zero-error choice."""
    if not 0<=bad<good or slack<=0 or cap>good:
        raise ValueError("a positive agreement margin is required")
    r = 0
    while r<cap and total>=slack:
        total *= bad
        slack *= good
        r += 1
    return r


def enumerate_anchors(lists, depth):
    pos = [j for j,w in enumerate(lists) if w]
    for js in combinations(pos,depth):
        for values in product(*(lists[j] for j in js)):
            yield tuple(zip(js,values))


class BinaryLists:
    """Products of identical scalar codes, ordered by increasing axis."""

    def __init__(self, base, order, original=None):
        original = original or order
        if not 1<=order<=original:
            raise ValueError("positive binary order required")
        self.order = order
        self.base = base
        self.sub = BinaryLists(base,order-1,original) if order>1 else None
        self.code = Product(self.sub.code,base) if self.sub else base
        self.width = self.code.width
        # The finite controls also use shorter scalar codes. The interpolation
        # guarantee uses distance >= 63/128 on the stated growing family.
        delta = min(BASE,F(base.distance,base.width))
        self.unit = TARGET+F(original-1,256*original)
        self.radius = (TARGET+F(original-order,256*original))*delta**(order-1)
        self.allowed = int(self.radius*self.width)
        self.trials = 0

    def scalar(self,row):
        if isinstance(self.base,LinearForms):
            words = self.base.words
        elif self.base.length<=self.base.q.bit_length()-1:
            words = (self.base.encoding(v) for v in product((0,1),repeat=self.base.length))
        else:
            return scalar_interpolate(self.base,row,self.unit)
        return tuple(w for w in words if hard_distance(w,row)<=self.unit*self.base.width)

    @lru_cache(maxsize=4096)
    def hard(self,row):
        if len(row)!=self.width or any(b not in (0,1) for b in row):
            raise ValueError("hard binary center required")
        if not self.sub:
            return self.scalar(row)
        a,b = self.sub.width,self.base.width
        rows = [self.sub.hard(row[j*a:(j+1)*a]) for j in range(b)]
        columns = [self.scalar(row[i::a]) for i in range(a)]
        need = b-self.allowed//(self.sub.allowed+1)
        missing = self.allowed//(int(self.unit*b)+1)
        cap = b-self.base.distance+1
        depth = anchor_count(2*sum(map(len,columns)),cap-1,need,
                             self.sub.code.distance-missing,cap)
        answers = set()
        for anchors in enumerate_anchors(rows,depth):
            self.trials += 1
            surviving = []
            for i,col in enumerate(columns):
                keep = [v for v in col if all(v[j]==w[i] for j,w in anchors)]
                surviving.append(keep[0] if len(keep)==1 else (None,)*b)
            recovered = []
            for r in zip(*surviving):
                value = self.sub.code.decode(r)
                if value is None:
                    break
                recovered.append(value)
            else:
                word = tuple(chain.from_iterable(recovered))
                if (hard_distance(word,row)<=self.allowed and
                        all(self.base.decode(c)==c for c in zip(*recovered))):
                    answers.add(word)
        return tuple(sorted(answers))

    def errors_and_erasures(self, row):
        if len(row)!=self.width:
            raise ValueError("wrong projection length")
        answers = set()
        for replacement in (0,1):
            hard = tuple(replacement if b is None else b for b in row)
            answers.update(w for w in self.hard(hard) if cost(row,w)<=2*self.radius*self.width)
        return tuple(sorted(answers))
