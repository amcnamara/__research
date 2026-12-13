"""Scalar reader after a hybrid step. Never guesses the active slot subset."""

from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import ceil
from operator import xor
from random import Random

from majority_on_uniform_reached_regular_syndromes import Evaluation
from near_uniform_protected_syndromes_by_affine_sampling import Field
from recovering_a_selector_from_a_public_scalar_prediction import spectrum
from weak_literal_advice import Field as PolynomialField
from weak_literal_advice import interpolate, polynomial_roots


def root_list(code, observations, rho):
    """Rows are centered rational scores in [-1,1] on (slope, form).

    Coefficients may be arbitrary field symbols. Only their supports are used.
    """
    q, k = code.q, code.length
    if not isinstance(rho,F) or not 0 < rho <= 1 or q*rho*rho < 16*k or k < 2:
        raise ValueError("uncertified budget")
    if len(observations) != q or any(len(r) != q or any(abs(x)>1 for x in r)
                                     for r in observations):
        raise ValueError("scalar score shape")
    scores = [[abs(F(c,q)) for c in spectrum([F(1-x,2) for x in row])]
              for row in observations]
    assert sum(y*y for r in scores for y in r) <= q
    if sum(max(r) for r in scores) < q*rho:
        return ()
    # Fast path for exact characters. A different polynomial agrees with the
    # interpolated one on too few arguments to meet even the absolute score.
    if all(sum(bool(s) for s in row) == 1 for row in scores):
        hard = [r.index(max(r)) for r in scores]
        a = code.field_coefficients(hard[:k]+[None]*(q-k))
        if a is not None and list(code.evaluate(a)) == hard:
            assert k-1 < q*rho
            return (a,)
    field = PolynomialField(q ^ code.mul[2][q//2])
    assert field.table == code.mul
    cap, scale = ceil(8/rho), 1
    while True:
        rows = [{i:r for i,c in enumerate(row) if (r := int(scale*c)-1) > 0}
                for row in scores]
        cost = sum(r*(r+1)//2 for row in rows for r in row.values())
        last = ceil(q*(scale*rho-2))-1
        n = last//(k-1)
        if last >= 0 and (n+1)*(last+1)-(k-1)*n*(n+1)//2 > cost:
            break
        assert scale < cap
        scale = min(cap, 2*scale)
    deg, g = interpolate(rows,k,field)
    assert deg <= last
    return tuple(a for a in sorted(polynomial_roots(g,k,field))
                 if sum(r[y] for r,y in zip(scores,code.evaluate(a))) >= q*rho)


def supports(code, observations, rho, exps):
    for a in root_list(code,observations,rho):
        yield tuple(int(a[j] != 0) for j in exps)


def read(field, d, length, slots, score, rho, validate):
    """Scan all scalar fibers on a fixed public deterministic score table.

    The score callback receives origin, direction, hash argument and final form.
    A caller must keep its random seed fixed. The validation callback performs
    the original formula check. This full scan has q^(4d) scale, even on NO.
    """
    q = field.q
    step = 1 << (slots-1).bit_length()
    exps = [step*(j+1)-1 for j in range(length)]
    code = Evaluation(q,field.modulus,step*length)
    def observe(xs):
        u, v = [], []
        for i in range(0,len(xs)-4,4):
            u.extend(xs[i:i+2])
            v.extend(xs[i+2:i+4])
        a,b,t,h = xs[-4:]
        y = F(score(tuple(u+[a]),tuple(v+[b]),t,h))
        if not 0 <= y <= 1:
            raise ValueError("probability required")
        return y
    mean = sum(map(observe, product(range(q),repeat=4*d)))/q**(4*d)
    for i in range(d):
        for fixed in product(range(q),repeat=4*d-4):
            lo,hi = fixed[:4*i],fixed[4*i:]
            for alpha, aux in product(range(q),repeat=2):
                def entry(b,h):
                    a = code.mul[alpha][b]
                    four = (a,b,aux,h) if i == d-1 else (a,h,b,aux)
                    return observe(lo+four+hi) - mean
                rows = [[entry(b,h) for h in range(q)] for b in range(q)]
                for label in supports(code,rows,rho,exps):
                    if validate(label):
                        return label
    return None


def native():
    rng = Random(391)
    q = 4096
    f = Field(q)
    hidden = [j for j in range(1024) if j.bit_count() <= 2]
    assert len(hidden) == 56
    exposed = 0
    for _ in range(32):
        u,v = [tuple(rng.randrange(q) for _ in range(2)) for _ in range(2)]
        t = reduce(xor, (f.form(z,h,1024) for z,h in f.sample(u,v,16)))
        assert not any((t >> j) & 1 for j in hidden)
        exposed += t >> 1023
    assert 0 < exposed < 32
    print("native low-weight positions killed, lines reading high bit",len(hidden),exposed)


def check():
    q, k = 256, 4
    f = Field(q)
    code = Evaluation(q,f.modulus,k)
    exps = [1,3]
    table = code.evaluate([0,1,0,1])
    for last in (False,True):
        obs = []
        for b in range(q):
            # Ratio two. Both slots contribute and their coefficients are
            # hidden from the reader. In the front mode the mask slope is 7.
            y = [table[code.mul[b][a]] for a in (2,3)]
            shifted = code.mul[y[1]][2] if last else y[1]
            phase = 0 if last else (y[1]&7).bit_count()%2
            obs.append([F((-1)**(((y[0]^shifted)&h).bit_count()+phase),2)
                        for h in range(q)])
        result = tuple(supports(code,obs,F(1,2),exps))
        assert result == ((1,1),)
        print("last, support",last,result)
    assert not root_list(code,[[0]*q]*q,F(1,2))


if __name__ == "__main__":
    native()
    check()
