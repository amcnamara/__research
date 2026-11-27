"""Finite controls for polynomial images of monotone chains and dense subflat search."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product


def degree(table):
    coeff = list(table)
    width = 1
    while width < len(coeff):
        for start in range(0, len(coeff), 2*width):
            for i in range(start, start+width):
                coeff[i+width] ^= coeff[i]
        width *= 2
    return max((mask.bit_count() for mask, bit in enumerate(coeff) if bit), default=0)


def chain_checks():
    examples = 0
    # A sequence of phases is a map from an eight-point seed. Test its nested cuts.
    for phases in product(range(4), repeat=8):
        bits = [[int(p < i) for p in phases] for i in range(1, 4)]
        d = max(map(degree, bits))
        assert len(set(phases)) <= 2**d
        examples += 1
    for d in (1, 2, 3):
        L = 2**(d+1)-1
        phases = range(L+1)
        assert max(degree([int(p<i) for p in phases]) for i in range(1, L+1)) == d+1
    # Nonmonotone on a flat: middle gap is detected on at least 4^-d seed mass.
    linear = [[((mask & s).bit_count() % 2) ^ c for s in range(8)]
              for c, mask in product(range(2), range(8))]
    boundaries = 0
    for left, right in product(linear, repeat=2):
        loss = sum(a*(1-b) for a,b in zip(left,right))
        assert loss == 0 or Q(loss,8) >= Q(1,4)
        boundaries += 1
    return examples, boundaries


def field_product(x, y, degree_, modulus):
    value = 0
    while y:
        if y & 1:
            value ^= x
        x <<= 1
        if x >> degree_:
            x ^= modulus
        y >>= 1
    return value


def surjections():
    count = 0
    for k, mod in [(2,7), (3,11), (4,19), (5,37)]:
        half = 1 << (k-1)
        outputs = [field_product(half+u, half+v,k,mod)
                   for u,v in product(range(half),repeat=2)]
        assert set(outputs)==set(range(1,2**k))
        assert max(degree([(x >> i)&1 for x in outputs]) for i in range(k)) == 2
        count += len(outputs)
    return count


def flat_coverage():
    # Exhaust all subsets of eight words as candidate goods on a tagged slice.
    # Basis (1,2,4) with tag bit 8. This finite row law is realized via random
    # address labels querying a signed parity, including a half mass at row zero.
    row = {0:Q(1,2),9:Q(1,8),2:Q(1,8),12:Q(1,8),3:Q(1,8)}
    A = frozenset(range(8,16))
    shift_law = {s:sum(p for z,p in row.items() if (s & z).bit_count()%2==0) for s in A}
    spaces = {A:Q(1)}
    for _ in range(3):
        nxt=Counter()
        for space, weight in spaces.items():
            for z,p in row.items():
                nxt[frozenset(s for s in space if (s & z).bit_count()%2==0)] += weight*p
        spaces=nxt
    for good_mask in range(1,255):
        good=frozenset(s for s in A if good_mask >> (s-8)&1)
        covered={s for s in good if shift_law[s]>=Q(3,4)}
        expected=sum(Q(len(B & covered),len(good))*p for B,p in spaces.items())
        assert expected == sum(shift_law[s]**3 for s in covered)/len(good)
        best=max([Q(len(B),len(good)) for B in spaces if B<=good]+[Q(0)])
        exception=sum(p for B,p in spaces.items() if not B<=good)
        assert expected<=best+exception
    return 254


def all_pass_checks():
    # Directly verify the mask-average transfer for conjunctions, with a
    # nonuniform test law. No assumption that every finite test law is a PRG.
    counts=Counter({0:5,1:3,2:5,3:4,4:4,5:4,6:3,7:4})
    uniform=[Q(1,8)]*8
    other=[Q(counts[x],sum(counts.values())) for x in range(8)]
    checked=0
    for formulas in [(3,5,6),(1,3,7),(2,2,2),(0,2,7)]:
        vals=[[int((x&m)==m) for m in formulas] for x in range(8)]
        errors=[]
        for u in range(8):
            errors.append(sum((p-q)*(-1)**sum(v for j,v in enumerate(row) if u>>j&1)
                              for p,q,row in zip(other,uniform,vals)))
        diff=sum(p-q for p,q,row in zip(other,uniform,vals) if not any(row))
        assert diff==sum(errors)/8
        # With-replacement moments are averages of these all-pass events.
        for t in range(1,5):
            moment=sum(p*Q(row.count(0),3)**t for row,p in zip(vals,other))
            direct=sum(sum(p for row,p in zip(vals,other) if not any(row[j] for j in path))
                       for path in product(range(3),repeat=t))/3**t
            assert direct == moment
            checked+=1
    return checked


if __name__ == '__main__':
    print('monotone phase tables and local boundary checks', chain_checks())
    print('quadratic field-product seed words', surjections())
    print('coverage inequalities', flat_coverage())
    print('all-pass moment controls', all_pass_checks())
