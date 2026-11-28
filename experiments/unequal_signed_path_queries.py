"""Check two-rate sign-query allocations, tilt bounds and the central rate coefficient."""

from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, product
from math import ceil, comb

from signed_path_thermal_query_threshold import binomial, proposal_counts


def adaptive(n1, n2, reads):
    n, k = n1+n2, n1+n2-reads
    laws = defaultdict(Counter)
    for coin, hidden in product(range(2), range(1 << n)):
        available = [list(range(n1)), list(range(n1, n))]
        values = []
        for step in range(reads):
            chosen = (coin+sum(values)+step) % 2
            if not available[chosen]:
                chosen ^= 1
            site = available[chosen].pop((2*sum(values)+step) % len(available[chosen]))
            values.append((hidden >> site) & 1)
        errors = hidden ^ sum(1 << i for i in range(n) if (i+coin+sum(values))%3 == 1)
        missing = tuple(sum((errors >> i) & 1 for i in group) for group in available)
        totals = ((errors & ((1 << n1)-1)).bit_count(), (errors >> n1).bit_count())
        h1, h2 = (a-b for a,b in zip(totals, missing))
        laws[len(available[0]), h1, h2][missing] += 1
    for (l, _, _), counts in laws.items():
        total = sum(counts.values())
        for i, j in product(range(l+1), range(k-l+1)):
            assert counts[i,j]*(1 << k) == total*comb(l,i)*comb(k-l,j)
    return 2 << n


def mask_atoms(n1, n2, k):
    p1, p2 = Fraction(1,5), Fraction(1,3)
    t1, t2 = binomial(n1,p1), binomial(n2,p2)
    keys = [(l,a,b) for l in range(max(0,k-n2), min(k,n1)+1)
            for a in range(n1-l+1) for b in range(n2-k+l+1)]
    raw = {key: 1 + (3*key[0] + (key[1]+1)*(key[2]+2))%9 for key in keys}
    normalizer = sum(raw.values())
    counts = Counter()
    for (l, a, b), w in raw.items():
        for i,j in product(range(l+1),range(k-l+1)):
            counts[a+i,b+j] += Fraction(w*comb(l,i)*comb(k-l,j), normalizer*(1 << k))
    assert sum(counts.values()) == 1
    scalar = sum((t1[i]*t2[j])**2 / q for (i,j),q in counts.items())
    for z in (Fraction(1,2),Fraction(2,3),Fraction(9,10)):
        expectation = (1-p1+p1*z)**n1 * (1-p2+p2*z)**n2
        assert expectation**2 <= scalar * ((1+z*z)/2)**k
    checked = 0
    for hidden in (0, (1 << (n1+n2))//3):
        law = Counter()
        for l in range(max(0,k-n2), min(k,n1)+1):
            for left, right in product(combinations(range(n1),l),combinations(range(n1,n1+n2),k-l)):
                unread = sum(1 << i for i in (*left,*right))
                for y in range(1 << (n1+n2)):
                    wrong = (y ^ hidden) & ~unread
                    a = (wrong & ((1 << n1)-1)).bit_count()
                    b = (wrong >> n1).bit_count()
                    denom = comb(n1,l)*comb(n2,k-l)*comb(n1-l,a)*comb(n2-k+l,b)
                    law[y] += Fraction(raw[l,a,b], normalizer*(1 << k)*denom)
        assert sum(law.values()) == 1
        direct = 0
        for y,q in law.items():
            i = ((y ^ hidden) & ((1 << n1)-1)).bit_count()
            j = ((y ^ hidden) >> n1).bit_count()
            layer = comb(n1,i)*comb(n2,j)
            assert q*layer == counts[i,j]
            direct += (t1[i]*t2[j]/layer)**2 / q
            checked += 1
        assert direct == scalar
    return checked


def rate_control():
    # At the smaller stationary root the central rate has a local minimum.
    def entropy(x, p):
        return x*(x/p).ln() + (1-x)*((1-x)/(1-p)).ln()

    with localcontext() as context:
        context.prec = 55
        checked = 0
        for p in (Decimal(1)/8, Decimal(1)/5, Decimal(1)/3, Decimal(2)/5):
            a = 1-p
            coefficient = 1/(4*p*p)
            slope = -a/(2*p)
            cubic = (3/(4*p*p) - 3*slope/p**2 + 3*slope**2/p**2
                     + slope**3*(2/a**2-2/p**2))/6
            previous = None
            for power in (4,6,8):
                eps = Decimal(10)**-power
                c = 2*p+eps
                linear = a*a*c+2*p*p
                root = 2*p*p/(linear + (linear**2-4*(a*a+p*p)*p*p).sqrt())
                rate = 2*entropy(root,p)-c*entropy(root/c,Decimal(1)/2)
                residual = abs((rate/eps**2+coefficient)/eps - cubic)
                assert residual < cubic/20
                if previous is not None:
                    assert 50*residual < previous
                previous = residual
                checked += 1
    return checked


def class_cost(n, k, p):
    # Extra signs can be queried and ignored when the one-class proposal uses
    # fewer reads than its budget.
    q = proposal_counts(n, max(k, ceil(2*p*n)))
    return sum(a*a/b for a,b in zip(binomial(n,p),q))


if __name__ == "__main__":
    traces = atoms = 0
    for n1, n2 in ((1,2), (2,3), (3,3)):
        for k in range(n1+n2+1):
            traces += adaptive(n1, n2, n1+n2-k)
            atoms += mask_atoms(n1,n2,k)
    p1, p2, epsilon = Fraction(1,5), Fraction(1,3), Fraction(1,10)
    cold, warm = (1-p1,p1), (1-p2,p2)
    mixed = sum((cold[i]*warm[j])**2 / ((1-epsilon)*cold[i]/2 + epsilon*warm[j]/2)
                for i,j in product(range(2), repeat=2))
    assert mixed == Fraction(2166365,1973432) < 1+(1-2*p2)**2
    print(f"Verified {traces} adaptive traces and {atoms} joint atoms, including extremal counts.")
    print(f"One read on two edges: mixed moment {mixed}, best fixed split {1+(1-2*p2)**2}.")
    print(f"Checked {rate_control()} stationary expansions at 55-digit precision.")
    for n in (30, 120):
        k1, k2 = 2*n//5, 2*n//3
        selective = class_cost(n,k1,p1)*class_cost(n,k2,p2)
        uniform_split = (k1+k2)//2
        balanced = class_cost(n,uniform_split,p1)*class_cost(n,k1+k2-uniform_split,p2)
        print(f"{2*n} total edges, {k1+k2} unread: targeted split {float(selective):.7f}, "
              f"equal class split {float(balanced):.7f}.")
