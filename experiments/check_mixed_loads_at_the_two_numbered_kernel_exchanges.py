"""No conflict or field equations go to the mixed-degree receiver.

Full local normalized spaces are eliminated independently. Large controls
use the comparison records on an affine restriction and the retained site
multiplicities. Separate verifier reads both full generator matrices.
"""
from collections import Counter
from functools import cache
from itertools import permutations
from random import Random

from check_common_zeros_against_four_numbered_demand_rows import group_law
from counting_mixed_charge_degrees_on_affine_diagonals import (
    decide, loads, profile, splits, unmated,
)
from dense_checks_on_numbered_demand_intervals import Dense, center, checks, columns
from exact_normalized_diagonals_by_three_block_marginals import marginals, shift


@cache
def local(q,k):
    return tuple(marginals(shift(q,k)))


def variable(q,t,rng):
    """On each control half, distribute its affine mass over q colors.

    Include all seven records per comparison, in a fixed arbitrary order.
    The matched joint hit and complementary miss arise on the active half.
    On the opposite half there are two distinct hits and their joint miss.
    """
    for u in (t,t^1):
        a = [rng.getrandbits(186) for _ in range(q-1)]
        z = u
        for x in a:
            z ^= x
        a.append(z)
        for i,x in enumerate(a):
            y = a[i-1]
            yield from (x,u^x,0,x,y,u^x^y,0)


def embed(forms,rng):
    image = {1:1}
    out = []
    for x in forms:
        f = 0
        while x:
            j = x&-x
            if j not in image:
                image[j] = rng.getrandbits(186)
            f ^= image[j]
            x ^= j
        out.append(f)
    return out


def gates():
    rng = Random(287240)
    for q in (3,5):
        for k in (None,0,1):
            forms = local(q,k)
            counts = Counter(forms)
            if k is None:
                u = unmated(counts)
                for t in (forms[1],forms[1]^1):
                    assert len(splits(u,t)) == q
                    assert sum(counts[x]*counts[y] for x,y in splits(u,t)) == q
                t = rng.getrandbits(60)
                honest = Counter(variable(q,t,rng))
                for s in (t,t^1):
                    pairs = splits(unmated(honest),s)
                    assert len(pairs)==q
                    assert sum(honest[x]*honest[y] for x,y in pairs) == q*(4 if q==3 else 3)
            else:
                c = sum(n==13 and counts[x^1]==10 for x,n in counts.items())
                assert c == (2 if q==5 and k==0 else 0)
            print("exact gate",q,k,len(forms),len(counts),len(unmated(counts)))
    # Independent changes of basis and a common signed control across
    # twelve gates, with no packet or prime names left on the forms.
    masks = [rng.getrandbits(158) for _ in range(4)]
    counts = Counter()
    for j,t in enumerate(masks):
        for q in [3]*j+[5]*(3-j):
            forms = local(q,None)
            v = forms[1]
            linear = v & -2
            leading = linear&-linear
            col = list({a for x in forms for a in range(x.bit_length()) if x>>a&1})
            image = {a:rng.getrandbits(189) if a else 1 for a in col}
            p = leading.bit_length()-1
            image[p] = t^rng.randrange(2)
            for a in col:
                if a!=p and v>>a&1:
                    image[p] ^= image[a]
            for x in forms:
                value = 0
                while x:
                    value ^= image[(x&-x).bit_length()-1]
                    x ^= x&-x
                counts[value] += 1
    degree = loads(counts,[x^b for x in masks for b in (0,1)])
    assert all(degree[x]==degree[x^1]==15-2*j for j,x in enumerate(masks))
    print("combined",len(counts),[degree[x] for x in masks])


def retained(p,rng):
    """One compressed counter of retained forms. Its keys carry no role tags."""
    x = {i:rng.getrandbits(52) for i in range(1,p.start)}
    marker = x[1]
    C = Counter()
    for i in range(6,p.last):
        C[x[i]] = C[x[i]^1] = 61
    C[marker] = C[marker^1] = 3
    for q,seq,_ in p.packets:
        for y in seq:
            if abs(y)==p.last:
                C.update(embed(local(q,int(y<0)^p.sign),rng))
            else:
                C.update(variable(q,x[abs(y)]^int(y<0),rng))
    return C,marker


def run(order,k,seed):
    g = columns()
    g[5] = [g[5][i] for i in order]+g[5][len(order):]
    a,b = [group_law(q,g[q]) for q in (3,5)]
    uncovered = sum(not x&y for x in a for y in b)
    p = Dense({q:checks(q,g[q]) for q in g},k,seed)
    counts,marker = retained(p,Random(seed+3))
    report = profile(counts,marker)
    print("read",order,k,len(counts),counts.total(),report,decide(report),uncovered)
    return report,uncovered


def boundary():
    g = columns()
    a = group_law(3,g[3])
    deg = {}
    for q in (3,5):
        h = checks(q,g[q])
        deg[q] = [sum(abs(center(r[i],q)) for r in h) for i in range(110)]
    stats = Counter()
    for order in permutations(range(4)):
        b = group_law(5,[g[5][i] for i in order]+g[5][4:])
        maximum = max(3*deg[3][i]+5*deg[5][j] for i,j in enumerate(order))
        stats[maximum,sum(not x&y for x in a for y in b)] += 1
    assert stats=={(898,0):12,(904,0):6,(904,1):6}
    print("extra orders",stats)


def main():
    gates()
    boundary()
    for k in (0,1):
        p,v = run([1,0],k,13286+k)
        q,w = run([2,1,0],k,62110+k)
        assert (v,w)==(0,1)
        assert decide(p)==(k,) and decide(q)==(0,1)
    # A hostile extra exchange on two ordinary systematic labels.
    bad,n = run([1,0,2,3,4,6,5],1,49208)
    assert bad==p and n>0 and decide(bad)==(1,)


if __name__=="__main__":
    main()
