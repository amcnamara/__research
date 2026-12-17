"""Finite controls for weighting by f^2 before testing an affine guard.

Use a signed mass on five logical bits, and four independent private bits.
This is a small test of the projection and the high-bias calculation, not a
sample of the iterated majority construction or the asymptotic core.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product


def chi(x, a):
    return 1-2*((x & a).bit_count() % 2)


def span_changing(V, x):
    return V if x in V else V | frozenset(y ^ x for y in V)


def span(A):
    V = frozenset({0})
    for x in A:
        V = span_changing(V, x)
    return V


def rank(A):
    return len(span(A)).bit_length()-1


def projected(weights, S):
    out = Counter()
    for b, w in enumerate(weights):
        out[tuple(chi(b, x) for x in S)] += w
    return out


def guard_control():
    # Signed mass -1 on 000, +1 elsewhere, total 6. Every proper
    # linear projection is a probability law after normalization.
    w = [-1]+[1]*7
    pairs = list(combinations(range(1,8),2))
    assert all(min(projected(w,S).values()) >= 0 for S in pairs)
    # Require every corner at least once as a failure. Give 000 one
    # extra failure. This multiset has no large-expansion premise.
    L = [2]+[1]*7
    assert min(L)==1 and sum(x*y for x,y in zip(w,L))==5 < sum(w)
    assert sum(w[b]*L[b] for b in (0,4)) == -1
    assert sum(w[b] for b in (0,4)) == 0
    # In the actual guard-clause template, even a wrong helper cannot
    # erase a private violation without paying a different printed row.
    for a,b,c,u,g in product(range(2), repeat=5):
        failures = [g and not a and not u, u and not g, u and a,
                    u and not b and not c]
        assert sum(failures) >= (g and not (a or b or c))
    bound = (2*Fraction(57,64)**8)**16 * 8
    assert 0 < bound < 1
    print("hostile proper projections, true minimum, signed value, guard cases",
          len(pairs), min(L), Fraction(5,6), 32)


def weighted(root):
    # The low four bits of each mask index the independent coin signs.
    K = len(root)
    assert 4 <= K == len(set(root)) <= 8
    names = range(512)
    classes = defaultdict(list)
    for x in root:
        classes[x%16].append(x//16)
    mass = [sum((1 if z else -1)*sum(chi(z,a) for a in classes[v])**2
                for z in range(32)) for v in range(16)]
    w = [(1 if b//16 else -1)*sum(chi(b,x) for x in root)**2 for b in names]
    W = sum(w)
    assert min(mass)>=0 and W==16*sum(mass)>0
    q = []
    for x in names:
        cross = [sum((1 if z else -1)*chi(z,x//16)
                     *sum(chi(z,a) for a in classes[v])
                     *sum(chi(z,a) for a in classes[v^(x%16)])
                     for z in range(32)) for v in range(16)]
        assert all(c*c <= mass[v]*mass[v^(x%16)] for v,c in enumerate(cross))
        q.append(Fraction(sum(y*chi(b,x) for b,y in enumerate(w)),W))
        assert q[-1]==Fraction(16*sum(cross),W) and abs(q[-1])<=1
    for a in set(map(abs,q)):
        d = rank(x%16 for x in names if abs(q[x])>=a)
        # Even the lower bound 2 log(4) > 8/3 suffices on these roots.
        assert d*a*a <= Fraction(8,3)

    theta = Fraction(1,4)
    indices = [1,2,3,4,5,7,9,16,17,18,19,32,64,128,256]
    strong = [x for x in indices if abs(q[x])>theta]
    d = rank(strong)
    assert 0 < d < len(strong)
    # All possible spans of high labels in independent draws from indices.
    def open_mass(V):
        return Fraction(sum(x not in V for x in strong),len(indices))
    start = frozenset({0})
    counts = {start:1}
    seen = set()
    for draws in range(1,33):
        new = Counter()
        for V,n in counts.items():
            if V not in seen:
                seen.add(V)
                basis = []
                for x in sorted(V):
                    if x not in span(basis):
                        basis.append(x)
                law = projected(w,basis)
                assert min(law.values()) >= 0
                # Uniform extension from the image has exactly these moments.
                cells = len(w)//len(law)
                ex = [law[tuple(chi(b,x) for x in basis)] for b in names]
                assert sum(ex)==cells*W
                for x in indices:
                    assert sum(y*chi(b,x) for b,y in enumerate(ex)) == (
                        q[x]*cells*W if x in V else 0)
                error = sum(abs(q[x]) for x in indices if x not in V)/len(indices)
                assert error <= theta+open_mass(V)
            for x in indices:
                new[span_changing(V,x) if x in strong else V] += n
        counts = new
        total = len(indices)**draws
        assert sum(counts.values()) == total
        miss = sum(Fraction(n,len(V)) for V,n in counts.items() if open_mass(V)>theta)
        assert miss <= total*(1-theta/2)**draws
    print("root, squared mass, strong labels, rank, tested spans, uncovered tail charge",
          root,W,len(strong),d,len(seen),float(miss/total))


if __name__ == "__main__":
    guard_control()
    for f in ((0,1,2,3),(0,1,2,3,16,17),(1,2,3,4,6,17,19),(2,3,6,7,18,19,22,23)):
        weighted(f)
