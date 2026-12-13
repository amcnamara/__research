"""Mark the zero-shift side using only affine diagonal forms, no conflicts."""
from collections import Counter


def comparisons(p,t):
    """p counts every observed form. Bit zero is the constant one.
    Each answer certifies that the event t selects the equal-color comparison.
    """
    unmated = {a for a in p if a>=2 and not p[a^1]}
    endpoints = {a for a in p if a>=2 and p[a]==12 and p[a^1]==4}
    repeated = {u for u in unmated if p[u]>=2}
    left = {x:[u for u in repeated if u^x in repeated] for x in endpoints}
    parts = {r for r in unmated if r^t in unmated}
    for r in parts:
        for y in endpoints:
            s = r^y
            if s not in unmated or s^t^1 not in unmated:
                continue
            for x,halves in left.items():
                if x==y:
                    continue
                for u in halves:
                    if u==r or u^r in unmated:
                        yield x,y,u,r


def zero_polarity(p,t):
    proof = [next(comparisons(p,t^b),None) for b in (0,1)]
    ok, = [i for i,evidence in enumerate(proof) if evidence is not None]
    return t^ok


def fixed_shift(counts):
    return int(not any(a>=2 and counts[a]==13 and counts[a^1]==10 for a in counts))
