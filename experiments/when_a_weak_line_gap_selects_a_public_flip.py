"""A visible-mask gap and a spurious gap on an odd sum of three powers."""

from collections import Counter
from fractions import Fraction as F
from itertools import product

from majority_on_uniform_reached_regular_syndromes import Evaluation
from near_uniform_protected_syndromes_by_affine_sampling import Field
from recovering_a_selector_from_a_public_scalar_prediction import spectrum


def public_zero(code, slots):
    """Score any line whose first mask vanishes at a printed slot."""
    q = code.q
    avoid = [[not any(u ^ code.mul[b][i] == 0 for i in range(slots))
              for b in range(q)] for u in range(q)]
    hits = q*q - sum(map(sum, avoid))
    assert hits == 1 + slots*(q-1)
    for v in ((1, 0, 1, 0), (0, 1, 0, 1)):
        word = code.encoding(v)
        trials = slots*q*sum(word)
        good = sum(avoid[(x % q) ^ code.mul[b][i]][b]
                   for x, value in enumerate(word) if value
                   for b, i in product(range(q), range(slots)))
        gap = F(good, trials) - 1 + F(hits, q*q)
        assert gap == F(q-slots+1, q*q)
        print("visible", v, hits, trials-good, trials, gap)


def live(counts, final, axes):
    """Propagate the surviving subset by intersection, keeping the first bit gap."""
    states = Counter({(s, (s & 1) ^ ((s >> 1) & 1)): n for s,n in counts.items()})
    for _ in range(axes-1):
        nxt = Counter()
        for (s, tag), n in states.items():
            for mask, k in counts.items():
                nxt[s & mask, tag] += n*k
        states = nxt
    total = sum(states.values())
    touched = sum(n*final[s] for (s, _), n in states.items())
    marked = sum(n*final[s] for (s, tag), n in states.items() if tag)
    return F(touched, total), F(marked, touched)


def public_flip(q, axes, slots):
    """The score uses only the flip of the first public pair of labels."""
    code = Evaluation(q, Field(q).modulus, 4)
    candidates = [(1-i, i, 1-j, j) for i, j in product(range(2), repeat=2)]
    labels = [candidates[j] for j in (0, 2, 1)]
    d = (1, 1, 0, 0)
    words = list(map(code.encoding, labels))
    known = code.encoding(d)
    assert all(a ^ b == c for a,b,c in zip(*words[:2], known, strict=True))
    counts = Counter(a+2*b+4*c for a,b,c in zip(*words, strict=True))
    final = {}
    for s in range(8):
        v = tuple(sum((s >> i & 1)*x for i,x in enumerate(row)) % 2
                  for row in zip(*labels, strict=True))
        final[s] = sum(bool(y) for y in code.evaluate(v))
    touched, tagged = live(counts, final, axes)
    density = touched / q
    gap = (tagged - F(sum(known), q*q))/slots
    if axes == 1:
        # Independently enumerate the actual odd sum before the last mask.
        ev = list(map(code.evaluate, labels))
        vals = [known[x] for x in range(q*q) for z in range(q)
                if (words[0][x]*ev[0][z] ^ words[1][x]*ev[1][z] ^
                    words[2][x]*ev[2][z])]
        assert len(vals) == q**3*density and F(sum(vals), len(vals)) == tagged
    if q >= 256:
        # Score every binary polynomial without a large interpolation matrix.
        scores = [spectrum(known[i:i+q]) for i in range(0, q*q, q)]
        listed = {v for v in product(range(2), repeat=4)
                  if 100*sum(abs(r[y]) for r,y in zip(scores, code.evaluate(v)))
                  >= 14*q*q}
        assert listed == {d}
        assert d not in candidates
    print("flip", q, axes, "live probability", float(density), "gap", float(gap))
    return gap


def ideal(axes, slots):
    p = F(1, 2**axes)
    s, prob = live(Counter(range(8)), [0]+[1]*7, axes)
    gap = (prob-F(1, 2))/slots
    assert s == 3*p-3*p*p+p**3
    assert gap == p*(1-p)/(2*slots*(3-3*p+p*p))
    return gap


if __name__ == "__main__":
    public_zero(Evaluation(16, Field(16).modulus, 4), 5)
    assert public_flip(16, 1, 5) != 0
    assert public_flip(256, 19, 649) != 0
    print("limiting active-point gap", ideal(19, 649))
