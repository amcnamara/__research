"""Real clause measurements, both activation signs, an explicit inverse and Fourier shells.

Run on CPU. Dense operations are limited to the small checks. The large trial
uses exact completion support and pairwise product overlaps instead of a
vector in dimension 2**N. No witness is passed to either circuit under test.
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb, sqrt
from random import Random

import numpy as np

from forced_public_choices_in_two_activation_halves import ternary
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, slot, verify as check_print


def clause(indices, forbidden):
    return tuple((i + 1) * (-1 if (forbidden >> i) & 1 else 1)
                 for i in indices)


def rotation(slope):
    """The columns at slope 1 are computational, at 0 both are |+>."""
    return np.array([[1+slope, 1-slope], [1-slope, 1+slope]]) / sqrt(2*(1+slope**2))


def fail_projector(c, slope):
    """Each literal passes on the ray encoding its true value."""
    rays = rotation(slope)
    f = np.array([1.])
    for i in (3, 2, 1):
        lit = next(t for t in c if abs(t) == i)
        x, y = rays[:, int(lit > 0)]
        f = np.kron(f, [y, -x])
    assert abs(f @ f-1) < 1e-14
    return np.outer(f, f)


def record(array, j, proj):
    """Controlled exchange of the jth rejection flag. It is its own inverse."""
    view = array.reshape(-1, 2, 1 << j, 8)
    corr = (view[:, 1] - view[:, 0]) @ proj
    view[:, 0] += corr
    view[:, 1] -= corr


def fht(vec):
    v = vec.copy()
    m = 1
    while m < len(vec):
        a = v.reshape(-1, 2, m)
        x, y = a[:, 0].copy(), a[:, 1].copy()
        a[:, 0], a[:, 1] = x + y, x - y
        m *= 2
    return v/len(v)


def sign_trial(truths, slope):
    """Fresh failure coin. A dead, unverified or rejected candidate gets mean zero."""
    triples = [clause((0, 1, 2), x) for x in range(8) if x not in truths]
    body = HashBody(3, triples)
    labels = [body.field.tag(x, body.t) for x in range(8)]
    nmask = 1 << body.D
    table = np.array([[(-1)**parity(a & t) for t in labels] for a in range(nmask)])
    verify = np.array([body.verified(x) for x in range(8)])
    projectors = [fail_projector(c, slope) for c in triples]
    size = (1 << len(triples), 8)
    vacuum = np.zeros(size)
    vacuum[0] = 1/sqrt(8)
    rotated = vacuum.copy()
    for j, proj in enumerate(projectors):
        record(rotated, j, proj)
    weight = rotated[0]**2
    ideal = np.array([1.])
    if len(truths) == 1:
        for i in (2, 1, 0):
            ideal = np.kron(ideal, rotation(slope)[:, (truths[0] >> i) & 1])
        assert abs(ideal @ rotated[0] - (1+slope**2)**(-1.5)) < 1e-13
    assert abs(np.sum(rotated**2)-1) < 1e-13
    # h and z remain accessible, and z is corrected in the phase. This is
    # a width-zero history. The inverse on every recorded path is literal.
    for z in (0, 1):
        # Last work qubit in this calculation is the fair coin. Keep the
        # two signs separate to check the amplitude lost to dirty work.
        work = np.broadcast_to(rotated, (nmask, 2, *size)).copy()/sqrt(2)
        work[:, 1] *= -1
        for i in np.where(verify)[0]:
            work[:, :, 0, i] = (((-1)**z)*table[:, i, None] *
                                 rotated[0, i]/sqrt(2))
        work *= (-1)**z
        for j in reversed(range(len(projectors))):
            record(work, j, projectors[j])
        assert np.max(abs((work**2).sum(axis=(1, 2, 3))-1)) < 1e-12
        clean = work[:, :, 0, :].sum(axis=(1, 2))/4
        assert np.max(abs(clean - table @ (verify*weight))) < 1e-12
        frequencies = fht(clean)
        expected = np.zeros(nmask)
        for i in np.where(verify)[0]:
            tag = labels[i]
            assert body.field.unpack(tag, body.t) == [i]
            expected[tag] = weight[i]
        assert np.max(abs(frequencies-expected)) < 1e-12
    # Average all the affine rows analytically. Each pair of surviving
    # words is independent; for the one-hot triple the events are jointly
    # independent. The width-zero work is reused before checking the rows.
    q = body.q
    mass = Fraction()
    signal = extracted = 0.
    for u, v in product(range(q), repeat=2):
        w = 0 if v < 4 else u
        chance = Fraction(1, 1 << w)
        for j in range(1, len(truths)+1):
            p = (comb(len(truths), j) * chance**j *
                 (1-chance)**(len(truths)-j) / q**2)
            # Affine-independent tags, forced probability 2**(1-j).
            mass += p / 2**(j-1)
            signal += float(p)*j/len(truths) * weight[verify].sum()/2**(j-1)
        extracted += float(chance)*(weight[verify]**2).sum()/q**2
    delta = signal/float(mass) if mass else 0.
    assert extracted >= float(mass)*delta**2/4 - 1.e-15
    if not truths:
        assert delta == extracted == 0
    print("inverse", truths, "slope", slope, "force", mass, "pass %.10f" % sum(weight),
          "correlation %.10f" % delta, "clean verified %.10f" % extracted)


def source(n, word):
    """All four signs enforcing each cyclic xor on three distinct positions."""
    clauses = []
    for i in range(n):
        ids = sorted((i+j) % n for j in (0, 1, 3))
        mask = sum(1 << j for j in ids)
        for values in product(range(2), repeat=3):
            x = sum(v << j for j, v in zip(ids, values))
            if parity((x ^ word) & mask):
                clauses.append(clause(ids, x))
    return clauses


def read_affine(body):
    """Detect and invert directly from the signed source positions."""
    groups = {}
    for row in body.source:
        mask = sum(1 << (abs(k)-1) for k in row)
        forbidden = sum(1 << (abs(k)-1) for k in row if k < 0)
        groups.setdefault(mask, set()).add(forbidden)
    rows = []
    for mask, bad in sorted(groups.items()):
        assert len(bad) == 4 and len({parity(x) for x in bad}) == 1
        rows.append((mask, 1-parity(min(bad))))
    equations = rows.copy()
    for j in range(body.names):
        pivot = next(i for i in range(j, len(equations))
                     if (equations[i][0] >> j) & 1)
        equations[pivot], equations[j] = equations[j], equations[pivot]
        p, b = equations[j]
        for i, (a, z) in enumerate(equations):
            if i != j and (a >> j) & 1:
                equations[i] = a ^ p, z ^ b
    w = sum(z << i for i, (a, z) in enumerate(equations) if a)
    assert body.verified(w)
    return rows, w


def activation(body, hist, b):
    keep = set(body.base)
    for i, bit in enumerate((*hist, b), 1):
        keep.update(ternary((i if bit else -i,), body.n))
    return keep


def completion_table(body, hist, b):
    """Row x is the valuation generated by the public operations at x."""
    n = body.names
    out = np.zeros((body.n+1, 1 << n), dtype=np.uint8)
    out[1:body.mark, :] = np.array(hist)[:, None]
    out[body.mark] = b

    def lit(j):
        return out[abs(j)] ^ int(j < 0)

    words = np.arange(1 << n)
    for j, (name, *args) in enumerate(body.ops, 1+body.mark):
        if name == 'true':
            out[j] = 1
        elif name == 'guess':
            out[j] = (words >> args[1]) & 1
        elif name == 'and':
            out[j] = lit(args[0]) & lit(args[1])
        else:
            assert name == 'xor'
            out[j] = lit(args[0]) ^ lit(args[1])
    source_rows = {tuple(sorted((body.old[abs(k)-1] * (1 if k > 0 else -1)
                                 for k in c), key=abs)) for c in body.source}
    slots = activation(body, hist, b)
    seen, gate_bad, xor_bad = set(), np.zeros(1 << n, bool), np.zeros(1 << n, int)
    for c in slots:
        i, j, k = c
        seen.add(slot(body.n, c))
        bad = 1 ^ (lit(i) | lit(j) | lit(k))
        if tuple(sorted(c, key=abs)) in source_rows:
            xor_bad += bad
        else:
            gate_bad |= bad.astype(bool)
    assert len(slots) == len(seen) and len(source_rows) == len(body.source)
    return np.packbits(out[1:].T, axis=1), ~gate_bad, xor_bad, seen


def kernels(rows, n, r):
    """Row subset Y on columns, all source assignments x on rows."""
    assert len(rows) == n
    signs = np.array([[(-1)**(parity(mask & x) ^ b) for mask, b in rows]
                      for x in range(1 << n)], dtype=np.int64)
    h = np.array([sum((x < 0) << i for i, x in enumerate(v.tolist()))
                  for v in signs])
    assert len(set(h)) == 1 << n
    Ys = [y for y in range(1 << n) if y.bit_count() <= r]
    kernel = np.array([[(-1)**parity(y & x) for y in Ys] for x in h], dtype=np.int64)
    tried = 0
    for s in range(1, r+1):
        for support in combinations(range(n), s):
            S = sum(1 << j for j in support)
            interior = np.array([(y | S).bit_count() <= r for y in Ys])
            # Inner cosets cancel even at the actual off-support labels.
            assert np.all(kernel[(h & S) != 0][:, interior].sum(axis=1) == 0)
            band = [y.bit_count() for y in Ys if (y | S).bit_count() > r]
            assert min(band) > r-s and max(band) <= r
            tried += 1
    return kernel.sum(axis=1), h, tried


def signed_print(n=8):
    body = HashBody(n, source(n, 0b10001001))
    rows, w = read_affine(body)
    tags = [body.field.tag(x, body.t) for x in range(1 << n)]
    rng = Random(50)
    A = [rng.getrandbits(n+1) for _ in range(body.q-1)]
    # Fixtures chosen to keep w without erasing the tested sign.
    for i in range(3):
        A[i] ^= parity(A[i] & (2*w+1))
    mask = rng.getrandbits(body.D)
    labels = np.array([parity(mask & x) for x in tags])
    assert len(set(tags)) == len(tags)
    kers = [kernels(rows, n, r) for r in [0, 1, 2, 3]]
    print("print", n, "names", body.n, "tag", body.D, "slots", 8*comb(body.n, 3),
          "row sets", sum(t for _, _, t in kers), "verified", w)
    for width in (0, 2):
        hashes = np.array([all(not parity((2*x+1) & a) for a in A[:width])
                           for x in range(1 << n)])
        for z, b in product(range(2), repeat=2):
            hist = body.history(width, 4, A, mask, z)
            complete, gate_ok, xor_bad, seen = completion_table(body, hist, b)
            truth = (b ^ z) == labels[w]
            assert gate_ok[w] == truth
            trials = public_rows(body, None, hist)
            assert trials[0][body.mark:] == trials[1][body.mark:]
            direct = body.complete(hist, b, [w])
            assert np.array_equal(np.unpackbits(complete[w])[:body.n], direct)
            assert check_print(body, hist, b, trials[b], direct) == truth
            assert np.array_equal(gate_ok, hashes & ((labels ^ z) == b))
            assert np.array_equal(xor_bad, [k.bit_count() for k in kers[0][1].tolist()])
            assert (gate_ok & (xor_bad == 0)).sum() == truth
            x = np.flatnonzero(gate_ok)
            table = [int.from_bytes(q.tobytes()) for q in complete[x]]
            dist = np.array([[(i ^ j).bit_count() for j in table] for i in table])
            for slope in (1/128, 1/64):
                # The Gram entries are products of exact one-site overlaps.
                G = ((1-slope**2)/(1+slope**2))**dist
                score = []
                for k, h, _ in kers:
                    coeff = k[x].astype(float)/len(x)
                    mass = coeff.sum()
                    norm2 = coeff @ G @ coeff
                    if norm2 == 0.:
                        assert np.all(coeff == 0)
                        score.append("empty")
                        continue
                    # The four forbidden triples per xor row are separate
                    # measurements. Do not use a simultaneous eigenbasis.
                    prefactor = (2*slope/(1+slope**2))**6
                    energy = 0.
                    for c in body.source:
                        I = np.array([all(((int(i) >> (abs(j)-1)) & 1) == (j < 0)
                                          for j in c) for i in x])
                        energy += (coeff[I] @ G[np.ix_(I, I)] @ coeff[I])*prefactor
                    assert energy >= 0
                    target = (mass**2/norm2) / (1+slope**2)**body.n
                    assert 0 <= target <= 1+1e-9
                    score.append("%.6f/%.4g" % (target, energy/norm2))
                print("width", width, "z/b", z, b, "true", int(truth), "active", len(seen),
                      "Ω", len(x), "u", slope, "vacuum/Rayleigh", *score)


if __name__ == "__main__":
    for answers in ((3,), (1, 2, 4), ()):
        for u in (1/8, 1/2, 1):
            sign_trial(answers, u)
    signed_print()
