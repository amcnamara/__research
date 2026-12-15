"""Test the retained distribution itself, including zero conditional columns."""
from fractions import Fraction
from itertools import product
from math import log2, sqrt

import numpy as np

from a_late_cubic_parity_and_an_early_correlated_filter import cubes, signs
from receiver_information_for_two_coherent_cubic_answers import cuts
from sidon_interfaces import rank
from true_entropy_of_alternating_wires_after_a_cubic_mask import h


def span(cols):
    values = np.zeros(1, dtype=int)
    for v in cols:
        values = np.r_[values, values ^ v]
    assert len(set(values)) == 1 << rank(cols)
    return values


def charges(S, law):
    right = law.sum(0)
    c = np.divide(law, right, out=np.zeros_like(law), where=right > 0)
    a = c*S
    return (law*S) @ a.swapaxes(-1, -2)


def verify(S, U, V, f, name):
    p = f.mean()
    assert 0 < p <= 1 and 0 <= f.min() <= f.max() <= 1
    law = f/f.sum()
    k = charges(S, law)
    bound = abs(k).sum((1, 2))
    assert bound.max() <= 1+1e-12
    assert np.allclose(bound[0], 1)
    fixed = (S*law).sum((1, 2))
    assert (fixed**2 <= bound+1e-12).all()
    d = U[:, None] != U
    same = abs(k[:, ~d]).sum(1).mean()
    diff = abs(k[:, d]).sum(1).mean()
    assert same*p*len(set(U)) <= 1+1e-12
    assert (diff*p)**2*len(set(V)) <= 2+1e-12
    # Signed polar Gram row sums in the raw names, with repeated field totals.
    for i in range(len(U)):
        for j in range(i):
            if U[i] == U[j]:
                continue
            pol = S[:, i] * S[:, j]
            W = pol.T @ pol
            assert abs(W).sum(1).max()*len(set(V)) <= 2*len(V)*len(S)
    print(name, "p %.9f same %.9f different %.9f total %.9f" %
          (p, same, diff, bound.mean()))
    return law, bound


def selected():
    b = 9
    table = cubes(b)
    ranks = cuts(b, table)
    S = signs(1 << b)[:, table].reshape(-1, 32, 16).transpose(0, 2, 1)
    U, V = np.arange(16), 16*np.arange(32)
    assert ranks[4][2] == 4 and 4/4-h(.25) > 0
    keep = (S[2] == 1).astype(float)
    law, bound = verify(S, U, V, keep, "rank four")
    assert keep.mean() == .5 and (S[2]*law).sum() == 1
    assert np.isclose(bound[2], 1)
    assert np.isclose(((S*law).sum((1, 2))**2).mean(), 1/256)
    assert np.isclose(bound.mean(), 0.3560384114583333)
    # Raw scaling is not an operator contraction at the selected question.
    top = np.linalg.svd(law*S[2]*sqrt(law.size), compute_uv=False)[0]
    assert top > 1
    print("preselection spectral norm at mask 2", round(top, 9))
    keep[:, 0] = 0
    verify(S, U, V, keep, "empty column")
    keep[:, 0] = 2.**-140
    verify(S, U, V, keep, "tiny column")
    # Both marginals normalized to the retained law can also be too weak.
    singleton = ((U[:, None] == 0) == (V == 0)).astype(float)
    law, bound = verify(S, U, V, singleton, "isolated pair")
    assert bound.mean() < .2
    scaled = law*S / np.sqrt(np.outer(law.sum(1), law.sum(0)))
    assert np.allclose(np.linalg.svd(scaled, compute_uv=False)[:, 0], 1)
    # Dropping freshness, keep the answer zero and thin the zero question too.
    late = (S > 0).astype(float)
    late[0] *= .5
    assert (late.mean(axis=(1, 2)) == .5).all() and ((late*S) == late).all()
    print("mask-dependent rate .5 on each question, constant reply exact")


def repeated():
    U, V = span([1, 2, 4, 3, 0]), span([4, 8, 16, 2, 0])
    S = signs(32)[:, cubes(5)[U[:, None] ^ V ^ 7]]
    rng = np.random.default_rng(1599)
    f = rng.integers(0, 17, (32, 32))/16
    f[:, 3] = 0
    assert (len(set(U)), len(set(V))) == (8, 16)
    verify(S, U, V, f, "overlap and repeated flags")


def tensors():
    U, V = np.arange(2), 2*np.arange(4)
    S = signs(8)[:, cubes(3)[U[:, None] ^ V]]
    f = np.array([[1, 0, .5, 1], [1, 1, .75, 0]])
    law, b = verify(S, U, V, f, "tensor seed")
    pairs = np.kron(law, law)
    assert not np.allclose(law, np.outer(law.sum(1), law.sum(0)))
    count = 0
    # Each real row strategy may use both local inputs, even at an idle copy.
    rows = np.array(list(product((-1, 1), repeat=4)))
    for u, v in product(range(8), repeat=2):
        target = np.kron(S[u], S[v])
        joint = abs(charges(target, pairs)).sum()
        assert abs(joint-b[u]*b[v]) < 1e-12
        best = abs(rows @ (target*pairs)).sum(1).max()
        assert best**2 <= joint+1e-12
        count += len(rows)
    print("two-copy sign tests with all right replies optimized", count)


def advice(b):
    # An early record reveals the field cube on exactly a beta fraction.
    # Away from this branch one local answer is an independent fair bit.
    X = np.arange(1 << b)
    keep = ((X & 1) == (X >> (b-1))).astype(float)
    mu = keep/keep.sum()
    cubic = cubes(b)
    answer = signs(1 << b)
    beta = 2*b/(1+b*b)
    joint = np.zeros((len(X), 1+len(X)))
    joint[X, 0] = mu*(1-beta)
    joint[X, 1+cubic] = mu*beta
    t = joint.sum(0)
    iy, it = np.nonzero(joint)
    ell = np.log2(joint[iy, it]/(mu[iy]*t[it]))
    info = joint[iy, it] @ ell
    response = np.column_stack((np.zeros(len(X)), answer))
    correlation = np.einsum("zw,aw,az->a", joint, response, answer[:, cubic], optimize=True)
    assert np.allclose(correlation, beta)
    assert abs(info-beta*(b-1)) < 1e-10
    lost = joint[iy, it][ell > b/2].sum()
    assert abs(lost-beta) < 1e-10
    print("free early record", b, "bits %.9f bias %.9f" % (info, beta))


def large(b=4097):
    # Condition on 12 independent equalities between the outer raw pairs.
    p = Fraction(1, 1 << 12)
    t = Fraction(1, 1+b*b)
    beta = 2*b*t
    # A_j <= 3*2^-k, 4e * 3 < 64.
    fee = next(j for j in range(200) if 2**j*p*beta**4 >= 64)
    net = 0
    for j in range(1, b):
        l = min(j, b-j)
        k = min(l, (b-l)//2)
        net += max(k-fee, 0)
    lower = beta**2 * net / 8
    upper = (b-1)*(b*float(t)+h(float(t)))/2
    print("width", b, "fee", fee, "net", net, "retained", lower,
          "lower %.10f upper %.10f per attempt %.12f" %
          (float(lower), upper, float(p*lower)))
    assert .09 < lower < upper < .51 and (1-p)/p == 4095
    print("early leakage at zero late cost", float((b-12)*beta))


if __name__ == "__main__":
    selected()
    repeated()
    tensors()
    advice(9)
    large()
