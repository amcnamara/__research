"""An exact conservative scalar test and literal pair checks on the short print."""

from fractions import Fraction as F
from itertools import product

from check_public_pairs_after_omitting_one_binary_form import build, decoder, mask
from decode_affine_prism_by_all_incident_lines import syndrome
from majority_on_uniform_reached_regular_syndromes import Evaluation
from near_uniform_protected_syndromes_by_affine_sampling import Field
from recovering_a_selector_from_a_public_scalar_prediction import unsigned_list
from verifying_a_public_pair_without_a_supplied_lift import split, verify_pair


def kernel(field, length, accept, cap):
    """Reject t only when t dot v must vanish for the desired binary v.

    No promise is needed to bound the computation or to obtain the kernel.
    None means the enumeration would exceed cap.
    """
    pivots = {}
    rejected = 0
    for a, h in product(range(field.q), repeat=2):
        row = field.form(a, h, length)
        if accept(row):
            continue
        rejected += 1
        while row:
            j = row.bit_length()-1
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    dim = length-len(pivots)
    beta = F(rejected, field.q**2)
    delta = F(length-1, field.q)
    assert (beta-delta)*(1 << dim) <= 1-delta
    if (1 << dim) > cap:
        return beta, dim, None
    values = [0]
    for i in range(length):
        if i not in pivots:
            values.extend([v | (1 << i) for v in values])
        else:
            values = [v | (((pivots[i] & v).bit_count() % 2) << i) for v in values]
    return beta, dim, tuple(sorted(values))


def singular(x):
    """Test a two-by-two binary matrix packed in row-major order."""
    return not ((x & (x >> 3) ^ (x >> 1) & (x >> 2)) & 1)


def rank_flag(t):
    """I + t_0 A + t_1 B. The matrices are fixed, public, and noncommuting."""
    return singular(9 ^ (7 if t & 1 else 0) ^ (1 if t & 2 else 0))


def tests():
    # No binary eigenvector for A, but the rank predicate has a coherent answer.
    assert not singular(7) and not singular(7 ^ 9)
    assert [int(rank_flag(t)) for t in range(4)] == [0, 0, 1, 1]
    q = 64
    field = Field(q)
    beta, dim, words = kernel(field, 2, rank_flag, 4)
    assert (beta, dim, words) == (F(65, 128), 1, (0, 2))
    # Independently list the nonconstant score at its full unsigned threshold.
    code = Evaluation(q, field.modulus, 2)
    bits = [int(rank_flag(field.form(a, h, 2))) for a,h in product(range(q), repeat=2)]
    assert unsigned_list(code, bits, F(1)) == ((0, 1),)
    print("rejections, dimension, words", beta, dim, words)
    # Test the dimension and worst-case cap on every predicate on three-bit rows.
    small = Field(16)
    for rule in range(256):
        ok = lambda r: (rule >> r) & 1
        rejected = {r for x,h in product(range(16), repeat=2)
                    if not ok(r := small.form(x,h,3))}
        truth = tuple(v for v in range(8)
                      if all((r & v).bit_count() % 2 == 0 for r in rejected))
        _, d, got = kernel(small, 3, ok, 4)
        assert len(truth) == 1 << d
        assert got == (truth if len(truth) <= 4 else None)
    assert kernel(field, 20, lambda r: True, 1000)[2] is None
    print("all binary predicates on three-bit rows", 256)


def propose(model, dec, sigma):
    """Finite selector relation. Only public data and the fixed rule are used."""
    _, _, words = kernel(Field(64), 2, rank_flag, 4)
    for v in words or ():
        if v.bit_count() != 1:
            continue
        short = dec.affine.outer.words[v if v & 1 else 0, v if v & 2 else 0]
        proposal = dec.affine.encode(short)
        s = syndrome(model, split(model, {j for j,x in enumerate(proposal) if x}))
        ok, a, b = verify_pair(model, dec, sigma, s)
        print("literal pair", model.size, sum(proposal), ok, a, b)
        if ok:
            return s, a[0]^b[0]
    return None


def physical():
    dec = decoder()
    for sign in range(2):
        model, _, _ = build(dec, sign, False)
        sigma = bytearray(model.size)
        for i in model.ones:
            sigma[i] = 1
        result = propose(model, dec, sigma)
        assert result and result[1] == sign
    # A different target on this same layout. The only dense columns in
    # the coset are the two words below, both above the joint budget.
    a = dec.affine
    heavy, other = (a.encode(a.outer.words[t]) for t in ((2,3), (3,1)))
    assert sum(heavy) == sum(other) == 1440
    # Pay both replicated core copies as well as the chains.
    assert 1440*(model.k+2*model.c.rep) == 2*model.t+2
    sigma = syndrome(model, model.lift(mask(heavy)))
    assert sigma == syndrome(model, model.lift(mask(other)))
    assert propose(model, dec, sigma) is None


if __name__ == "__main__":
    tests()
    physical()
