"""Exact vector-phase certificates on three consecutive loose query triples.

The sites belong to row subsets (1,1,3,2,6,4,4), written as binary masks.
Pin arbitrary sites and retain at most four free. The prescribed modulus is
proportional to 2**(128*sum(h_j*x_j)); the first suite allows h_j=0,1,2.
The cost is the squared Walsh amplitude weighted by the fewest rows covering
the mask, normalized by the squared norm. Vector amplitudes use the same norm
at each atom. Ordinary complex phases are the two-real-dimensional case.

A uniform-modulus site deletes exactly: split the Fourier index into biased
coordinates S and flat coordinates T. Replacing cost(S union T) by cost(S)
can only decrease cost. Parseval on T gives the average reduced cost on
fixed-coordinate slices. Lifting a best slice constantly attains this bound.
The remaining test enumerates positive heights, modulo identical row roles
and path reversal. Bit complementation absorbs the sign of a height because
amplitude translation only signs each Walsh coefficient.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


ROLES = (1, 1, 3, 2, 6, 4, 4)


def configurations(combined_fields):
    seen = set()
    for dimension in range(1, 5):
        for roles in combinations(ROLES, dimension):
            # A more general control adds the two native fields on a shared
            # site. Each incident triple contributes a signed level of 0,1,2.
            bounds = [2*role.bit_count() if combined_fields else 2 for role in roles]
            for heights in product(*(range(1,h+1) for h in bounds)):
                ordinary = tuple(sorted(zip(roles, heights)))
                reverse = tuple(sorted((((role&1)<<2)+(role&2)+(role>>2), height)
                                       for role,height in ordinary))
                representative = min(ordinary, reverse)
                if representative not in seen:
                    seen.add(representative)
                    yield representative


def walsh_cost_and_moduli(config):
    n = 1 << len(config)
    cost = []
    for s in range(n):
        touched = [role for j,(role,_) in enumerate(config) if s >> j & 1]
        cost.append(min(r.bit_count() for r in range(8) if all(r & role for role in touched)))
    kernel = [sum((-val if (w&s).bit_count()%2 else val) for s,val in enumerate(cost))
              for w in range(n)]
    # Translate each preferred bit to zero. A common amplitude factor cancels.
    moduli = [1 << (128*sum(h for j,(_,h) in enumerate(config) if not (w >> j & 1)))
              for w in range(n)]
    return kernel, moduli


def dominant_signs(kernel, moduli):
    """Get one real candidate; the cofactor test below certifies it independently."""
    n = len(moduli)
    fixed = {0: 1}
    free = set(range(1, n))
    while free:
        added = {}
        for i in free:
            field = sum(kernel[i^j]*moduli[j]*sign for j,sign in fixed.items())
            unseen = sum(abs(kernel[i^j])*moduli[j] for j in free if j != i)
            # A zero direct coupling is not assigned a sign; later fixed terms
            # can decide it. Zero or tied total field never forces a choice.
            if abs(field) > unseen:
                added[i] = -1 if field > 0 else 1
        if not added:
            raise AssertionError(f"sign propagation stalled at {sorted(free)}")
        fixed.update(added)
        free.difference_update(added)
    return tuple(fixed[i] for i in range(n))


def check_cofactor(kernel, moduli, signs):
    """Certify strict positivity on the grounded subspace by exact Schur pivots.

    Set K_ij=sign_i*sign_j*a_i*a_j*kernel[i xor j]. Then L=K-diag(K1)
    has zero row sums. For phase vectors measured relative to the candidate
    signs, summing their coordinate-wise L quadratics equals their excess
    energy. Ground site zero and scale its cofactor by diag(1/a_i) on both
    sides. Positive pivots prove the only minimizing vectors are the signed
    copies of one common vector. The nonnegative diagonal of K is immaterial.
    """
    n = len(moduli)
    schur = []
    for i in range(1, n):
        diagonal = -sum(kernel[i^j]*signs[i]*signs[j]*moduli[j]
                        for j in range(n) if j != i)
        schur.append([Fraction(diagonal, moduli[i]) if j == i
                      else Fraction(kernel[i^j]*signs[i]*signs[j]) for j in range(1, i+1)])
    for i, row in enumerate(schur):
        pivot = row[i]
        assert pivot > 0, (i, pivot)
        for j in range(i+1, n-1):
            factor = schur[j][i]/pivot
            if factor:
                for k in range(j, n-1):
                    schur[k][j] -= factor*schur[k][i]
    return n-1


def certificates(combined_fields=False):
    cases, signed = Counter(), Counter()
    minors = zero_direct = 0
    for config in configurations(combined_fields):
        kernel, moduli = walsh_cost_and_moduli(config)
        signs = dominant_signs(kernel, moduli)
        minors += check_cofactor(kernel, moduli, signs)
        cases[len(config)] += 1
        signed[len(config)] += int(-1 in signs)
        zero_direct += sum(v == 0 for v in kernel[1:])
    return tuple(cases[i] for i in range(1,5)), sum(signed.values()), minors, zero_direct


if __name__ == "__main__":
    ordinary = certificates()
    assert ordinary[:2] == ((6,25,68,120),82)
    print("Per-site levels through two (cases by dimension, sign-changing, pivots, zero couplings):",
          ordinary)
    print("Sums of two incident fields on shared sites:", certificates(combined_fields=True))
