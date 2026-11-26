"""Exact complement-guard covariance and affine-section size checks."""
from fractions import Fraction

from affine_sign_estimator import exact, span
from paired_grassmann_weights import p, subspaces


def main():
    checks = 0
    for s, g in ((0, 1), (0, 3), (1, 1), (1, 2), (2, 1)):
        n = s+g
        for Q in range(1 << (1 << s)):
            payload = [w for w in range(1 << s) if Q >> w & 1]
            holes = set(payload)
            allowed = [w for w in range(1 << n) if w not in holes]
            observed = exact(n,allowed)
            q = p(n)*exact(s,payload)/p(s)
            assert abs(observed-(p(n)+(1-2*p(n))*q)) <= Fraction(1,2**(g+1))
            checks += 1
    print("Exact complementary-guard covariance comparisons:", checks)
    n = 5
    # A disjunction of three-literal terms, each encoded by a mask and expected bits.
    terms = ((7, 0), (28, 20), (11, 9))
    tests = 0
    for r in range(n+1):
        for basis in subspaces(n,r):
            U = span(basis)
            unseen = set(range(1 << n))
            while unseen:
                v = min(unseen)
                coset = [v ^ u for u in U]
                unseen.difference_update(coset)
                count = sum(any((w & mask) == bits for mask,bits in terms) for w in coset)
                assert count == 0 or 8*count >= len(coset)
                tests += 1
    print("Affine-coset rejection bounds:", tests)


if __name__ == "__main__":
    main()
