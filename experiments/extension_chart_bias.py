"""Trace certificates, surviving local contractions, and exact joint-kernel moments."""
from fractions import Fraction
from itertools import product

from commuting_cut_signs import mul
from paired_grassmann_weights import rank


def test_trace():
    checked = 0
    for n in range(1,8):
        for seq in product((1,2,3),repeat=n-1):
            multiplier = 1
            for cov in seq:
                multiplier = mul(multiplier,(1 if cov&1 else 0) ^ (2 if cov&2 else 0))
            def trace(x):
                return x ^ mul(x,x)
            final = [trace(mul(multiplier,v)) for v in (1,2)]
            assert any(final)
            for b in (0,1):
                value = 0
                for assignments in product((0,1),repeat=n-1):
                    if all(cov>>x&1 for cov,x in zip(seq,assignments)):
                        value ^= int((sum(assignments)+b)%3 != 0)
                assert final[b]==value
            checked += 1
    return checked


def test_kernels():
    # Two conflicting correlated binary centers, and a genuine GF(4) center.
    # With n=3 every admissible situation has N=2 independent witness
    # component vectors. Compute E Z and E Z² on all 4096 binary inputs.
    tests = 0
    for field_degree, centers in ((1, [[(1,0),(1,1),(0,1)],[(0,1),(1,0),(0,1)]]),
                                  (2, [[(1,2),(2,3),(3,1)]])):
        n = 3
        N = n-1
        h = field_degree*len(centers)
        assert h==N
        signatures = [rows for rows in product(range(1<<N),repeat=h) if rank(rows)==h]
        def count(H):
            ans = 0
            for sig in signatures:
                feasible = True
                for a,c in enumerate(centers):
                    for i,(c0,c1) in enumerate(c):
                        val = 0
                        for t in range(N):
                            u = sum(((sig[a*field_degree+b]>>t)&1)<<b for b in range(field_degree))
                            v = (c0 if H[2*i]>>t&1 else 0) ^ (c1 if H[2*i+1]>>t&1 else 0)
                            val ^= mul(u,v)
                        if val:
                            feasible = False
                            break
                    if not feasible:
                        break
                ans += feasible
            return ans
        counts = [count(H) for H in product(range(1<<N),repeat=2*n)]
        mu = Fraction(sum(counts),len(counts))
        mu2 = Fraction(sum(v*v for v in counts),len(counts))
        prob = Fraction(sum(bool(v) for v in counts),len(counts))
        assert mu == Fraction(len(signatures),2**(h*n))
        assert prob >= mu*mu/mu2 > 0
        tests += len(counts)
    return tests


if __name__ == "__main__":
    print("Trace evaluation after every allocated binary contraction:", test_trace())
    print("Inputs in exact shared-center kernel moments:", test_kernels())
