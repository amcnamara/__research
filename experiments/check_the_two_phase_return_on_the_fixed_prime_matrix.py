"""Uniform return tested on actual scrambled fixed-host SAT clauses."""
from fractions import Fraction as F
from itertools import product
from sys import argv

from check_a_fixed_prime_host_on_both_public_signs import signed_source
from check_protected_offsets_by_full_binary_prism_tensors import residue
from check_signed_joint_pins_on_five_parallel_planes import formula_with_offsets
from compressed_public_address_on_a_verified_sat_assignment import Field, Selector
from failed_clause_walsh_return_at_a_shared_chain_address import (
    chain_spectrum, failed, power, score, slots,
)
from fixed_prime_rows_for_an_arbitrary_public_sat_input import expand, host, quotient
from near_uniform_protected_syndromes_by_affine_sampling import multiply


class LargeField(Field):
    """Same basis as Field. Reject a proper factor by Frobenius and gcd."""
    def __init__(self, width):
        if width < 2 or width % 2:
            raise ValueError("positive even degree required")
        self.width, self.q = width, 1 << width
        self.modulus = next(p for p in range(self.q+1, 2*self.q, 2)
                            if self.irreducible(p))

    def irreducible(self, p):
        x = 2
        for _ in range(self.width//2):
            x = multiply(x, x, p)
            s, t = p, x ^ 2
            while t:
                s, t = t, residue(s, t)
            if s != 1:
                return False
        return True


def affine_tests(n):
    # A single ordinary, target-independent address. Three distinct row
    # directions at points 1 and an element of order three suffice.
    field = LargeField(72)
    q = field.q
    a = next(z for x in range(2, q) if (z := power(field, x, (q-1)//3)) != 1)
    assert field.mul(a, a) == a ^ 1
    b = (a & -2) & -(a & -2)
    # Use a form taking value one on 1 and zero on a, and its mate.
    h = 1 ^ (b if a & 1 else 0)
    front = (1, 1, 0, 0)*17 + (a, h, 0, 0) + (a, b, 0, 0)
    address = front + (1, 0, a, 1)
    tests = slots(field, n, 20, 649, 1024, address)
    spec = chain_spectrum(tests)
    assert len(spec) == 8 and sum(map(abs, spec.values())) == F(5, 2)
    print("auxiliary polynomial, point, forms", field.modulus, a, h, b)
    return tests


def clock(n):
    mass = F(444, 10**6)
    L = n+1
    K = 1024*L
    q = 1 << 72
    debit = 2+1024*L*(L+1)//2-L
    rho = mass/160 - F(debit, q)
    assert q >= 64*K and rho > 0 and q*rho*rho >= 64*K
    assert 2**2269 * 9**649 < 2**n
    assert 9**649*q < (1 << n)*debit
    print("sites, width, debit, gap 1/16 rho", n, K, debit, float(rho))


def compare():
    n = 4327
    clock(n)
    tests = affine_tests(n)
    first = None
    for kind in ("unique", "many", "none"):
        source = [] if kind == "many" else signed_source(4, kind == "none")[1]
        coeff, offsets = host(4, source)
        raw, seed, pairs = formula_with_offsets(coeff, 13, 1761, offsets)
        assert len(seed) == n and len(raw) == 790083
        if first is None:
            first = pairs
        assert pairs == first
        probs = score(n, raw, tests)
        active = chain_spectrum(tests)
        print(kind, "literal costs", [failed(raw, i) for i in sorted(active)])
        print("probabilities multiplied by 2^n", {k: str(v*(1 << n))
                                                  for k, v in probs.items()})
        # Cheap incumbent. This alone sees a Boolean quotient. Neither the
        # quotient nor its solution was used in constructing the score.
        view = quotient(raw)
        assert view and view[-2] == 4
        feasible = []
        for bits in product(range(2), repeat=4):
            assignment = dict(enumerate(bits, 1))
            if all(any(assignment[abs(x)] == int(x > 0) for x in row)
                   for row in view[-1]):
                feasible.append(assignment)
        print(kind, "actual hits per 2^n direct draws in expectation", len(feasible))
        assert len(feasible) == {"unique": 1, "many": 16, "none": 0}[kind]
        if feasible:
            word = expand(raw, view, feasible[0])
            assert word
            for bit in (0, 1):
                selected = Selector(word, raw, bit)
                f = Field(selected.Q)
                start, direction = [0, 1]*19+[2], [0, 1]+[0]*37
                hit = selected.dense(f, start, direction, 7)
                assert hit
                t = hit & -hit
                tag = min(t, f.rotation(t), f.rotation(f.rotation(t)))
                w, tie, stitch = selected.address_rows(f, start, direction, 7, tag)
                assert sum(w) == 2 and tie == stitch and any(tie)
                print("classical mark, field, hit, answers", bit, f.q, hit, w, tie, stitch)


if __name__ == "__main__":
    compare()
    if "--shorter" in argv:
        from check_interleaved_public_pivots_and_the_ternary_charge import shorter
        shorter()
