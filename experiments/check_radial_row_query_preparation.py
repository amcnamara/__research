"""Check the coherent preparation table against the literal corner-oracle transform."""

from fractions import Fraction as F
from itertools import product
from math import prod

from radial_row_queries_for_switched_or_clauses import RadialRowQueryTilt, classical_pass_probability


def check_preparation():
    kernels = branches = atoms = 0
    for n,coefficients in ((1,(2,)), (1,(0,-3)), (2,(2,0,5)), (3,(4,-3,2))):
        circuit = RadialRowQueryTilt(n,coefficients)
        corners = tuple((3*i+6)%8 for i in range(n))
        mask_weights = []
        for masks in product(range(8),repeat=n):
            used = sum(bool(m) for m in masks)
            if used>circuit.queries or not coefficients[used]:
                mask_weights.append(0)
                continue
            prior = 0
            probability = F(1)
            for i,mask in enumerate(masks):
                choices = circuit.next_mask(n-i,prior)
                assert sum(choices) == 1
                probability *= choices[mask]
                prior += bool(mask)
            assert probability == F(coefficients[used]**2,circuit.suffix[-1][0])
            sign = circuit.terminal_sign(used)
            calls = circuit.schedule(masks)
            assert len(calls) == circuit.queries
            query_phase = prod((-1)**((mask & corners[row]).bit_count()) for row,mask in calls)
            mask_weights.append(sign*abs(coefficients[used])*query_phase)
            branches += 1
        # The independent Walsh transform applies the final H gates.
        stride = 1
        while stride < len(mask_weights):
            for start in range(0,len(mask_weights),2*stride):
                for lo in range(start,start+stride):
                    a,b = mask_weights[lo],mask_weights[lo+stride]
                    mask_weights[lo],mask_weights[lo+stride] = a+b,a-b
            stride *= 2
        masses = []
        for x,weight in zip(product(range(8),repeat=n),mask_weights):
            direct = F(weight**2,8**n*circuit.suffix[-1][0])
            assert direct == circuit.word_probability(x,corners)
            masses.append((sum(a == b for a,b in zip(x,corners)),direct))
            atoms += 1
        assert sum(mass for _,mass in masses) == 1
        for k in range(-1,n+1):
            assert sum(mass for j,mass in masses if j<=k) == circuit.pass_probability(k)
        kernels += 1
    return kernels,branches,atoms


if __name__ == "__main__":
    print("Prepared radial protocols, Fourier paths and full output atoms",check_preparation())
    d = 32
    protocol = RadialRowQueryTilt(1024,[25**(d-j) for j in range(d+1)])
    quantum = protocol.pass_probability(95)
    classic = classical_pass_probability(1024,d,95)
    assert F(999842,10**6) < quantum < F(999843,10**6)
    assert F(2373,10**6) < classic < F(2374,10**6)
    print("At 1024 clauses and 32 queries, coherent protocol and classical optimum",
          float(quantum),float(classic))
