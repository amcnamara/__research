"""Check raw Fourier tilts against literal words, labeled forms and overlapping clauses."""

from fractions import Fraction as F
from math import comb, prod
from random import Random

from check_parity_scores_at_five_row_junctions import realize_source_word
from raw_bit_degree_for_independent_or_clauses import (
    GAMMA, ProjectedTripleProduct, critical_bracket, ground_coefficients,
    packet_parameters, subcritical_bound,
)
from raw_fourier_orbits_at_disjoint_or_clauses import (
    MaskOrbits, passing_kernel, reference_profiles, strict_optimum,
)
from source_ground_certificates import is_psd


def walsh(values):
    result = list(values)
    step = 1
    while step < len(result):
        for start in range(0,len(result),2*step):
            for i in range(start,start+step):
                x,y = result[i],result[i+step]
                result[i],result[i+step] = x+y,x-y
        step *= 2
    return result


def loss(word,n):
    return sum(((word >> (3*i)) & 7) == 0 for i in range(n))


def local_parameters():
    (zl,zh),(lo,hi) = critical_bracket(65)
    assert F("0.026866414717") < zl < zh < F("0.026866414718")
    assert F("0.00363336457512") < lo < hi < F("0.00363336457514")
    checks = 0
    for z in (zl,zh,F(1,40),F(1,36),F(1,27),F(1,20)):
        u,q,k = packet_parameters(z)
        c = ground_coefficients(z)
        v = [c[i.bit_count()] for i in range(8)]
        matrix = [[u/8+((a.bit_count()-z) if a == b else 0) for a in range(8)]
                  for b in range(8)]
        assert is_psd(matrix) and all(sum(x*y for x,y in zip(row,v)) == 0 for row in matrix)
        assert F(sum(v)**2,8*sum(x*x for x in v)) == q
        assert F(sum(i.bit_count()*x*x for i,x in enumerate(v)),sum(x*x for x in v)) == k
        checks += 1
    return float((zl+zh)/2),float((lo+hi)/2),checks


def projected_atoms():
    compared = 0
    for n in (1,2,3,4):
        for d in range(min(3*n,4)+1):
            c = (7,-2,3,-1)
            arrays = [prod(c[((i >> (3*j)) & 7).bit_count()] for j in range(n))
                      if i.bit_count() <= d else 0 for i in range(8**n)]
            values = walsh(arrays)
            total = sum(v*v for v in values)
            model = ProjectedTripleProduct(n,d,c)
            assert 8**n*model.norm == total
            passing = 0
            for x,v in enumerate(values):
                assert model.atom(x) == F(v*v,total)
                if 32*loss(x,n) < 3*n:
                    passing += v*v
                compared += 1
            assert model.passing_probability() == F(passing,total)
    return compared


def labeled_optima():
    tests = 0
    for n in (1,2,3):
        losses = [loss(i,n) for i in range(8**n)]
        for passing,table in ((False,losses),(True,[int(32*v < 3*n) for v in losses])):
            transform = walsh(table)
            for d in range(min(3,4-n)+1):
                masks = [i for i in range(8**n) if i.bit_count() <= d]
                for cutoff in (F(0),F(1),F(n,8),GAMMA*n,F(7,8),F(9,10),F(31,32)):
                    matrix = [[(transform[a ^ b]-8**n*cutoff*(a == b))*(-1 if passing else 1)
                               for a in masks] for b in masks]
                    assert strict_optimum(n,d,cutoff,passing=passing) == (not is_psd(matrix))
                    tests += 1
    for n in (10,11,32,39,40,41,88):
        assert strict_optimum(n,1,GAMMA*n) == (n < 40)
        assert strict_optimum(n,2,GAMMA*n)
        # Sum all orbit sizes to check the stabilizers against the labeled degree ball.
        for profile in reference_profiles(n,2):
            orbit = MaskOrbits(profile,2)
            assert sum(orbit.weights) == 1+3*n+comb(3*n,2)
        # Explicit one-raw-bit Fourier phase on a clause and the actual allowed loss.
        last = (3*n-1)//32
        singles = sum(comb(n-1,k)*7**(n-1-k) for k in range(last+1))
        pinned = sum(comb(n-1,k)*7**(n-1-k) for k in range(last))
        assert passing_kernel(n,1)[1] == pinned-singles
    return tests


def overlap_and_native():
    checks = rows_scored = 0
    rng = Random(14825)
    z = F(1,40)
    u = packet_parameters(z)[0]
    for variables in (4,5,6):
        rows = [tuple((1 if j == 0 or rng.randrange(2) else -1)*
                      (1+(i+j)%variables) for j in range(3)) for i in range(variables)]
        n = len(rows)
        failure = [sum(not any(((x >> (abs(l)-1)) & 1) == (l > 0) for l in row)
                       for row in rows) for x in range(1 << variables)]
        assert not failure[-1]
        # Raw-word K has off-diagonal -1/2 at each bit flip and diagonal variables/2.
        matrix = [[3*F(variables,2)+u*failure[x]-n*z if x == y
                   else -F(3,2) if (x ^ y).bit_count() == 1 else F(0)
                   for x in range(1 << variables)] for y in range(1 << variables)]
        assert is_psd(matrix)
        for decorated in (False,True):
            rows_scored += realize_source_word(rows,(1 << variables)-1,decorated)
        checks += 1
    n,d = 512,14
    model = ProjectedTripleProduct(n,d,ground_coefficients(F(1,20)))
    success = model.passing_probability()
    assert success > F(9707,10000)
    rows = [(3*i+1,3*i+2,3*i+3) for i in range(n)]
    for decorated in (False,True):
        for _ in range(2):
            x = model.draw(rng)
            assert model.atom(x) > 0
            rows_scored += realize_source_word(rows,x,decorated)
    tail = subcritical_bound(1048576,512,1,512,z)
    assert tail < F(261,10**6)
    return checks,rows_scored,float(success),float(tail)


if __name__ == "__main__":
    print("Certified critical energy, raw degree density and exact packet matrices", local_parameters())
    print("Projected polynomial atoms checked against direct Fourier transforms", projected_atoms())
    print("Exact labeled versus orbit-compressed extremal tests", labeled_optima())
    print("Signed overlapping forms, literal rows, constructive and universal pass bounds", overlap_and_native())
