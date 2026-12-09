"""Check the two-phase amplitude, its row truncation and the candidate-offset test exactly."""

from fractions import Fraction
from itertools import product
from random import Random

from quantum_source_fingerprint import fwht


def row_coefficients(table):
    return [tuple(Fraction(z,len(row)) for z in fwht(row)) for row in table]


def soft(value,threshold):
    return max(value-threshold,0)-max(-value-threshold,0)


def joint_rows(g_rows,d_rows):
    """G has rows y and Fourier coordinate u; D has rows u and coordinate v."""
    side=len(g_rows)
    output={}
    for b in range(side):
        effective=[sum(g_rows[y][u]*d_rows[u][y^b] for y in range(side)) for u in range(side)]
        for a,total in enumerate(fwht(effective)):
            output[a,b]=Fraction(total,side)
    return output


def full_gate_amplitudes(g,d):
    side=len(g)
    start=[g[y][x] for x in range(side) for y in range(side)]
    after_d=[w*d[u][v] for (u,v),w in zip(product(range(side),repeat=2),fwht(start),strict=True)]
    return {key:Fraction(w,side**3) for key,w in zip(product(range(side),repeat=2),fwht(after_d),strict=True)}


def verify(g,d,alpha,beta,delta):
    side=len(g)
    raw_g,raw_d=map(row_coefficients,(g,d))
    full=full_gate_amplitudes(g,d)
    assert sum(w*w for w in full.values())==1 and joint_rows(raw_g,raw_d)==full
    cut_g=[[soft(w,alpha) for w in row] for row in raw_g]
    cut_d=[[soft(w,beta) for w in row] for row in raw_d]
    approximate=joint_rows(cut_g,cut_d)
    error2=sum(min(abs(w),alpha)**2 for row in raw_g for w in row)/side
    # Compare the squared remainder after paying the second cutoff.
    for key,amplitude in full.items():
        error=max(0,abs(approximate[key]-amplitude)-beta/alpha)
        assert error*error<=error2
    # Every heavy clipped output requires many actual y rows to generate its offset.
    for (a,b),amplitude in approximate.items():
        if abs(amplitude)<delta:
            continue
        hits=sum(any(cut_g[y][u] and cut_d[u][y^b] for u in range(side)) for y in range(side))
        assert Fraction(hits,side)>=alpha*abs(amplitude)
    return len(full)


def exact_controls():
    cases=coordinates=0
    for bits_g,bits_d in product(range(16),repeat=2):
        def square(bits):
            return [[1-2*((bits>>(2*i+j))&1) for j in range(2)] for i in range(2)]
        coordinates+=verify(square(bits_g),square(bits_d),Fraction(1,8),Fraction(1,32),Fraction(1,8))
        cases+=1
    rng=Random(922761)
    for side,repeats in ((4,72),(8,16),(16,3)):
        for _ in range(repeats):
            g=[[rng.choice((-1,1)) for _ in range(side)] for _ in range(side)]
            d=[[rng.choice((-1,1)) for _ in range(side)] for _ in range(side)]
            coordinates+=verify(g,d,Fraction(1,8),Fraction(1,64),Fraction(1,8))
            cases+=1
    print("exact table pairs, joint amplitudes, soft-truncation and offset inequalities",cases,coordinates)


def both_sides_and_switch():
    from listing_two_phase_words_with_conditional_walsh_queries import ConditionalPhaseLists
    from received_two_phase_sat_shift_formulas import paired_quadratic
    rng=Random(53821)
    generic=0
    for width in (1,2,3):
        side=1<<width
        for _ in range(6):
            g=[[rng.choice((-1,1)) for _ in range(side)] for _ in range(side)]
            d=[[rng.choice((-1,1)) for _ in range(side)] for _ in range(side)]
            reader=ConditionalPhaseLists(width,lambda x,y:(1-g[y][x])//2,
                                         lambda u,v:(1-d[u][v])//2)
            exact=full_gate_amplitudes(g,d)
            delta=Fraction(1,2)
            alpha=delta**2/(16*side)
            heavy={w for w,value in exact.items() if abs(value)>=delta}
            for which in ("first","second"):
                result=reader.candidates(delta,rng,alpha=alpha,sparse_side=which)
                assert heavy <= result
                generic+=len(exact)
    for width in (2,4,6):
        side=1<<width
        def first(x,y):
            return ((x&y).bit_count()%2) ^ (int(y>=side//2)*paired_quadratic(x,width))
        g=[[1-2*first(x,y) for x in range(side)] for y in range(side)]
        d=[[1-2*((u&v).bit_count()%2) for v in range(side)] for u in range(side)]
        observed=full_gate_amplitudes(g,d)[0,0]
        expected=(1+Fraction(1,1<<(width//2)))/2
        assert observed==expected
        for y in range(side//2,side):
            assert {abs(c) for c in fwht(g[y])}=={1<<(width//2)}
    print("unpromised bit queries in both orientations, amplitudes; second-only dense-half controls",generic,3)


if __name__=="__main__":
    exact_controls()
    both_sides_and_switch()
