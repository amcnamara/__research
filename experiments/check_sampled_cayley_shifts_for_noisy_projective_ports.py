"""Exhaust loss certificates, invoke the signed shift solver, and score its complete native word."""

from fractions import Fraction as Q
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_conditioning_projective_line_ports import large_conditional_counts
from check_decoding_mutually_dependent_projective_ports import join_signed_blocks
from check_recovering_signed_five_row_paths import scramble
from conditional_implication_moments import solve_gf2
from cyclic_quotient_descent import divide, mul
from decoding_mutually_dependent_projective_port_blocks import ProjectivePortSource
from logarithmic_errors_in_xor_cut import rounded_cut
from projective_line_native_profiles import ProjectiveLines
from relative_quotient_padding import irreducible
from sampled_cayley_shifts_for_noisy_projective_ports import (
    GlobalJoinedWitness, GlobalPortDecoder, expanding_shifts, nonbasis, signed_edges, synchronized_words,
)
from sampling_signed_projective_line_quartets import majority_line_section


def signed_shift_checks():
    rng = Random(1496)
    shapes = []
    for s in range(2,11):
        n = 1<<s
        chosen = expanding_shifts(n)
        eigen = max(sum(1-2*((a&h).bit_count()%2) for h in chosen) for a in range(1,n))
        assert 2*eigen<=len(chosen)<=8*s
        assert len(set(chosen))-len(nonbasis(chosen))==s
        shapes.append((n,len(chosen),len(nonbasis(chosen))))
    cases = 0
    for s in (3,4):
        g = ProjectiveLines(s)
        n = g.order
        shifts = expanding_shifts(n)
        modulus = irreducible(s)
        for _ in range(12):
            planted = rng.getrandbits(g.points)
            errors = sum(1 << j for j in rng.sample(range(len(g.lines)),rng.randrange(5)))
            signs = g.syndrome(planted)^errors
            cumulative = 0
            for scale in range(1,n):
                moved = [divide(mul(h,scale),modulus)[1] for h in shifts]
                extra = set(nonbasis(moved))
                fixed = solve_gf2((h,planted>>(h-1)&1) for h in moved if h not in extra)
                normalized = planted^g.linear[fixed]
                guesses = {h:normalized>>(h-1)&1 for h in extra}
                edges = signed_edges(g,signs,moved,guesses)
                truth = [0]+[normalized>>(a-1)&1 for a in range(1,n)]
                bad = sum(truth[a]^truth[b]^v for a,b,v in edges)
                cumulative += bad
                candidate = rounded_cut(n,edges)
                violated = sum(candidate[a]^candidate[b]^v for a,b,v in edges)
                d = sum(u^v for u,v in zip(candidate,truth))
                assert violated<=15*bad and min(d,n-d)*len(shifts)<=64*bad
                cases += 1
            assert cumulative==3*len(shifts)*errors.bit_count()
    return shapes,cases


def exhaustive_certificates():
    rng = Random(664)
    tested = exact = strict = 0
    for dim in (3,4):
        g = ProjectiveLines(dim)
        free = [j for j in range(1,g.order) if j&(j-1)]
        words = [0]
        for j in free:
            words += [w^(1<<(j-1)) for w in words]
        syndromes = [g.syndrome(w) for w in words]
        for _ in range(12):
            signs = rng.getrandbits(len(g.lines))
            decoder = GlobalPortDecoder(g,signs)
            best = min((s^signs).bit_count() for s in syndromes)
            for _ in range(12):
                local = decoder.descend(rng.getrandbits(g.points))
                result = decoder.certificate(local,enumerate_residual=False)
                assert result.lower<=best<=result.loss==decoder.loss(result.word)
                optimum = min((w for w,s in zip(words,syndromes) if (s^signs).bit_count()==best),
                              key=lambda w:min((w^local^c).bit_count() for c in g.linear))
                nearest = min((optimum^local^c for c in g.linear),key=int.bit_count)
                support = {i+1 for i in range(g.points) if nearest>>i&1}
                assert support<=set(result.residual)
                exact += result.exact
                strict += decoder.loss(local)>best
                tested += 1
            result = decoder.solve()
            assert best<=result.loss<=97*best and result.lower<=best
    return tested,exact,strict


def beyond_local():
    g = ProjectiveLines(5)
    frame = 1008805411
    wrong = (0,1,4,5,9,12,13,26,38,72,91,147,154)
    signs = g.syndrome(frame)^sum(1<<i for i in wrong)
    assert majority_line_section(g,signs)[0] is None
    decoder = GlobalPortDecoder(g,signs)
    initial = decoder.certificate(decoder.descend(0))
    assert initial.loss==56 and not initial.exact
    first = next(synchronized_words(g,signs))
    assert decoder.loss(first)==13
    result = decoder.solve()
    assert result.exact and result.loss==13 and result.lower==13
    bins = large_conditional_counts(g,signs)
    total = [a+b for a,b in zip(*bins)]
    assert sum(total)==1<<26 and next(j for j,count in enumerate(total) if count)==13
    rng = Random(7625)
    rows = join_signed_blocks(g,signs,rng)
    source = ProjectivePortSource(rows)
    answer = GlobalJoinedWitness(source)
    assert direct_loss(rows,answer.full_word())==91
    recorded = 0
    physical,_ = scramble(rows,False,rng)
    observed = GlobalJoinedWitness.from_printed(physical)
    full = observed.full_word()
    assert observed.certificate.exact and direct_loss(physical,full)==91
    assert set(full)=={abs(v) for row in physical for v in row}
    recorded += len(physical)
    lo,hi = observed.normalized_mean_interval()
    assert 0<lo<hi and hi-lo<Q(1,1000000)
    return initial.loss,result.loss,sum(total),total[13],len(full),recorded


def strict_trap(dim,k,margin):
    g = ProjectiveLines(dim)
    sites = tuple(range(g.order//2,g.order//2+k))
    target = set(sites)
    d = g.order//2-1
    assert 0<margin<k-1 and margin%2
    errors = []
    for a in sites:
        eligible = [j for j,line in enumerate(g.lines) if a in line and len(target.intersection(line))==1]
        errors.extend(eligible[:(d-margin)//2])
    assert len(errors)==len(set(errors))==k*(d-margin)//2
    signs = sum(1 << j for j in errors)
    decoder = GlobalPortDecoder(g,signs)
    assert decoder.descend(0)==0
    cert = decoder.certificate(0,enumerate_residual=False)
    assert cert.exact and set(cert.residual)==target
    assert cert.loss==len(errors)-k*(k-margin-1)
    assert cert.word==sum(1 << (a-1) for a in sites)
    for j in range(k+1):
        word = sum(1 << (a-1) for a in sites[:j])
        assert decoder.loss(word)==len(errors)+j*(margin+1-j)
    named = {a:cert.word>>(a-1)&1 for a in range(1,g.order)}
    raw=g.raw_rows(signs)
    assert direct_loss(raw,named)==cert.loss
    return g.points,k,margin,len(errors),cert.loss,len(raw)


if __name__=="__main__":
    print("constructed Cayley spectra, extra guessed bits and rational signed roundings",signed_shift_checks(),flush=True)
    print("independently exhaustive minima, exact certificates and nonoptimal stable seeds",exhaustive_certificates(),flush=True)
    print("failed vote, signed correction, orbit census and fully renamed native rows",beyond_local(),flush=True)
    print("growing strictly stable starting words and exact residual recovery",
          [strict_trap(6,4,1),strict_trap(9,22,9)],flush=True)
