"""Literal threshold, translation, sparse gain and perfect-completeness controls."""

from fractions import Fraction
from itertools import permutations, product
from random import Random

from affine_residuals_at_five_row_junctions import independent_pins
from check_boolean_formulas_in_one_quaternary_tree import native_scores
from recovering_quaternary_addition_from_signed_packets import DIGITS, signed_packet
from residual_loss_after_xor_extraction import walsh_eighths
from scoring_ordinary_clauses_on_signed_carry_orbits import (
    CarryExterior, covering_terms, gap_print, literal_loss, original_passer, round_chart,
    transparent_star,
)


def corner_row(sites,corner):
    return tuple(-v if (corner >> i) & 1 else v for i,v in enumerate(sites))


def frame_translations():
    source = tuple(product(DIGITS,repeat=2))
    all_masks = tuple(product(DIGITS,repeat=3))
    perm = list(permutations(DIGITS))
    moves = 0
    rng = Random(78)
    for i in range(96):
        frames = (perm[i%24],rng.choice(perm),rng.choice(perm))
        reg = ((1,2),(3,4),(5,6))
        (_,rows),_ = signed_packet(reg,(0,1,2),frames,6)
        table = {(x,y,frames[2].index((frames[0][x]+frames[1][y])%4)) for x,y in source}
        seen = {s for s in all_masks if all(tuple(d^e for d,e in zip(w,s)) in table for w in table)}
        predicted = {s for s in all_masks if tuple(f[d]^f[0] for f,d in zip(frames,s))
                     in ((0,0,0),(0,2,2),(2,0,2),(2,2,0))}
        assert len(seen) == 4 and seen == predicted
        chart = CarryExterior(rows,())
        base = chart.first_core_word()
        dim,forms = chart.translation_forms(base)
        assert dim == 2
        for seed in range(4):
            word = sum(((f&1)^(((f>>1)&seed).bit_count()%2)) << (v-1) for v,f in forms.items())
            assert not literal_loss(rows,word)
        moves += len(all_masks)
    return moves


def counted_spectra():
    rng = Random(517)
    ntests = 0
    for dim in range(1,7):
        for _ in range(32):
            forms = {v:rng.randrange(1 << (dim+1)) for v in range(1,11)}
            rows = [corner_row(rng.sample(list(forms),3),rng.randrange(8)) for _ in range(24)]
            spectrum = walsh_eighths(rows,forms)
            basis,selected = independent_pins(dict(sorted(spectrum.items())))
            rank = len(basis)
            cover,degree = covering_terms(spectrum,basis)
            cover_span = {0}
            for a in cover:
                cover_span |= {a^b for b in cover_span}
            assert set(spectrum).intersection(cover_span)-{0} == set(cover)
            assert len(cover)*degree >= rank
            keep = {0}
            for x in selected:
                keep |= {v^x for v in keep}
            assert set(spectrum).intersection(keep)-{0} == set(selected)
            s = len(set(spectrum)-{0})
            assert len(selected)*(2*s-rank) >= rank*rank
            costs = []
            for seed in range(1 << dim):
                word = sum(((f&1)^(((f>>1)&seed).bit_count()%2)) << (v-1) for v,f in forms.items())
                actual = literal_loss(rows,word)
                fourier = sum(w*(1-2*((a&seed).bit_count()%2)) for a,w in spectrum.items())
                assert fourier == 8*actual
                costs.append(actual)
                ntests += 1
            report = round_chart(rows,forms)
            assert Fraction(report.mean_eighths,8) == Fraction(sum(costs),len(costs))
            assert 8*report.loss <= report.mean_eighths-report.gain_eighths
            assert report.gain_eighths >= len(selected)
    return ntests


def density_controls():
    rng = Random(81)
    triple = (1,2,3)
    all_eight = tuple(corner_row(triple,i) for i in range(8))
    results = []
    for t in (47,48,49):
        exterior = (all_eight*7)[:t]
        core = transparent_star(exterior,1)
        report = CarryExterior(core,exterior).transparent_word()
        assert len(core) == 16 and sum(literal_loss(exterior,w) for w in range(8)) == t
        assert report.loss == t//8
        combined = list(core+exterior)
        rng.shuffle(combined)
        from_input = original_passer(combined)
        assert (from_input is not None) == (32*(t//8) < 3*(16+t))
        results.append((len(core),t,report.loss))
    p = 16
    q = 7*p
    exterior = tuple(corner_row((1+i,1+q+i,1+(i+1)%q),mask)
                     for i in range(q) for mask in range(1,8))
    core = transparent_star(exterior,p)
    chart = CarryExterior(core,exterior)
    report = chart.transparent_word()
    assert len(exterior) == 49*p and not literal_loss(exterior,0)
    assert (report.mean_eighths,report.rank,report.support) == (7*q,2*q,6*q)
    assert 4*(report.mean_eighths-2) >= 3*(len(core)+len(exterior))
    assert 4*(report.mean_eighths-report.gain_eighths) < 3*(len(core)+len(exterior))
    shuffled = list(core+exterior)
    rng.shuffle(shuffled)
    found = original_passer(shuffled)
    assert found is not None and literal_loss(shuffled,found.word) == found.loss
    physical = native_scores(shuffled,found.word,found.loss)
    return results,(len(core),len(exterior),report.rank,report.support,
                    report.gain_eighths,report.loss,physical)


def chart_endpoint():
    # Each Y has an ordinary use and a swapped use. Its translation mask is therefore zero.
    swap = (0,2,1,3)
    regs = [(2*i+1,2*i+2) for i in range(4+3*3*8)]
    last = 2*len(regs)
    core,exterior = [],[]
    witnesses = [0]*len(regs)
    for j in range(8):
        triple = []
        for k in range(3):
            y = 4+3*(3*j+k)
            z,helper = y+1,y+2
            for ports,frames in (((k,y,z),(DIGITS,)*3),((y,3,helper),(swap,DIGITS,DIGITS))):
                (_,packet),last = signed_packet(regs,ports,frames,last)
                core.extend(packet)
            triple.append(regs[z][1])
            if j == k == 0:
                witnesses[y] = witnesses[z] = 2
                witnesses[helper] = 1
        exterior.append(corner_row(triple,j))
    short = tuple(exterior)
    exterior = short*(3*len(core)//len(short))
    chart = CarryExterior(core,exterior)
    base = chart.first_core_word()
    dim,forms = chart.translation_forms(base)
    assert all(walsh_eighths([row],forms)[0] == 1 for row in short)
    orbit = chart.orbit_word()
    assert orbit.rank == 0 and 32*orbit.loss == 3*len(chart.rows)
    transparent = chart.transparent_word()
    assert transparent is not None and 32*transparent.loss < 3*len(chart.rows)
    # All private helper bits follow from their original signed truth tables.
    raw = sum(((witnesses[i]>>b)&1) << (v-1) for i,pair in enumerate(regs) for b,v in enumerate(pair))
    digits = {e:sum(((raw>>(v-1))&1)<<b for b,v in enumerate(pair))
              for e,pair in enumerate(chart.source.registers)}
    for table in chart.source.tables:
        raw |= table.lift(digits)
    assert literal_loss(chart.rows,raw) == 0
    return len(core),len(exterior),dim,orbit.loss,transparent.loss


def gap_receipts():
    results = []
    for corners in (tuple(range(1,8)),tuple(range(8))):
        old = tuple(corner_row((1,2,3),j) for j in corners)
        core,tail = gap_print(old,Fraction(4))
        chart = CarryExterior(core,tail)
        peeled = chart._peeling(chart.exposed)
        assert peeled is not None and len(tail) == 4*len(core)
        for word in range(8):
            complete = chart._extend(peeled,word)
            assert not literal_loss(core,complete) and literal_loss(tail,complete) == 64*literal_loss(old,word)
        minimum,best = min((literal_loss(tail,w),w) for w in range(8))
        search = original_passer(tail+core)
        assert (search is not None) == (minimum == 0)
        physical = native_scores(chart.rows,chart._extend(peeled,best),minimum)
        results.append((len(core),len(tail),minimum,3*len(chart.rows)//32,physical))
    return results


def raw_cover_control():
    # Eight copies meet in name 1. The whole planted word is used only to check satisfiability.
    fixture = (
        (4, -6, -9), (3, -7, 9), (-2, -3, 8), (1, 3, -7), (-1, -2, -6),
        (-2, 5, -8), (-2, 3, -7), (2, 6, -7), (-1, -2, -3), (-1, -4, -8),
        (4, 7, -9), (-6, 8, 9), (1, 3, -8), (-2, -6, 9), (-1, -6, 7),
        (3, -4, 6), (2, -3, 8), (1, -3, 5), (2, -5, 8), (-2, -5, 6),
        (-3, 7, 9), (2, -5, 7), (-1, 2, 5), (-1, 6, 7), (-2, 7, -9),
        (-1, 4, 7), (3, -5, -7), (-1, 4, -7), (-2, -3, -4), (-3, -6, 8),
        (-5, -6, -7), (1, -2, 4), (-1, -2, 7), (4, 5, -8), (-1, -4, -7),
        (1, -4, -5), (-3, -4, -8), (5, -7, -8),
    )
    results = []
    for copies in (4,8):
        rows = [tuple(lit if abs(lit) == 1 else (abs(lit)+8*i)*(1 if lit > 0 else -1)
                      for lit in row) for i in range(copies) for row in fixture]
        forms = {v:1 << v for v in range(1,8*copies+2)}
        spec = walsh_eighths(rows,forms)
        basis,old = independent_pins(dict(sorted(spec.items())))
        cover,degree = covering_terms(spec,basis)
        old_gain = max(sum(abs(spec[a]) for a in old),max(abs(w) for a,w in spec.items() if a))
        new_gain = sum(abs(spec[a]) for a in cover)
        assert degree <= 3 and literal_loss(rows,0) == 0
        assert 32*((len(rows)-old_gain)//8) >= 3*len(rows) > 32*((len(rows)-new_gain)//8)
        found = original_passer(rows)
        assert found is not None and found.loss == literal_loss(rows,found.word)
        results.append((len(rows),old_gain,new_gain,found.loss))
    return results


if __name__ == "__main__":
    print("actual signed packet translation masks",frame_translations(),flush=True)
    print("independent seed-word Fourier scores",counted_spectra(),flush=True)
    print("strict density and rank controls",density_controls(),flush=True)
    print("constant orbit with an exterior-perfect lift",chart_endpoint(),flush=True)
    print("literal perfect/far threshold prints",gap_receipts(),flush=True)
    print("raw connected gain over the common-neighbor graph certificate",raw_cover_control(),flush=True)
