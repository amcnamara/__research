"""Scan the actual ternaries after sharing first-shore named sites across three cells."""

from fractions import Fraction
from random import Random

from check_amplified_named_sat_words_from_reversible_preparations import checksum
from check_coupled_parity_fiber_words_on_signed_sat_stars import cost, printed
from check_uniform_parity_prices_on_planted_parallel_sat_stars import stars_with_contacts
from coupling_two_parallel_stars_in_received_sat_parity_fibers import ParallelFiberRepair
from received_shared_sites_on_three_parallel_sat_cells import SharedSiteWords, mask
from shared_first_sites_on_three_parallel_sat_cells import optimum
from uniform_parity_prices_on_planted_parallel_sat_stars import parity


def source_with_shared_sites(h0,h1,*,cells=3):
    """Encode a real identification of site names before either private printer runs."""
    shared = set(range(h0)) | set(range(15,15+h1))
    remap = {30*(3+2*k)+i+1:91+i for k in range(1,cells) for i in shared}
    return [(k, tuple((1 if x>0 else -1)*remap.get(abs(x),abs(x)) for x in slots))
            for k,slots in stars_with_contacts(4,cells=cells)]


def local_price_controls():
    expected = {
        (0,0): (Fraction(900365467,1073741824),Fraction(463156441,536870912)),
        (14,0): (Fraction(180450381,268435456),Fraction(369918771,536870912)),
        (15,0): (Fraction(638311299,1073741824),Fraction(83590335,134217728)),
        (15,15): (Fraction(272008527,536870912),Fraction(35128317,67108864)),
    }
    for h, pair in expected.items():
        assert tuple(optimum(*h,p) for p in (0,1)) == pair
    print("exact conditional optima at disjoint, one bank, one site short and identical controls",
          expected, flush=True)


def raw_input(native,p,cells=3):
    exterior = {abs(native.mapping[v]):0 for v in native.sites}
    for group in range(3,3+2*cells,2):
        # The last site of the second bank is private until the fully identical control.
        # If it was identified, the surviving first group's name sets the parity of all three.
        name = 30*group + 30
        if name in exterior:
            exterior[name] = p
    for i,group in enumerate(range(4,4+2*cells,2)):
        exterior[30*group+1] = i % 2
    canonical = sum((1 ^ exterior[abs(native.mapping[v])] ^ int(native.mapping[v]<0)) << i
                    for i,v in enumerate(native.sites))
    return native.complete(canonical)


def conserved(solver, full):
    canon = sum((1 ^ full[abs(solver.native.mapping[v])] ^ int(solver.native.mapping[v]<0)) << i
                for i,v in enumerate(solver.native.sites))
    diff = canon ^ solver.incoming
    assert not diff & solver.pins and all(not parity(diff & row) for row in solver.native.rows)
    for cell in solver.cells:
        for side in (0,1):
            assert not parity(diff & mask(pair[side] for pair in cell.bijection))
    return canon


def physical(h0,h1,decorated):
    raw = printed(source_with_shared_sites(h0,h1),decorated)
    addr = tuple(range(len(raw.rows)))
    outcomes = []
    for p in (0,1):
        start, incoming = raw_input(raw,p)
        solver = SharedSiteWords(raw.printed,addr,incoming)
        assert solver.p == p and sorted(solver.h) == sorted((h0,h1)) and solver.pins.bit_count() == 90
        value = optimum(*solver.h,p)
        shared = mask(solver.common[0]+solver.common[1])
        direct, full = solver.signed_word()
        conserved(solver,full)
        assert cost(raw,full) == direct == 0
        assert cost(raw,incoming) == start
        if 0 < h0+h1 < 30:
            edits = shared & -shared
            for cell in solver.cells:
                private = mask(i for i,_,_ in cell.bijection) & ~shared
                edits |= private & -private
            assert parity(edits & shared) == 1 and all(not parity(edits & r) for r in raw.rows)
        try:
            prior = ParallelFiberRepair(raw,addr,1)
        except ValueError as exc:
            assert 0 < h0+h1 < 30 and "thirty-site" in str(exc), str(exc)
            old = None
        else:
            old = prior.compared_words(incoming)[0]
            assert cost(raw,old.physical) == old.loss
            old = old.loss
        rng = Random(81027)
        seen = []
        for _ in range(12):
            score, output = solver.draw(rng)
            conserved(solver,output)
            assert cost(raw,output) == score
            seen.append(score)
        witnesses = {}
        for a in range(solver.h[0]+1):
            for b in range(solver.h[1]+1):
                if len(witnesses) == 2 or (sum(solver.h) == 30 and (a+b) % 2 != p):
                    continue
                pattern = mask(solver.common[0][:a] + solver.common[1][:b])
                for triple,mass in solver.conditional_law(a,b).items():
                    verdict = sum(triple) <= 18
                    if verdict not in witnesses and mass > 0:
                        score, output = solver.fill(pattern,triple,rng)
                        conserved(solver,output)
                        assert cost(raw,output) == score and (score < Fraction(1485,16)) == verdict
                        witnesses[verdict] = score
        assert len(witnesses) == 2
        outcomes.append((p,value,start,direct,old,tuple(seen),witnesses))
    print("shared slots, native format, SHA256, native clauses, sharp probabilities and native draws",
          h0,h1,decorated,checksum(raw.printed),len(raw.printed),outcomes,flush=True)
    return outcomes


if __name__ == "__main__":
    local_price_controls()
    for h0,h1 in ((0,0),(14,0),(15,0),(7,8),(15,15)):
        assert physical(h0,h1,False) == physical(h0,h1,True)
