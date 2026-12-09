"""Check every placement near the transition and the literal words at three equal overlaps."""

from fractions import Fraction

from check_coupled_parity_fiber_words_on_signed_sat_stars import printed
from check_shared_first_sites_on_numbered_parallel_sat_cells import physical, raw_input, source_with_shared_sites
from received_shared_sites_on_three_parallel_sat_cells import SharedSiteWords
from shared_first_sites_on_three_parallel_sat_cells import (
    conditional_shells, exact_packing, optimum, solve_packing, verify_packing,
)


def placements():
    expected = {
        14: (set(range(8)), set(range(8))),
        15: (set(range(2,8)), set(range(1,8))),
        16: ({5,7,8}, set(range(2,9))),
        17: (set(), {8}),
        18: (set(), set()),
    }
    threshold = Fraction(2,3)
    all_prices = {}
    for total, labels in expected.items():
        tested = [set(),set()]
        for a in range(max(0,total-15),total//2+1):
            for p in (0,1):
                price = optimum(a,total-a,p)
                all_prices[a,total-a,p] = price
                if price >= threshold:
                    tested[p].add(a)
        assert tuple(tested) == labels
        print("names in both banks, successful smaller-bank sizes at even and odd parity",
              total, tested, flush=True)
    # Monotonicity in each shared set follows from copying a bit into distinct names.
    for (a,b,p),v in all_prices.items():
        for parent in ((a-1,b,p),(a,b-1,p)):
            if parent in all_prices:
                assert v <= all_prices[parent]
    special = [all_prices[a,16-a,0] for a in (5,6,7)]
    assert special == [Fraction(89702925,134217728),Fraction(357735235,536870912),
                       Fraction(89709451,134217728)]
    print("equal-overlap even optima; placements and both-parity decisions",
          special,len(all_prices)//2,len(all_prices),flush=True)


def independent_certificates():
    for arguments in ((14,0,7,0,1),(7,8,4,4,0),(0,0,0,0,0)):
        counts = conditional_shells(*arguments)
        numeric = solve_packing(counts)
        symbolic = exact_packing(counts)
        assert numeric[0] == symbolic[0] == verify_packing(counts,*symbolic[1:])
        for bad in [((0,)*16,symbolic[2]),(symbolic[1],{})]:
            try:
                verify_packing(counts,*bad)
            except ValueError:
                continue
            raise AssertionError("accepted damaged feasibility or optimality certificate")
        print("independent linear-rational price and tight triple counts",
              arguments,numeric[0],len(numeric[2]),len(symbolic[2]),flush=True)


def contradictory_signs(decorated):
    source = source_with_shared_sites(6,10)
    changed = [(k,tuple(-s if 8 <= k < 16 and abs(s) in (91,92) else s for s in row)) for k,row in source]
    native = printed(changed, decorated)
    for p in (0,1):
        _, incoming = raw_input(native,p)
        try:
            SharedSiteWords(native.printed,iter(range(33)),incoming)
        except ValueError as exc:
            assert "common signed frame" in str(exc), str(exc)
        else:
            raise AssertionError("accepted contradictory literal signs on two shared names")
    print("two conflicting shared signs rejected at both parities",decorated,flush=True)


if __name__ == "__main__":
    placements()
    independent_certificates()
    for h in ((5,11),(6,10),(7,9)):
        assert physical(*h,False) == physical(*h,True)
    for form in (False,True):
        contradictory_signs(form)
