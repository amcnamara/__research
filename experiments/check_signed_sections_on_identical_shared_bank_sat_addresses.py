"""Change only signed incidences and evaluate a single physical input dictionary on both files."""

from random import Random

from check_amplified_named_sat_words_from_reversible_preparations import checksum
from check_coupled_parity_fiber_words_on_signed_sat_stars import cost,printed
from check_shared_first_sites_on_numbered_parallel_sat_cells import conserved,raw_input,source_with_shared_sites
from received_opposed_shared_bank_sat_sections import OpposedBankWords
from received_shared_sites_on_three_parallel_sat_cells import SharedSiteWords


def signed_pair(n,reversed_cells,decorated):
    aligned = source_with_shared_sites(15,0,cells=n)
    first = 8*(n-reversed_cells)
    mixed = [(k,tuple(-s if first <= k < 8*n and 91 <= abs(s) <= 105 else s for s in slots))
             for k,slots in aligned]
    assert sum(x!=y for (_,px),(_,py) in zip(aligned,mixed,strict=True)
               for x,y in zip(px,py,strict=True)) == 15*8*reversed_cells
    left,right = printed(aligned,decorated),printed(mixed,decorated)
    assert len(left.printed)==len(right.printed)
    assert all(tuple(map(abs,a))==tuple(map(abs,b)) for a,b in zip(left.printed,right.printed,strict=True))
    return left,right


def changed_incoming(incoming,n,reversed_cells):
    altered = dict(incoming)
    for k in range(n-reversed_cells,n):
        altered[30*(3+2*k)+30] ^= 1
    return altered


def raw_audit(n,reversed_cells,decorated):
    aligned,actual = signed_pair(n,reversed_cells,decorated)
    addresses = tuple(range(11*n))
    original,incoming = raw_input(aligned,0,n)
    assert set(incoming)=={abs(v) for c in actual.printed for v in c}
    outputs = []
    for adjusted,x in enumerate((incoming,changed_incoming(incoming,n,reversed_cells))):
        read = OpposedBankWords(actual.printed,addresses,x)
        assert read.types == ((0,0),(32767,1-adjusted)) and read.sizes == (n-reversed_cells,reversed_cells)
        assert read.parities == (0,)*(n-reversed_cells)+(1-adjusted,)*reversed_cells
        assert read.pins.bit_count()==90
        try:
            SharedSiteWords(actual.printed,addresses,x,expected_cells=None)
        except ValueError as exc:
            assert "common signed frame" in str(exc)
        else:
            raise AssertionError("the coherent-section entry accepted a full-bank reversal")
        reference_score,reference = actual.complete(read.incoming)
        conserved(read,reference)
        assert reference_score == cost(actual,reference)
        direct,word = read.direct_word()
        conserved(read,word)
        assert cost(actual,word)==direct==5*min(n-reversed_cells,reversed_cells)*adjusted
        rng = Random(7421)
        samples = []
        for _ in range(3):
            loss,word = read.independent_draw(rng)
            conserved(read,word)
            assert cost(actual,word)==loss
            samples.append(loss)
        outputs.append((adjusted,read.parities,cost(actual,x),reference_score,direct,samples))
    print("same ordered unsigned file, encoded length, SHA-256 aligned and changed, old input cost and outputs",
          n,reversed_cells,decorated,len(actual.printed),checksum(aligned.printed),checksum(actual.printed),
          original,outputs,flush=True)
    return outputs


if __name__ == "__main__":
    for n,r in ((3,1),(6,3)):
        assert raw_audit(n,r,False)==raw_audit(n,r,True)
