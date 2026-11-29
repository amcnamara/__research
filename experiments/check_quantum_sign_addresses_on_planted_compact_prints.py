"""Audit all native addresses of the planted-sign family and the exact Walsh interrogation factor."""

from fractions import Fraction as F
from math import comb
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from check_whole_component_pivot_laws import complete_corner_model
from preserving_all_row_parities_when_planting_a_compact_word import directed_rows,planted_twin


def native_addresses(decorated):
    base = complete_corner_model()
    heads = sorted({abs(a) for _,a,_ in directed_rows(base.rows,2)})
    def records(mask):
        plant = {v:(mask>>i)&1 for i,v in enumerate(heads)}
        rows = planted_twin(base.rows,plant,2)
        flat = [row for block in print_native(rows,decorated)[2] for row in block]
        result,_ = transformed(flat,Random(19689))
        return result
    zero = records(0)
    owner = {}
    alternate = {}
    for i,_ in enumerate(heads):
        changed = records(1 << i)
        for j,(old,new) in enumerate(zip(zero,changed,strict=True)):
            if old != new:
                assert j not in owner
                owner[j],alternate[j] = i,new
    for mask in range(1 << len(heads)):
        current = records(mask)
        assert all(row == (alternate[j] if j in owner and (mask >> owner[j])&1 else zero[j])
                   for j,row in enumerate(current))
    assert len(owner) == 6*len(base.rows)
    return len(zero),len(owner),len(heads)


def interrogation(width):
    result = []
    for queries in range(width+1):
        support = [s for s in range(1 << width) if s.bit_count() <= queries]
        size = sum(comb(width,i) for i in range(queries+1))
        assert size == len(support)
        success = F(size,1 << width)
        for truth in range(1 << width):
            weights = []
            for readout in range(1 << width):
                numerator = sum((-1)**((s & (truth^readout)).bit_count()%2) for s in support)
                weights.append(F(numerator**2,(1 << width)*size))
            assert sum(weights) == 1 and weights[truth] == success
        result.append(success)
    return result


if __name__ == "__main__":
    print("All shuffled 19- and 25-row addresses over sixteen plants",native_addresses(False),native_addresses(True),flush=True)
    print("Exact Walsh support factor for four unknown exterior bits",interrogation(4),flush=True)
