"""Check the bit-noise bridge and exact one-pin sectors on the tied signed packets."""

from fractions import Fraction as F
from itertools import product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_degree_matching_for_three_junction_paths import packet, scope_map
from correcting_failed_three_scope_paths import CorrectedPathWinding
from paired_winding_at_native_junctions import windable
from three_junction_winding_on_five_external_bits import windable_up_to_five
from windable_table_exchange import noise_endpoint, noise_plan, windable_exchange_steps
from winding_at_signed_five_row_junctions import BITS


def noise_controls(rng):
    words = tuple(product(BITS, repeat=3))
    a = {x:F(4**(3-sum(x))) for x in words}
    b = {x:F(3*4**sum(x)) for x in words}
    assert windable(tuple(a.values())) and windable(tuple(b.values()))
    # Both endpoints wind, yet even their equal-mean affine midpoint fails.
    assert not windable(tuple((3*a[x]+b[x])/2 for x in words))
    start, end = [((0,1,2),a)], [((0,1,2),b)]
    fw = list(windable_exchange_steps(start,end))
    bw = list(windable_exchange_steps(start,end,True))
    jumps = checks = 0
    for (tables,scope,left,right), (back,s,r,l) in zip(fw,reversed(bw),strict=True):
        assert (scope,left,right) == (s,l,r)
        old, new = tables[0][1], back[0][1]
        assert windable(tuple(old.values())) and windable(tuple(new.values()))
        for x in words:
            key = x if scope else ()
            assert new[x]*left[key] == old[x]*right[key]
            if scope:
                assert F(1,2) <= right[key]/left[key] <= 2
            checks += 1
        jumps += int(not scope)
    assert jumps == 1
    additional = 0
    for _ in range(45):
        values = {x:F(rng.randrange(1,10),rng.randrange(1,5)) for x in words}
        if windable(tuple(values.values())):
            stages, final = noise_plan(values)
            assert set(final.values()) == {sum(values.values())/len(values)}
            for base,flipped,levels in stages:
                for j in range(levels+1):
                    result = noise_endpoint(base,flipped,levels,j)
                    assert windable(tuple(result.values()))
                    additional += 1
    # A positive five-terminal circuit consisting of a ternary and a binary.
    five = {x:F((3 if x[:2] == (0,0) else 1)*(2 if sum(x[2:])==1 else 1))
            for x in product(BITS,repeat=5)}
    assert windable_up_to_five(tuple(five.values()))
    plan, final = noise_plan(five)
    for base,flipped,levels in plan:
        middle = noise_endpoint(base,flipped,levels,1)
        assert windable_up_to_five(tuple(middle.values()))
    return len(fw), checks, additional, len(plan), next(iter(final.values()))


def native_one_pin(rng):
    scopes = scope_map(product(range(3),range(3,6)))
    records = []
    for decorated,far in product(BITS,repeat=2):
        rows = [r for i,s in scopes.items()
                for r in packet(s,0 if i in (0,3) else -2 if i in (4,5) else 1,far)]
        rows = [tuple(-v if abs(v) in (2,6) else v for v in r) for r in rows]
        model = CorrectedPathWinding(rows,decorated)
        assert len(model.failed) == 1 and model.sectors == 2
        bad, = model.failed
        assert model.sector_sites[0] in bad.internal
        factors = [model.sector_factors(i)[0] for i in BITS]
        assert all(scope==bad.external for scope,_ in factors)
        for x, value in bad.table.items():
            assert sum(data[x] for _,data in factors) == value
        # Use the exact sector route directly, independently of the envelope trial.
        word = model.sector_boundary(rng)
        assert set(word) == set(model.reference.sites)
        full = model.sample_exact(rng)
        records.append((decorated,far,len(bad.table),len(full),direct_loss(rows,full)))
    return records


if __name__ == '__main__':
    rng = Random(9471)
    print("reversible noise moves, atom identities, other ternary stages, five-bit channels and mean",
          noise_controls(rng), flush=True)
    print("two exact sectors on the original unpinned printers and promises", native_one_pin(rng), flush=True)
