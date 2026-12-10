"""Check two feasible exact-cover signings on the same literal SAT prism with all compiler labels withheld."""

from collections import Counter
from itertools import product
from random import Random

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_original_vertices_after_uniform_planar_sat_buffer_sampling import local_prices
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from local_measurement_ranks_on_numbered_cyclic_sat_sources import LocallyMeasuredReference
from measuring_supported_affine_codes_on_planar_sat_ornaments import compile_matching
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from repairing_measured_named_planar_sat_words import MeasuredNativeRepair


def local_controls():
    expected = {
        (3,4): [((-5,6),(-4,8)),((-5,3),(-4,6)),((-5,3),(-4,2)),((-4,9),(-3,6))],
        (2,7): [((-5,2),(-5,4)),((-5,1),(-5,2)),((-5,1),(-5,2)),((-4,5),(-4,4))],
    }
    for sites, tables in expected.items():
        for i,(a,b) in enumerate(product((0,1),repeat=2)):
            by_bit = [Counter(),Counter()]
            for x,energy in enumerate(local_prices(0,a,b)):
                bit = ((x>>sites[0]) ^ (x>>sites[1])) & 1
                by_bit[bit][energy] += 1
            assert tuple((min(t),t[min(t)]) for t in by_bit) == tables[i]
    print("actual weighted/flat interior tables, endpoint cases, exhaustive spin prices",2,4,32768)


def received(decorated):
    common = ((0,2,4),(0,2,5),(0,3,4))
    jobs = [compile_matching(2,common+(last,),6) for last in ((1,3,5),(1,2,4))]
    graph = jobs[0].graph
    rich,_ = triangle_rich_cubic(graph)
    case = independent_set_print(rich,decorated,repeats=1,seed=74511+decorated)
    pins = physical_pins(case,case.frame(0,Random(64571)))
    reader = NumberedCyclicSAT(case.native.printed)
    repeats = 2*len(rich)+31
    temperature = grid_weight(COLD_CELL)**repeats
    for job,distance in zip(jobs,(2,4),strict=True):
        exact = min(sum(y[:job.weighted]) for y in product((0,1),repeat=len(job.features)) if job.valid(y))
        assert exact == distance
        evidence = job.physical(case)
        occurrences = Counter(v for sites,_ in evidence for v in sites)
        assert max(map(lambda row:len(row[0]),evidence)) <= 180 and max(occurrences.values()) <= 3
        conditioned = LocallyMeasuredReference(reader,pins,evidence,weight=temperature)
        m = conditioned.minima
        assert len(conditioned.law.join.pieces)==1 and conditioned.law.price==0
        assert conditioned.floor-conditioned.law.floor == distance and len(conditioned.fiber.lanes)==0
        assert max(m.cut_dimensions)==0 and max(m.local_ranks)==len(conditioned.fiber.logical)
        thermal = conditioned.draw(Random(849612))
        repair = MeasuredNativeRepair(reader,pins,evidence)
        assert repair.rank==0
        feasible = repair.repair().word
        words, projected, scores = [], [], []
        for named in (thermal,feasible):
            price,word = reader.native.complete(named)
            assert literal_loss(case.native.printed,word,set(word)) == price
            assert all(word[v]==value for v,value in pins.items())
            assert all(sum(word[v] for v in sites)%2==value for sites,value in evidence)
            y = job.read(case,word)
            assert job.valid(y)
            projected.append(sum(y[:job.weighted]))
            words.append(word)
            a,b,c = repair.prices.prices(named).actual
            scores.append(repeats*(a+b)+c)
        assert projected[0] == distance
        p,_,rows,raw = checked_repeated_words(reader.native,reader.fibers.pinned,repeats,words)
        assert raw==tuple(scores) and 16*scores[1] < 45*p
        print("same physical prism, decorated, weighted/flat bits, d/r, absolute floor/count, projected weights,"
              " original P, rows, thermal/repair costs",decorated,job.weighted,len(job.features)-job.weighted,
              len(evidence),repair.rank,conditioned.floor,conditioned.g,projected,p,rows,raw,flush=True)


if __name__ == "__main__":
    local_controls()
    for decorated in (False,True):
        received(decorated)
