"""Check interpolation on connected signed cyclic windows with unavoidable comparison discrepancies."""

from collections import Counter
from fractions import Fraction as F
from random import Random

from check_imperfect_whole_star_fibers import cyclic_cells
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from conditional_implication_moments import solve_gf2
from exterior_pair_waves_before_pivot_repair import role_rows
from learning_marked_pivot_profiles_by_exterior_component import (
    learn_passing_profile, learn_printed_profile, local_error, pure_stars, repetition_balanced_marks,
    sampled_equations,
)
from one_marked_row_comparison_at_every_lifted_pivot import (
    MarkedComparisons, exterior_pair, rename_marks, row_marks,
)


def conflicting_tags(n, cells, repeats, rng):
    rows = cyclic_cells(n, 14, cells=cells, repeats=repeats, disputed=True)
    groups = role_rows(rows)
    marks = row_marks(rows, rng=rng)
    pivots = list(groups)
    pairs = []
    for j in range(cells):
        start = 2*repeats*(j*n+1)
        twins = pivots[start], pivots[start+2*(repeats-1)]
        for p in twins:
            star = groups[p]
            marks[p] = exterior_pair(star[0]), exterior_pair(star[-1])
        pairs.append(twins)
    return rows, marks, pairs


def algebra():
    assert 2*(F(14,15)**12) < 1
    assert F(19,64) + F(1,200) < F(137,440)
    for r in (3, 13, 29761):
        for n in (1001, 2003, 2**52+1):
            alpha = F(16,15) * F(60*r+2, 2*(2*r*n-2))
            assert alpha <= F(1,16) and alpha*n < 17
    rows, marks, twins = conflicting_tags(61, 2, 3, Random(190))
    checks = MarkedComparisons(rows, marks)
    assert solve_gf2(checks.ordered) is None
    for p,q in twins:
        m,t = checks.probes[p]
        assert checks.probes[q] == (m,1-t)
        assert solve_gf2((checks.probes[p], checks.probes[q])) is None
    assert solve_gf2(checks.probes[p] for p,_ in twins) is not None
    oracle = Counter()
    for address in range(2*checks.sampler.pair_count):
        if address < checks.sampler.pair_count:
            eq = checks.sampler.equation(address)
        else:
            eq = checks.ordered[(address-checks.sampler.pair_count)//225]
        oracle[eq] += 1
    for _ in range(16):
        rng = Random(5170+_)
        x = rng.getrandbits(len(checks.sampler.names))
        errors = sum(mass for (mask,t),mass in oracle.items() if (x&mask).bit_count()%2 != t)
        assert local_error(checks,x) == F(errors,2*checks.sampler.pair_count)
        sample = sampled_equations(checks, 12*(checks.sampler.rank+1), rng)
        assert sample is None or all(eq in oracle for eq in sample)
    class Overflow:
        def getrandbits(self,width):
            return (1<<width)-1
    assert sampled_equations(checks, 10, Overflow()) is None
    return len(twins), len(oracle), sum(oracle.values()), checks.sampler.rank


def learn(n, cells, seed):
    rows, marks, twins = conflicting_tags(n, cells, 3, Random(seed))
    groups = role_rows(rows)
    parts = pure_stars(groups)
    assert len(parts) == cells and set(map(len,parts.values())) == {6*n-(2 if cells>1 else 0)}
    checks = MarkedComparisons(rows, marks)
    assert all(checks.probes[p][0] == checks.probes[q][0] and checks.probes[p][1] != checks.probes[q][1]
               for p,q in twins)
    truth = {v: (v-1)%n%2 for v in checks.sampler.names}
    truth.update(dict.fromkeys(groups,0))
    assert literal_score(rows,truth)==0
    result = learn_passing_profile(rows, marks, 512, Random(seed+1))
    assert result is not None and result.solved_blocks == cells
    errors = result.answer.errors
    assert errors == literal_score(rows,result.answer.word) and 32*errors < 3*len(rows)
    misses = sum(result.discrepancies.values())
    assert cells <= misses <= F(19,64)*len(marks) and result.discrepancies == checks.profile(result.answer.word)
    assert result.answer.pair_error <= F(19,64)
    return len(rows),len(parts),result.solved_pivots,misses,result.answer.pair_error,errors


def deterministic():
    n,cells,repeats = 491, 2, 3
    rows, special, twins = conflicting_tags(n,cells,repeats,Random(66001))
    marks,_ = repetition_balanced_marks(role_rows(rows))
    for twins_at_cell in twins:
        for p in twins_at_cell:
            marks[p] = special[p]
    answer = learn_passing_profile(rows,marks,0,erase_pair=True)
    assert answer and answer.solved_blocks == cells and answer.solved_pivots == cells*(2*repeats*n-2)
    assert answer.answer.errors == literal_score(rows,answer.answer.word)
    # At the original degree the checksum-factor price survives another one percent of exterior edits.
    r = 29761
    for n0 in (61,491,2**52+1):
        uniform = F(225*(n0+2),8*r*n0)+F(1,r*n0)
        retained = (1-F(60,r-1))*F(14*(r*n0-2),60*r*n0)-F(2,100)
        assert uniform < F(1,200) and retained > F(3,32)
    return len(rows),len(marks),sum(answer.discrepancies.values()),answer.answer.errors


def repeated_tables():
    rows = cyclic_cells(61,14,repeats=3,disputed=True)
    groups = role_rows(rows)
    # All possible cyclic remainders are covered arithmetically. At complete repetition every
    # signed character of the received table must match, including after a pivot gauge change.
    star = next(iter(groups.values()))
    source = []
    for j in range(225):
        p = 100+j
        source.extend(((p if (old>0)^(j%2==1) else -p), a, b) for old,a,b in star)
    groups = role_rows(source)
    marks, bound = repetition_balanced_marks(groups)
    checks = MarkedComparisons(source,marks)
    assert not bound
    full = Counter(checks.sampler.equation(i) for i in range(checks.sampler.pair_count))
    assert full == Counter({eq: 225*count for eq,count in Counter(checks.ordered).items()})
    for f in range(1,676):
        counts = Counter(j%225 for j in range(f))
        exact = sum(abs(counts[j]-F(f,225)) for j in range(225))/2
        assert exact == F((f%225)*(225-f%225),225) <= F(225,4)
    return len(full),checks.sampler.pair_count,675


def hidden():
    rng = Random(67135)
    rows, marks, _ = conflicting_tags(61, 2, 3, rng)
    result = []
    for decorated in (False, True):
        _,_,blocks = print_native(rows,decorated)
        received, mapping = transformed([r for block in blocks for r in block],rng)
        del blocks
        named = rename_marks(marks,mapping)
        output = learn_printed_profile(received,named,512,rng)
        assert output is not None
        word,cost,discrepancies = output
        assert set(discrepancies)==set(named) and 2 <= sum(discrepancies.values()) < F(19,64)*len(named)
        assert literal_score(received,word)==cost and 32*cost < 3*len(rows)
        result.append((len(received),len(named),sum(discrepancies.values()),cost))
    return result


if __name__ == "__main__":
    print("Contradictory twin pairs, distinct equations, mixture addresses and global rank",algebra())
    print("Raw rows, components, solved pivots, marked misses, population loss and verified loss",
          [learn(n,h,seed) for n,h,seed in ((61,1,323),(67,3,39401),(127,2,9081))])
    print("Repeated signed addresses, full comparisons and exact remainder controls",repeated_tables())
    print("Deterministic adjacent-pair deletion on raw rows, with mark count, misses and literal score",
          deterministic())
    print("Concealed native rows, marked pivots, learned misses and literal scores", hidden())
