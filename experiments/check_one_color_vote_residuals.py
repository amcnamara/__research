"""Exact implication certificates, literal failed-row trajectories and the 17,152-row controls."""

from collections import Counter
from itertools import product
from random import Random

from check_parity_scores_at_five_row_junctions import realize_source_word
from check_signed_literal_votes_on_matching_error_sources import literal_loss, match_all_types
from one_color_vote_residuals import VoteResidual, check_contradictions, color_classes
from rounding_one_shore_of_binary_residuals import round_shore
from signed_literal_votes_on_matching_error_sources import (
    MajorityParityRepair, balanced_layer_corner, linear_type_fixture, switched_corners,
)


def small_controls():
    rows = [(1+a, (-1 if a^b else 1)*(3+b), (-1 if b^c else 1)*(5+c))
            for a,b,c in product(range(2),repeat=3)]
    model = MajorityParityRepair(rows)
    shores = color_classes(model)
    checks = transitions = 0
    for i in range(3):
        for pin in range(4):
            fixed = sum(((pin>>j)&1)<<v for j,v in enumerate(shores[i]))
            residual = VoteResidual(model,shores,i,fixed)
            valid = sorted({residual.lift(word) for word in range(64)})
            losses = [literal_loss(rows,word) for word in valid]
            sol = residual.exact_solution()
            assert (sol is None) == (min(losses)>0)
            if sol is not None:
                assert literal_loss(rows,sol) == 0
            for word, true_loss in zip(valid,losses):
                left,right = residual.false_sides(word)
                failed = [j for j in range(len(residual.rows)) if left&right&(1<<j)]
                assert len(failed) == true_loss
                for routine in (residual.disjoint_contradictions,residual.paired_contradictions):
                    cert = routine(word,Random(word))
                    assert check_contradictions(residual.rows,cert) <= min(losses)
                for rank,j in enumerate(failed):
                    for side in (0,1):
                        class Tape:
                            def __init__(self):
                                self.draws = iter(((len(failed),rank),(2,side)))
                            def randrange(self,size):
                                expected,value = next(self.draws)
                                assert size == expected
                                return value
                        path = list(residual.visits(1,Tape(),word))
                        next_word = word ^ (1<<(abs(residual.rows[j][side])-1))
                        assert path == [(word,true_loss),(next_word,literal_loss(rows,next_word))]
                        transitions += 1
                checks += 1
    return checks,transitions


def sources():
    half = 67
    typed = list(linear_type_fixture(half,33,31))
    errors = match_all_types(typed,half)
    seen = Counter()
    corners = []
    for _,typ,_ in typed:
        corners.append(balanced_layer_corner(typ.bit_count()%2,seen[typ]//half))
        seen[typ] += 1
    rng = Random(992571)
    switch = rng.getrandbits(6*half)
    for name,settings in (("first",{}),("balanced",{"relative_masks":corners}),
                          ("planted",{"plant_votes":True})):
        rows = switched_corners(typed,errors,switch,rng,**settings)
        model = MajorityParityRepair(rows)
        yield name,model,model.literal_vote(rng)


def registered():
    native = visits = 0
    for name,model,vote in sources():
        colors = color_classes(model)
        masks = [sum(1<<i for i in shore) for shore in colors]
        records = []
        best_report = None
        for fixed in range(3):
            for complement in (0,1):
                residual = VoteResidual(model,colors,fixed,vote^(-complement))
                witness = residual.exact_solution()
                assert (witness is not None) == (name == "planted")
                if witness is not None:
                    high = low = model.ordinary_loss(witness)
                    assert high == 0
                elif name == "first":
                    high,witness = min((model.ordinary_loss(vote^m),vote^m)
                                       for j,m in enumerate(masks) if (j==fixed) == bool(complement))
                    finder = residual.disjoint_contradictions if complement else residual.paired_contradictions
                    low = check_contradictions(residual.rows, finder(witness,Random(189)))
                    assert low == high
                else:
                    choices = []
                    for order in (residual.rows,[r[::-1] for r in residual.rows]):
                        dispatched, mean = round_shore(order)
                        word = residual.lift(sum(b<<(i-1) for i,b in dispatched.items()))
                        value = model.ordinary_loss(word)
                        assert value <= mean
                        choices.append((value,word))
                    high,witness = min(choices)
                    cert = residual.disjoint_contradictions(witness,Random(1019))
                    low = check_contradictions(residual.rows,cert)
                    assert low >= 400
                assert residual.lift(witness) == witness
                assert low <= high == literal_loss(model.rows,witness) < 1608
                observed = []
                if name != "planted":
                    for run in range(3):
                        path = residual.visits(1024,Random(413+17*run+3*fixed+complement))
                        best = model.size
                        for word,count in path:
                            assert count == model.ordinary_loss(word)
                            best = min(best,count)
                            visits += 1
                        observed.append(best)
                    assert all((v < 1608) == (name == "first") for v in observed)
                records.append((len(residual.rows),low,high,observed))
                if best_report is None or high < best_report[0]:
                    best_report = high,witness
        if name == "first":
            assert [h for _,_,h,_ in records] == [17,27,23,17,17,23]
        for decorated in (False,True):
            native += realize_source_word(model.rows,best_report[1],decorated)
        print(name,"(residual size, lower, upper, walk minima)",records,flush=True)
    return visits,native


if __name__ == "__main__":
    print("complete small scores and directed uniform transitions",*small_controls(),flush=True)
    print("original trajectory scores and printed clauses",*registered())
