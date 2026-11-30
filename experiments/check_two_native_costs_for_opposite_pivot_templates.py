"""Exact complementary costs on the finite exchanged packets and a switched pivot frame."""

from collections import Counter
from itertools import product
from random import Random

from check_opposite_pivot_words_on_balanced_pooled_stars import balanced_walsh_rows, raw_checks
from check_rational_partition_on_a_new_numbered_sat_packet import shuffled_print
from check_unconditioned_three_occurrence_native_sources import literal_score
from connected_five_clause_folded_sat_fixture import numbered_rows, path_inventory
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from nonlocal_five_clause_exchanges_on_a_stub_expander import exchange_inventory, exchanged_source
from opposite_pivot_words_from_two_shared_exterior_sites import opposite_component_pair, opposite_roster_pair
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift


def exchange_replays():
    result = []
    old = exchanged_source(1, 64, old_gauge=301)
    for selected, weight in (((0,1),3), ((0,1,4,5),1), (range(8),1)):
        rows = numbered_rows(exchange_inventory(old, subset=selected, heavy=weight), 4)
        for dec in (False, True):
            printed = shuffled_print(rows, dec)
            exact_zero = opposite_roster_pair(printed)
            assert exact_zero.perfect_status == "infeasible roster"
            pair = opposite_component_pair(printed)
            raw_checks(printed, pair.words, pair.costs)
            assert pair.costs == (0, 4) and max(pair.sizes) == 4 and max(pair.widths) == 2
            result.append((len(rows)//30, len(printed), Counter(pair.sizes), pair.costs))
    return result


def double_pivot_template():
    base = balanced_walsh_rows([(1,2)], 6127)
    first = 1 + max(abs(v) for row in base for v in row[1:])
    rows = []
    for j in range(len(base)//30):
        for phase in (0, 1):
            pivot = first + 2*j + phase
            for p, a, b in base[30*j:30*j+30]:
                rows.append((-pivot if (p < 0) ^ phase else pivot, a, b))
    result = []
    for dec in (False, True):
        printed = shuffled_print(rows, dec)
        physical = opposite_component_pair(printed, include_quotients=False)
        recovered = opposite_component_pair(printed)
        for trial in (physical, recovered):
            raw_checks(printed, trial.words, trial.costs)
        assert physical.costs == (480,480) and recovered.costs == (0,0)
        assert (recovered.block_length, recovered.pivot_template) == (2, "quotient constant")
        result.append((len(printed), physical.costs, recovered.costs, recovered.block_length))
    return result


def multiple_clones():
    base = tuple(f for f,t in path_inventory(2,3,seed=7411,opposed=True) for _ in range(t))
    lifted = SocketLift(base, 32, 64, Random(2607), by_sign=True)
    rows = ordinary_rows(tuple(lifted.materialize()))
    result = []
    for dec in (False, True):
        printed = shuffled_print(rows, dec)
        assert opposite_component_pair(printed, include_quotients=False) is None
        trial = opposite_component_pair(printed)
        assert (trial.block_length, trial.pivot_template, trial.costs) == (32, "physical constant", (384,320))
        assert max(trial.sizes) == 4 and max(trial.widths) == 17
        raw_checks(printed, trial.words, trial.costs)
        result.append((len(printed), trial.block_length, trial.pivot_template, trial.costs,
                       max(trial.sizes), max(trial.widths)))
    return result


def two_cost_tradeoff():
    # When x is zero the first/second costs are 0/5. When x is one they are 3/3.
    table = ([(0,-1,s*2) for s in (1,-1)]*3 +
             [(1,s*3,t*4) for s,t in product((1,-1), repeat=2)]*3 +
             [(1,1,s*2) for s in (1,-1)]*2)
    pads = [(5+2*j,-(6+2*j)) for j in range(29)]
    frames = []
    for bank, a, b in table:
        pairs = pads.copy()
        pairs.insert(15*bank, ((-a,-b) if bank else (a,b)))
        frames.append(tuple(v for pair in pairs for v in pair))
    rows = ordinary_rows(list(enumerate(frames)))
    costs = set()
    for values in product((0,1), repeat=4):
        exterior = dict.fromkeys({abs(v) for row in rows for v in row[1:]}, 0)
        exterior.update(zip((1,2,3,4),values))
        first = exterior | {abs(p): 0 for p,_,_ in rows}
        costs.add(tuple(literal_score(rows, {v: b ^ flip for v,b in first.items()}) for flip in (0,1)))
    assert costs == {(0,5), (3,3)}
    for dec in (False,True):
        printed = shuffled_print(rows,dec)
        trial = opposite_component_pair(printed,include_quotients=False)
        raw_checks(printed,trial.words,trial.costs)
        assert trial.costs == (3,3) and trial.widths[-1] == 2
    return sorted(costs)


if __name__ == "__main__":
    print("Minimum sum and minimum worse physical loss", two_cost_tradeoff(), flush=True)
    print("Two opposite costs on all six prior exchanged prints", exchange_replays(), flush=True)
    print("Mandatory chart change at the 128-pivot cutoff", double_pivot_template(), flush=True)
    print("Two complete multiclone physical replays", multiple_clones(), flush=True)
