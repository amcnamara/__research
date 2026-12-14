"""Find a genuine origin under the enlarged family and the window promise."""
from itertools import combinations

from ordering_old_bits_of_the_affinely_mixed_cubic_relation import (
    change, ordered, orders, trace, windows,
)
from origins_of_a_mixed_activation_map import origin_test
from recovering_the_activated_cubic_system_from_one_hidden_map import Span


def interval_origin(R, width):
    c = R.chart
    relation = R.equations()
    if not Span(relation[1]).residue(1):
        return "NO", None
    for order in orders(ordered(c)):
        inverse, rows = change(c, relation, order)
        pieces = windows(c.n, relation[0], rows, width)
        if pieces is None:
            continue
        t = trace(relation[0], pieces, width)
        if t is None:
            return "NO", None
        return "YES", R.full_origin(inverse.solve(t))
    return "OPEN", None


if __name__ == "__main__":
    from check_the_affine_origin_on_a_guarded_activation_map import (
        certify_origin, writer,
    )
    from check_hidden_interval_activations_without_linear_pruning import growth
    from ordering_old_bits_of_the_affinely_mixed_cubic_relation import interval

    for n in range(4, 8):
        for yes in (False, True):
            active, goal = growth(n, yes)
            targets = [set(), {i for i in active if i % 8 == 0}]
            for trial, target in enumerate(targets):
                N, names, rows = writer(n, active, targets[1] ^ target, 473)
                R = origin_test(N, rows)
                result, x = interval_origin(R, 4)
                want = bool(trial) or yes
                witness = interval(R.chart, 4).answer
                assert result == ("YES" if want else "NO")
                assert witness == ("YES" if yes else "NO")
                if x is not None:
                    assert R.is_origin(x)
                    old, ones = certify_origin(R, names, active, R.chart.project(x))
                    assert ones == len(target)
                    if not trial:
                        assert old == goal
                print("windows", n, trial, "physical", witness,
                      "origin", result, "syndrome", R.syndrome)
    # One inconsistent constant on an exact affine dependence.
    N, names, rows = writer(4, {0, 4, 8, 12}, {8}, 173)
    R = origin_test(N, rows)
    assert len(R.chart.affine) == 4
    assert len(Span(R.chart.cubics()[1]).basis) == 3
    assert not Span(R.equations()[1]).residue(1)
    assert interval_origin(R, 1) == ("NO", None)
    print("anchored 3 shifted 4 impossible")
    slot = list(combinations(range(5), 3)).index((0, 2, 4))
    N, _, rows = writer(5, {8*slot}, set(), 491)
    assert interval_origin(origin_test(N, rows), 3) == ("OPEN", None)
    print("long corner OPEN")
