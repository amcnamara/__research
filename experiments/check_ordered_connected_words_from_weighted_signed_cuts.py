"""Replay candidate selection on the original numbers, a changed signing and the fallback."""

from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from connected_five_clause_folded_sat_fixture import numbered_rows, path_inventory
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import balanced_fallback
from gaussian_witnesses_on_signed_ordinary_triples import loss
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_source
from ordered_connected_words_from_weighted_signed_cuts import block_lengths, verified_ordered_cut_pair


def split_clone(raw):
    names = sorted({abs(v) for row in raw for v in row[1:]})
    first, twin = names[0], names[-1]+1
    rows = []
    for i, (p, a, b) in enumerate(raw):
        if (i//30) % 4 >= 2:
            a = (twin if a > 0 else -twin) if abs(a) == first else a
            b = (twin if b > 0 else -twin) if abs(b) == first else b
        rows.append((p+(1 if p > 0 else -1), a, b))
    seen = []
    for length, quotient in full_block_quotients(record_source(rows), (2, 4)):
        coords = quotient.coordinates
        seen.append((length, coords[first][0] == coords[twin][0],
                     len({coords[v][0] for v in names + [twin]})))
    assert seen == [(2, False, 136), (4, True, 135)]
    return rows, seen


def replay(raw, flips, options):
    result = []
    for decorated in (False, True):
        _, _, blocks = print_native(raw, decorated)
        printed = [row for block in blocks for row in block]
        Random(2607).shuffle(printed)
        for switch in flips:
            displayed = [tuple(-v if abs(v) in switch else v for v in row) for row in printed]
            for full in options:
                pair = verified_ordered_cut_pair(displayed, use_all_banks=full)
                assert pair.costs == tuple(loss(displayed, w) for w in pair.words)
                assert all(len(w) == len({abs(v) for row in displayed for v in row}) for w in pair.words)
                result.append((len(displayed), len(switch), full, pair.method, pair.costs))
    return result


def main():
    for n in range(1, 2049):
        lengths = block_lengths(n)
        assert sorted(lengths) == [d for d in range(1, n+1) if n % d == 0]
        assert n % 2 or lengths[0] == 2
    raw = numbered_rows(path_inventory(2, 3, seed=7411), 4)
    rng = Random(7413)
    switched = {v for v in sorted({abs(x) for row in raw for x in row[1:]}) if rng.getrandbits(1)}
    assert len(switched) == 66
    original = replay(raw, (set(), switched), (False, True))
    assert [x[-1] for x in original] == [(52, 52), (0, 0), (140, 140), (0, 0)]*2
    doubled, labels = split_clone(raw)
    recovered = replay(doubled, (set(),), (True,))
    assert all(max(x[-1]) < 135 for x in recovered)
    fallback = replay(tuple(balanced_fallback(60)), (set(),), (True,))
    assert all(method == "constant exterior" and costs == (0, 0) for _,_,_,method,costs in fallback)
    print("Divisor menus and different valid quotient hypotheses", 2048, labels)
    print("One input per signed frame, exact physical outputs", original)
    print("Hidden clone split and fixed fallback", recovered, fallback)


if __name__ == "__main__":
    main()
