"""Read both complete numbered formats and compare three full words across two disjoint YES menus."""

from hashlib import sha256
from itertools import combinations

from blind_hall_coverage_on_a_fixed_square_support import easy_word, encode
from check_blind_coverage_on_length_only_square_hosts import YES, native_rank_and_word
from check_input_reads_for_blind_square_hall_completions import rotated
from disjoint_switches_for_almost_regular_half_clique import addressed_permission
from packed_words_on_fixed_half_clique_permissions import packed_native_word
from reading_permissions_for_blind_square_hall_completions import selector


def denied_edges(n, vertices, mask):
    return {(i, j) for i, j in combinations(range(vertices), 2)
            if j >= 2*n or (i < n <= j and mask >> (n*i+j-n) & 1)}


def price_tail(vertices, forbidden, word):
    results = 0
    restored = set()
    for index, pair in enumerate(combinations(range(vertices), 2)):
        _, rows, _ = addressed_permission(vertices, index, pair not in forbidden, False)
        if rows[-1][1] > 0:
            restored.add(pair)
        for clause in rows:
            results += not any(word[abs(v)] ^ int(v < 0) for v in clause)
    assert restored == forbidden
    return results


def physical(vertices):
    formulas = (YES, (rotated(YES[0], 1), *YES[1:]))
    reports = [tuple(next(i for i, v in enumerate(row) if v in (0, 4)) for row in old)
               for old in formulas]
    n = 33
    a, b = [encode(old)[1] for old in formulas]
    (ga, wa), (gb, wb) = [selector(r) for r in reports]
    boards = (a, b, a | ga, b | ga, a | gb, b | gb)
    assert [native_rank_and_word(n, x)[0] for x in boards] == [32, 32, 32, 33, 33, 32]
    forbidden = [denied_edges(n, vertices, x) for x in boards]
    assert len(forbidden[0] ^ forbidden[1]) == 12
    for name in (easy_word(4), wa, wb):
        selected = [i for i in range(2*n) if name >> i & 1]
        word, total, expected = packed_native_word(vertices, selected, forbidden[0], target=n+1)
        second, total2, expected2 = packed_native_word(vertices, selected, forbidden[1], target=n+1)
        assert total2 == total and word.sites == second.sites
        assert word.first == second.first and word.reps == second.reps
        scores = [price_tail(vertices, no, word) for no in forbidden]
        assert scores[:2] == [expected, expected2]
        assert scores == [sum(i in selected and j in selected for i, j in no) for no in forbidden]
        if name == easy_word(4):
            assert scores == [0, 0, 4, 4, 4, 4]
        elif name == wa:
            assert scores[2] == 0 and scores[3] > 0
        else:
            assert scores[5] == 0 and scores[4] > 0
        digest = sha256(word.first + word.reps).hexdigest()[:16]
        print("host sites, complete names, original clauses, selected word, score vector, packed digest",
              vertices, word.sites, total, name, scores, digest, flush=True)
    return 6*total


if __name__ == "__main__":
    print("complete grouped evaluations on the two original signs",
          sum(physical(vertices) for vertices in (67, 68)))
