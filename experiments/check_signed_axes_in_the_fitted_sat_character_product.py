"""Check the last signed-axis lookup against hidden old coordinates and arbitrary saved phases."""

from collections import Counter
from itertools import product
from random import Random

from check_original_sat_bits_in_repeated_bank_signatures import repeated_tables
from check_punctured_endpoint_counts_on_signed_sat_prints import majority_rules
from odd_right_characters_from_recovered_signed_sat_domains import recovered_odd_exterior
from odd_right_labels_for_conditioned_folded_sat_queries import SharedRightCharacters, project
from recovering_original_clauses_from_repeated_query_evaluations import OriginalClauses, recover_original


def check_two_recovered_copies():
    n, relations, union, meaning, tables = repeated_tables(majority_rules(3, True))
    old = recover_original(relations, union)
    hidden_to_named = {}
    center = {}
    for q, lit in old.bank_literals.items():
        hidden, flip = meaning[q]
        assert hidden_to_named.setdefault(hidden, abs(lit)) == abs(lit)
        assert center.setdefault(abs(lit), flip ^ (lit < 0)) == flip ^ (lit < 0)
    assert len(center) == len(hidden_to_named) == 2*n
    rng = Random(610376)
    expected, sizes = {}, Counter()
    for i, ((_, words), (selection, lookup)) in enumerate(zip(relations, tables, strict=True)):
        # The literal old center is zero in this private reference frame.
        axes = [sorted(range(3), key=lambda k: hidden_to_named[j*n+scope[k]])
                for j, (scope, _) in enumerate(selection)]
        bad = [0 in holes for _, holes in selection]
        deltas = ((0,), (1, 2, 3), range(1, 8))[sum(bad)]
        support = []
        for delta in deltas:
            point = 0
            for j, order in enumerate(axes):
                if bad[j]:
                    point |= sum(((delta >> k) & 1) << (3*j+axis) for k, axis in enumerate(order))
            support.append(point)
        sizes[len(support)] += 1
        phase = [rng.randrange(2) for _ in range(64)]
        masks = [(rng.getrandbits(64), rng.randrange(2)) for _ in range(14)]
        domain = sum(1 << (a+8*b) for key in words for a, b in [lookup[key]])
        assert len({min(mask & domain, (~mask) & domain) for mask, _ in masks}) == len(masks)
        for key in words:
            a, b = lookup[key]
            y = a + 8*b
            words[key] = {100*i+j+1: ((mask >> y) & 1) ^ sign ^ phase[y]
                          for j, (mask, sign) in enumerate(masks)}
        for j, (mask, sign) in enumerate(masks):
            expected[100*i+j+1] = sign ^ (sum(((mask >> y) & 1) ^ phase[y] for y in support) % 2)
    result = recovered_odd_exterior(old, relations, center, repetitions=2)
    assert result == expected and set(sizes) == {1, 3, 7}
    return len(old.clauses), len(relations), sum(len(w) for _, w in relations), len(result), dict(sizes)


def check_four_copy_lookup():
    rng = Random(581773)
    scopes = tuple(tuple(range(3*i+1, 3*i+4)) for i in range(4))
    columns = list(range(15))
    rng.shuffle(columns)
    axes = [(columns[i], -v if rng.randrange(2) else v)
            for i, v in enumerate(v for scope in scopes for v in scope)]
    old = OriginalClauses(scopes, {}, [axes[::-1]])
    indices = tuple(410+j for j in range(15))
    masks = [rng.getrandbits(4096) for _ in range(18)]
    signs = [rng.randrange(2) for _ in masks]
    phases = [rng.randrange(2) for _ in range(4096)]
    words = {}
    for values in product(range(1, 8), repeat=4):
        y = sum(v << (3*i) for i, v in enumerate(values))
        arm = [0]*15
        for k, lit in axes:
            arm[k] = ((y >> (abs(lit)-1)) & 1) ^ (lit < 0)
        for j in range(12, 15):
            arm[columns[j]] = ((y >> (j-12)) & (y >> (j-9))) & 1
        words[tuple(arm)] = {17*i+5: ((mask >> y) & 1) ^ signs[i] ^ phases[y]
                             for i, mask in enumerate(masks)}
    relations = [(indices, words)]
    assert len(words) == 7**4
    sizes = []
    for lost in range(5):
        center = {v: int(i >= lost and j == 0) for i, scope in enumerate(scopes) for j, v in enumerate(scope)}
        model = SharedRightCharacters(scopes, center)
        points = model.right_labels(scopes)
        sizes.append(len(points))
        target = sum(center[v] << (v-1) for scope in scopes for v in scope)
        for choices in product(range(3), repeat=4):
            fibers = Counter(project(y, choices) for y in points)
            assert {v for v, multiplicity in fibers.items() if multiplicity % 2} == {project(target, choices)}
        direct = {17*i+5: signs[i] ^ (sum(((mask >> y) & 1) ^ phases[y] for y in points) % 2)
                  for i, mask in enumerate(masks)}
        assert recovered_odd_exterior(old, relations, center, repetitions=4) == direct
    assert sizes == [1, 3, 7, 19, 49]
    for wrong, length, message in ((relations, 3, "wrong disjoint repetition size"),
                                    ([(indices, dict(list(words.items())[1:]))], 4, "full common evaluation product")):
        try:
            recovered_odd_exterior(old, wrong, center, repetitions=length)
        except ValueError as err:
            assert message in str(err)
        else:
            raise AssertionError("an invalid table passed the signed lookup")
    duplicated = OriginalClauses(scopes, {}, old.local_axes*2)
    try:
        recovered_odd_exterior(duplicated, relations*2, center, repetitions=4)
    except ValueError as err:
        assert "share a recorded site" in str(err)
    else:
        raise AssertionError("overlapping right names were accepted")
    return len(words), sizes, 5*3**4


if __name__ == "__main__":
    print("inverted two-copy axes, saved words, sites and support sizes", check_two_recovered_copies())
    print("four-copy symbolic table, support sizes and checked projections", check_four_copy_lookup())
