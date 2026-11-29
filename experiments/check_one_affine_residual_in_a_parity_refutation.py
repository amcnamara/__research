"""Check all promised finite costs, actual affine transitions, and the physical witnesses."""

from collections import Counter
from itertools import combinations
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from conditional_implication_moments import solve_gf2
from fourier_moments_on_canonical_xor_trees import fwht
from one_affine_residual_in_a_parity_refutation import parity, parse_checks, solve_or_compile, verify_proof
from zero_loss_moments_on_the_printed_five_row_source import lift_word, petersen_blocks, signed_blocks


def prism(circumference):
    m = circumference
    return [(1+(i-1) % m, 1+i, 2*m+1+i) for i in range(m)]+[
        (m+1+(i-1) % m, m+1+i, 2*m+1+i) for i in range(m)]


def run_word(states, rows, word):
    visits = 0
    i = 0
    while True:
        s = states[i]
        assert s.cube.accepts(word) and parity(word, s.equation[0]) == s.equation[1]
        visits += 1
        if s.query is None:
            assert s.failed_row is not None and loss(literal_masks([rows[s.failed_row]]), word) == 1
            return visits
        i = s.successors[(word >> s.query) & 1]


def long_dependencies():
    stats = Counter()
    for m in (3, 4, 8, 16, 32, 128):
        rows = signed_blocks(prism(m), [-1]+[1]*(2*m-1))
        no, dep, states = solve_or_compile(rows)
        assert no is None and len(dep) == 2*m and len(states) == 11*len(dep)+1
        assert states[11*m].equation[0].bit_count() == m
        stats["affine containment and leaf tests"] += verify_proof(rows, states)
        stats["named-query states including leaves"] += len(states)
        yes_rows = signed_blocks(prism(m), [1]*(2*m))
        yes, _, proof = solve_or_compile(yes_rows)
        assert not proof and yes is not None and loss(literal_masks(yes_rows), yes) == 0
        if m <= 4:
            for x in range(1 << (3*m)):
                stats["literal visited states"] += run_word(states, rows, x)
    return stats


def promised_join():
    # Share site one of a 32-vertex prism with a dense 16-site gap source.
    rng = Random(214)
    dense = list(combinations(range(1, 17), 3))
    signs = [(-1)**rng.getrandbits(1) for _ in dense]
    scores = [0]*(1 << 16)
    for scope, sign in zip(dense, signs):
        scores[sum(1 << (v-1) for v in scope)] = sign
    correlations = fwht(scores)
    costs = [(len(dense)-x)//2 for x in correlations]
    parts = [[i for i in range(shared, 1 << 16, 2)] for shared in (0, 1)]
    best = [min(part, key=costs.__getitem__) for part in parts]
    assert [costs[x] for x in best] == [231, 231]
    outer = [tuple(1 if j == 1 else j+15 for j in scope) for scope in prism(16)]
    outer_signs = [-1]+[1]*31
    rows = signed_blocks(outer+dense, outer_signs+signs)
    masks = literal_masks(rows)
    answer, dep, states = solve_or_compile(rows)
    assert answer is None and len(dep) == 32 and states[11*16].equation[0].bit_count() == 16
    tests = verify_proof(rows, states)
    # Odd charge costs at least one parity. Drop a chosen vertex and show it can absorb that defect.
    outer_equations = [(sum(1 << (j-1) for j in scope), int(sign < 0))
                       for scope, sign in zip(outer, outer_signs)]
    extensions = []
    for shared, x in enumerate(best):
        for dropped in range(len(outer)):
            eqs = [eq for i, eq in enumerate(outer_equations) if i != dropped]
            extension = solve_gf2([*eqs, (1, shared)])
            word = extension | x
            assert loss(masks, word) == 232
            if dropped == 0:
                extensions.append(word)
    assert len(rows) == 2368 and 3*len(rows)//32 == 222 < 232
    physical = 0
    for decorated in (False, True):
        _, _, groups = print_native(rows, decorated)
        native = literal_masks([r for group in groups for r in group])
        for x in extensions:
            for anchor in range(2):
                full = lift_word(rows, x, decorated, anchor, False)
                assert loss(native, full) == 232
                physical += len(native)
    return dict(raw_sites=63, ordinary_rows=len(rows), all_dense_words=len(costs),
                exact_cost=232, promised_cutoff=222, pinned_prism_completions=64,
                physical_rows=physical, affine_tests=tests, proof_states=len(states))


def shuffled_recognition():
    rng = Random(319)
    stats = Counter()
    scopes = petersen_blocks()
    for i in range(56):
        charges = [rng.randrange(2) for _ in scopes]
        rows = signed_blocks(scopes, [(-1)**b for b in charges])
        shuffled = [tuple(rng.sample(r, 3)) for r in rows]
        rng.shuffle(shuffled)
        answer, dep, states = solve_or_compile(shuffled)
        if sum(charges) % 2:
            assert answer is None and len(dep) == 10
            stats["shuffled proof tests"] += verify_proof(shuffled, states)
            for _ in range(32):
                stats["independent query paths"] += 1
                run_word(states, shuffled, rng.randrange(1 << 15))
        else:
            assert answer is not None and not states
            assert loss(literal_masks(shuffled), answer) == 0
            stats["input-only positive native source words"] += 1
        for bad in (shuffled[:-1], shuffled+[shuffled[0]]):
            try:
                parse_checks(bad)
            except ValueError:
                stats["invalid reprint rejections"] += 1
            else:
                raise AssertionError("malformed reprint accepted")
    return stats


if __name__ == "__main__":
    print("One live prefix parity using only named-bit questions", long_dependencies(), flush=True)
    print("Connected ordinary gap with exact optimum at both prints", promised_join(), flush=True)
    print("Recognition after row and port permutations", shuffled_recognition(), flush=True)
