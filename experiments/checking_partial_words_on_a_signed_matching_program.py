"""Check the marked-site lemma, including queries on the majority sites."""

from itertools import product
from random import Random

from checking_matching_requests_without_the_construction_labels import shuffle
from lifting_arbitrary_partial_words_on_a_programmed_strip import Restrictions
from programming_a_single_ternary_strip_by_matching_requests import encode, pad
from recovering_the_clause_matrix_of_a_single_ternary_strip import recover


def trials(seed):
    C, J, _ = encode(3, [1, -1], [{0, 2}, {0, 2}], seed)
    D, _ = shuffle(pad(C, J), seed)
    R = recover(D)
    M = [z for z in product(range(2), repeat=3) if z[0] != z[2]]
    normal = [R.lift(bits) for bits in M]
    rng = Random(1854 + seed)
    hits = lost = changed = multi = 0
    for i in range(36):
        I = rng.sample(list(normal[0]), 1 + i % 7)
        T = {j: (normal[0][j] if i % 3 == 1 else rng.randrange(2)) for j in I}
        Q = Restrictions(R, T)
        used = {}
        for bits in M:
            Y = Q.lift(bits)
            flag = tuple(bits[j] for j in Q.touched)
            assert used.setdefault(flag, bool(Y)) == bool(Y)
        assert len(Q.touched) <= 3
        multi += int(len(used) < len(M))

        def complete(p):
            return next((z for z in M if all(z[j] == v for j, v in p.items())), False)

        out = Q.answer(complete)
        assert out is not None and bool(out) == any(used.values())
        standard = any(T.items() <= W.items() for W in normal)
        assert out or not standard
        changed += int(bool(out) and not standard)
        hits += bool(out)
        lost += out is False
    assert multi and changed
    print("unmarked", seed, len(D), hits, lost, changed, multi, flush=True)


if __name__ == "__main__":
    for seed in (37, 38):
        trials(seed)
