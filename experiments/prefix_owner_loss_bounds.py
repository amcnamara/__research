"""Check weighted clause-ownership bounds after signed, parity-consistent prefix choices."""

from collections import Counter
from itertools import combinations
from random import Random

from selecting_opposite_pairs_by_clause_matching import compile_section
from signed_quotient_nae_lookahead import literal_columns, simplify, substitute, substitution


def check_fixture(rows, heads, weights, n, counts):
    """Visit every feasible sequence in the given row order, including redundant choices."""
    assert len(set(heads)) == len(rows)
    assert all(len({lit // 2 for lit in row}) == 3 and head in [lit // 2 for lit in row]
               for head, row in zip(heads, rows))
    all_words, columns = literal_columns(n)
    failed_masks = []
    for a, b, c in rows:
        failed_masks.append(all_words ^ ((columns[a] ^ columns[b]) | (columns[b] ^ columns[c])))
    word_losses = [sum(w for w, mask in zip(weights, failed_masks) if mask >> x & 1)
                   for x in range(1 << n)]

    def visit(depth, state, feasible, exceptions):
        later_heads = [state[head] // 2 for head in heads[depth:]]
        collisions = len(later_heads) - len(set(later_heads))
        assert collisions <= exceptions
        counts["prefixes"] += 1
        counts["with_collisions"] += collisions > 0

        residual = {}
        owner_choice = {}
        fixed_loss = 0
        for i in range(depth, len(rows)):
            row = simplify(state[lit // 2] ^ (lit & 1) for lit in rows[i])
            if row is None:
                continue
            if len(row) == 1:
                fixed_loss += weights[i]
                counts["constant_rows"] += 1
                continue
            residual[i] = tuple((lit // 2, (-1)**(lit & 1)) for lit in row)
            owner = state[heads[i]] // 2
            assert owner in dict(residual[i])
            if owner not in owner_choice or weights[i] > weights[owner_choice[owner]]:
                owner_choice[owner] = i

        kept = sorted(owner_choice.values())
        omitted = residual.keys() - set(kept)
        assert len(omitted) <= collisions
        omitted_weight = sum(weights[i] for i in omitted)
        sizes = {len(residual[i]) for i in kept}
        counts["mixed_widths"] += sizes == {2, 3}
        kept_rows = [residual[i] for i in kept]
        kept_weights = [weights[i] for i in kept]
        core, _, failed, _, solution = compile_section(kept_rows, kept_weights, n)
        assert not core
        # Give every independent root of the compiled signed-copy section spin +1.
        root_spins = [solution[v][1] for v in range(n)]
        lifted = sum((root_spins[lit // 2] * (-1)**(lit & 1) < 0) << v
                     for v, lit in enumerate(state))
        assert feasible >> lifted & 1
        matched_loss = sum(kept_weights[j] for j in failed)
        assert sum(weights[i] for i in kept if failed_masks[i] >> lifted & 1) == matched_loss

        compatible = [x for x in range(1 << n) if feasible >> x & 1]
        best_kept = min(sum(weights[i] for i in kept if failed_masks[i] >> x & 1)
                        for x in compatible)
        target = min(word_losses[x] for x in compatible)
        assert best_kept == matched_loss
        lower = fixed_loss + matched_loss
        upper = lower + omitted_weight
        assert lower <= target <= word_losses[lifted] <= upper
        counts["compatible_words"] += len(compatible)
        counts["positive_matched_loss"] += matched_loss > 0
        counts["tight_omission"] += omitted_weight > 0 and target == upper

        if depth == len(rows):
            return
        for a, b in combinations(rows[depth], 2):
            x, y = (state[l // 2] ^ (l & 1) for l in (a, b))
            subdomain = feasible & (columns[a] ^ columns[b])
            if x == y:
                assert not subdomain
                continue
            assert subdomain
            next_state = state
            if x // 2 != y // 2:
                removed, target_lit = substitution(x, y)
                next_state = tuple(substitute(lit, removed, target_lit) for lit in state)
            exceptional = heads[depth] not in (a // 2, b // 2)
            visit(depth+1, next_state, subdomain, exceptions+exceptional)

    visit(0, tuple(2*v for v in range(n)), all_words, 0)


def main():
    counts = Counter()
    rng = Random(91743)
    fixtures = 0
    for n in (4, 5, 6):
        for _ in range(8):
            heads = list(range(n))
            rng.shuffle(heads)
            rows = []
            for head in heads:
                other = rng.sample([v for v in range(n) if v != head], 2)
                rows.append(tuple(2*v + rng.randrange(2) for v in (head, *other)))
            check_fixture(rows, heads, [rng.randrange(7) for _ in rows], n, counts)
            fixtures += 1

    # On the unsigned Fano plane a closed directed component must pay for a row.
    fano = [tuple(2*((v+d) % 7) for d in (0, 1, 3)) for v in range(7)]
    check_fixture(fano, list(range(7)), [2, 7, 1, 8, 2, 8, 4], 7, counts)
    fixtures += 1
    for metric in ("with_collisions", "constant_rows", "mixed_widths",
                   "positive_matched_loss", "tight_omission"):
        assert counts[metric] > 0, metric
    print(f"{fixtures} weighted signed fixtures, {counts['prefixes']:,} feasible prefixes, "
          f"{counts['compatible_words']:,} prefix-compatible words.")
    print(f"{counts['with_collisions']:,} prefixes with owner collisions, "
          f"{counts['constant_rows']:,} constant rows and {counts['mixed_widths']:,} mixed-width systems.")
    print(f"{counts['positive_matched_loss']:,} positive matched optima and "
          f"{counts['tight_omission']:,} optima attaining a positive omission bound.")


if __name__ == "__main__":
    main()
