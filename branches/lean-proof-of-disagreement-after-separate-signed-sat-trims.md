# Disagreement after separate trims of the two signed SAT banks

At a fixed left question, let \(c_i\) bound the surviving mass of each sign in tile \(i\). Write \(s=\sum_i c_i\). The two signs may keep different masses \(a_i,b_i\) in that tile, with the same total \(k=\sum_i a_i=\sum_i b_i\). For arbitrary nonnegative real masses on a finite tile set, the independent ordered-pair counts satisfy
\[
 \frac{\sum_{i\ne j}a_i b_j}{k}
 \;\le\;
 \frac{\sum_{i\ne j}c_i c_j}{s}.
\]
Both quotients have value zero when their denominator is zero. The products retain the multiplicity of each ordered pair. The result applies after every coordinate has been aggregated by tile, even when one sign has lost an entire tile. Lean declarations `ordered_pairs`, `disagreement_le` and `off_diagonal_le` prove the counting identity and inequality in namespace `SeparatelyTrimmedSignedBanks`. [Lean source](../lean/SeparatelyTrimmedSignedBanks.lean) · [Signed-bank application](signed-bank-disagreement-on-the-two-permutation-sat-source.md)

## The one-tile comparison

Put \(a,b,c\) for the masses in one tile and \(k-a,k-b,s-c\) for the complementary masses. Exchanging the tile with its complement and interchanging signs lets us take \(2c\le s\) and \(a\le b\). The ordered disagreement across this cut has numerator \(D=a(k-b)+(k-a)b\). If \(2b\le k\), then \(2b(k-b)-D=(b-a)(k-2b)\ge0\). The required comparison follows from the exact identity
\[
 k c(s-c)-s b(k-b)
 =bc[(s-c)-(k-b)]+(k-b)(s-c)(c-b)\ge0 .
\]
Each summand uses a coordinatewise bound on a retained mass. If \(2b\ge k\), then \(D=kb+a(k-2b)\le kc\), and \(skc\le2kc(s-c)\). Thus \(sD\le2kc(s-c)\) in both cases. Summing over all tiles counts each ordered mismatch twice. The resulting division-free inequality also covers empty banks. The Lean proof uses these sign comparisons directly. [Binary and finite-sum proofs](../lean/SeparatelyTrimmedSignedBanks.lean)

The two-tile example \(c=(1,1),a=(1,0),b=(0,1)\) has price one both before and after trimming. Conditional disagreement rises from \(1/2\) to \(1\). For five distinct indexed incidence records and a changed subset of size \(b\), the number of ordered pairs of distinct positions touching a change is exactly \(25-(5-b)^2-b\le8b\). The first subtraction removes pairs of unchanged records and the second removes the changed diagonal. Lean checks the literal set identity for all 32 subsets, including the empty and full subsets. [Sharp example and five-record declarations](../lean/SeparatelyTrimmedSignedBanks.lean)

## Applying the count on a complete numbered print

The receiver uses the inequality separately at each left question with its actual surviving mass. Each of the 225 ordered primary comparisons draws from the two signed banks with the product multiplicity. The established source argument supplies their common envelope before normalization. It also handles clone placement, omission links, and the separate rounding losses. The old graph partition, candidate replication-length list, independent completion of both physical words, and final literal-clause verification are additional inputs to the two native coverage theorems. The formal result covers the finite mass comparison and five-record charge on which those theorems depend. [Quartet reader and original geometry](signed-bank-disagreement-on-the-two-permutation-sat-source.md) · [Pair-block reader and actual word selection](reading-signed-sat-quartets-on-two-exterior-pair-blocks.md)

## Reproducing the formal check

Use Lean 4.19.0 and a built mathlib checkout at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. From a clean Git archive set `proof_root` to the archive's absolute path. Run the following commands in the Lake project containing the pinned mathlib dependency, with an empty output directory.

```sh
build_dir=$(mktemp -d)
lake env lean --trust=0 -DwarningAsError=true --root="$proof_root/lean" \
  -o "$build_dir/SeparatelyTrimmedSignedBanks.olean" \
  "$proof_root/lean/SeparatelyTrimmedSignedBanks.lean"
```

The nine `#print axioms` reports name `propext`, `Classical.choice` and `Quot.sound` for `binary_cut`, `cleared`, `disagreement_le`, `ordered_pairs`, `off_diagonal_le`, `opposite_singletons`, `five_pair_count` and `exposed_pairs_le`. The arithmetic bound `five_incidence_bound` reports `propext` alone. The finite subset check uses kernel reduction. [Formal declarations and reports](../lean/SeparatelyTrimmedSignedBanks.lean)
