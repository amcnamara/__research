# Interpolating the prescribed cubic tensor from unordered interval sums

**An order with no basis of fixed positions can still determine every affine coefficient of the symmetric tensor.** On a growing family of changed parity bases, the positions in an interval can be permuted freely as far as the recovered check paths are concerned. Their binary sum remains known. This also works with one erased interval per run of final binary forms. It does not assert ambiguity of the entire regular matrix.

## Measurement and verification

Take the [prescribed address with both shores shuffled](reading-the-prescribed-prism-bit-after-permuting-both-shores.md#unknown-wiring-on-a-growing-sat-family). Write $Q=2^m$ for the field order, $n=Q^2$ for the scalar encoder length, $B=n^3$ for the number of dense cells and $L$ for the number of source labels. Each scalar row evaluates a binary coefficient polynomial at a field point and applies a binary mask to the result. The masks at each point are ordered by their integer values. Grant the [path extraction](reading-the-prescribed-prism-bit-after-permuting-both-shores.md#recovering-the-labels), including repeated-site tracing, the [comparison propagation](orienting-disconnected-checks-on-the-shuffled-prism-syndrome.md) at `f9e404ca` and [fixed-position interpolation](../experiments/interpolating_a_prescribed_tensor_at_the_forced_ranks.py) at `7fd0651b`. Use the actual affine solution space, including the mark, throughout.

For a trial orientation take transitive closure. Connect every incomparable pair. Each connected component occupies an interval in every linear extension, with known endpoints. Indeed a label comparable with two incomparable labels must lie on the same side of both. Propagate along paths of incomparabilities to see that distinct components are ordered. This also describes a direct way to find the intervals.

For each label use the common linear part of its $k$ copies and the majority constant as an affine value. Omitted cells are zero on the trial layout. Erase a component if any of its majorities is tied. Unknown relative order in a remaining component $I$ still permits the equation

```math
       \left(\sum_{i\in I} C_i\right) T=\sum_{v\in I} W_v ,
```

where $`C_i`$ is the symmetric restriction of the corresponding row of $`E^{\otimes3}`$ at **position** $i$ and $`W_v`$ is the observed value at **label** $v$. Every sum is binary. In the right side the set of labels is known without assigning them to positions. On the left, repeated permutations of a monomial are added with their actual parity.

This transfers the collapsed system of [Abbasi, Tasissa and Aeron, IEEE Open Journal of Signal Processing 2021, v4 §III-A (8)](https://arxiv.org/pdf/1911.06382v4#page=4), also used to initialize [the v3 follow-up](https://arxiv.org/pdf/2110.14034v3#page=3). Their local permutations act on equal-size blocks of real measurements. Only the permutation-invariant row sum is used here. The field, variable interval sizes, acquisition from the order, full rank and sufficient marked-bit test need separate checks.

Use $`r=\binom{L+2}{3}`$ columns, one per unordered triple with repetition, and $d+1$ right sides for $d$ common free bits and the constant. The additive coefficients can be obtained in $O(BL^3)$ binary operations by visiting ordered triples. On at most $B$ measurements, straightforward simultaneous elimination costs $O(Br(r+d+1))$. Require consistency and rank $r$. Extend the result over all positions and require identically zero omitted values.

Check the [unordered copy deficit](reading-a-protected-syndrome-bit-from-unordered-affine-forms.md#paying-only-for-missing-occurrences) at `9048d468`, including the two constants of every actual cell even if that cell was erased. If $`\Delta\le kB/32`$, every short solution satisfies

```math
    k|E^{\otimes3}T|\le N/8+\Delta\le 21kB/128 .
```

The [ordered projection proof](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md#a-testable-projection-from-the-written-checks) now gives a cube and its necessary pin tables. Reject a pin only by that test on an accepted chart. This justifies using even an incorrect guessed orientation. The reader can decline on uncertified inputs. Use the parent’s polynomial trial list and exact arithmetic. Reversible evaluation of the result and success flag, applying the phase and reversing the computation, implements the corresponding sign on superpositions of certified addresses.

## Full rank from a run with no singletons

Fix two scalar rows and the last field point. In this run of $Q$ final masks use half-open intervals with boundaries

```math
       0,\quad 2,\quad 5,\quad 7,\quad 9,\quad 17,\quad 33,\quad
       \ldots,\quad Q/2+1,\quad Q .
```

Here $`m\ge4`$ and the list after 7 uses $2^i+1$ for $`3\le i\lt m`$. There are $m+1$ intervals. Their lengths are all at least two. The XOR of each aligned group of four integers is zero. At the proper positive boundaries the XORs of the prefixes are therefore

```math
               1,\quad 4,\quad 7,\quad 8,\quad 16,\quad\ldots,\quad Q/2 .
```

They span the $m$ mask bits because $`1\oplus4\oplus7=2`$. The interval masks have total XOR zero, so loss of any one is harmless. At each run the same linear relation holds among the affine encoded measurements. This argument also identifies a failure of arbitrary grouping. Aligned blocks of four have zero mask and aligned pairs always give mask one. The latter is only a one-run rank statement.

Take all runs except the first $Q^4$ positions and the final run. The entire scalar measurements at all first-mode rows other than the first and last are thereby available for rank purposes. Removing two scalar rows leaves $E$ injective by its minimum distance. With the other modes intact the product encoder is injective, also on the symmetric subspace. Thus the aggregated system has rank $r$. The ordinary carried syndromes have strict correct majorities. More generally the same proof works if each retained run loses at most one interval, every used majority is correct and the global deficit still passes.

## A full basis with the required comparisons

Here is a realization inside the growing family. Write $U$ for the dense homogeneous kernel from the prescribed reduction. Use the following sets of positions.

* $G$ is the initial $Q^4$-position strip. Its first scalar row has mask zero, so all its positions vanish on $U$. The first six positions of $G$ form the anchor set $A$.
* $F$ is the final run of $Q$ positions. Use all the intervals above in the middle. A transversal meets each middle interval in at most one position.
* Choose three disjoint bands of $L$ first-mode **field points** apiece, avoiding the first and last field points. This fits because $`Q\ge64L`$. In each band take one transversal consisting in every run of the masks $`1,2,5,8,16,\ldots,Q/2`$. These occupy distinct intervals and span all masks. Restricting $E$ to all rows at $L$ points is injective by root counting. Hence the selected columns in each band span $`U^*`$ when restricted to $U$. A check avoiding that band can be corrected to annihilate $U$ by adding a subset of its transversal, computed by binary elimination.

Put $s$ equal to the maximum interval size. For each of the three bands and each ordered pair of indices $i,j$ from zero to $s-1$, do the following.

1. Include $A$, the last position of $G$, all of $F$ and a private pivot in $G$ outside these positions. Use distinct pivots, leaving another unused position in $G$. This fits since $`3s^2+8\lt Q^4`$.
2. Skip the chosen band. In every other middle interval choose position $i$ or $j$ according to its interval number modulo two, reducing the index modulo the interval length.
3. Correct the check in the skipped band.

Add one check using all of $G,F$ and corrected in one band. These rows are independent. The otherwise unused position of $G$ first isolates the added row and then the private pivots isolate all the others.

They extend to a basis of $`U^\perp`$ made entirely of transversals with at least five anchors each. To see spanning, use the six anchor complements $`A\setminus\{a\}`$, an invertible off-diagonal binary matrix, and add $A$ to each further candidate below. Generate the relations on the first correction transversal by choosing a basis of its restricted columns and expressing each remaining column in it. Every position outside the intervals of that band can be corrected on the first transversal. Each remaining position in those intervals can instead be corrected on the second transversal, whose positions were already expressed via the first. This gives the entire kernel of restriction to $U$. Extend the independent comparison rows greedily from this spanning set. All resulting supports have length at least five. Since the new rows are a basis, the original right side is transported by the same invertible row operation. The regular compiler and its three-ones degree, size, reachability and marked-distance proofs apply unchanged.

Any two paths share at least four anchors, hence a common strict comparison despite the two endpoint ties. All orientations propagate from one path, up to simultaneous reversal. The check containing $G,F$ orders the strips internally except for the extreme pair at each end. Each middle position lies between the last position of $G$ and the first of $F$ in some row. Any prescribed pair of positions in adjacent middle intervals occurs together by skipping a band occupied by neither and choosing the two indices. All these comparisons are strict. Transitivity orders different intervals and no path compares two positions in the same middle interval.

Thus every permutation inside each middle interval survives this path evidence, including intervals of size $Q/2-1$. The only possibly fixed ranks are in $G,F$. In the true direction these provide at most $m$ independent tensor equations. Under reversal the last $Q^4$ positions have one fixed first scalar row and the first $Q$ have zero first row, giving rank at most $L(L+1)/2$. Neither direction supplies a singleton basis. The comparison concerns paths of ordinary checks, excluding the marked output. It allows other decoders to use additional tap, triple or syndrome information.

Even a polynomial list of full graph templates need not cover these prints. Before greedy completion include one more check per middle position outside the three bands, using that position, all anchors and any correction in the first transversal. The earlier unused position and pivots still isolate the comparison checks, then these extra positions isolate the new rows. Each extra row admits at least $`2^{LQ^4m-\dim U}`$ choices since this many transversal coordinates in the exponent are available before subtracting rank. There are $`\Omega(B)`$ such rows and $`\dim U\le L^3`$. Different ordered choices can be recovered from a given support multiset up to ordering the checks and naming the $B$ recovered labels. This loses at most $`(B!)^2`$ since the ordinary support multiset is extracted twice. Both this loss and the polynomial number of printed sizes leave superpolynomially many incidence types.

## Tests and handoff

* [Interval observations](../experiments/interpolating_binary_tensor_rows_from_unordered_intervals.py) and [two printed pins](../experiments/check_an_unordered_interval_read_on_both_prescribed_pins.py), `6e4edeef`. Two supports of lengths 27 and 28 have shared active labels 16, 17, 20, 23, 42, 62, 63. Alternating the remaining positions between the paths within each gap gives $`16\binom{18}{9}\binom{19}{9}=71862693760`$ active extensions in one orientation. At $N=7112528$, $k=104596$ and $t=889066$, the reader returned one at weight 838664 and zero at 786365. The latter flips exactly half of cell 21. Erasing the interval containing it left rank four with deficit 52298. Full-order singleton ranks were zero. Even restricting first to the 48 active labels gave rank two. The restored old ordered reader declined the tie and the restored nonlinear reader passed both. The earlier low-rank decoder is granted on this small kernel.
* [Transversal basis check](../experiments/check_transversal_dual_rows_for_interval_interpolation.py), `338ec911`. On a punctured four-bit tensor with 1,024 cells, 148 independent comparison rows extended to 1,004 checks annihilating all symmetric tensors. The two orientations each had 204 fixed cells and ranks 4 and 19 respectively. Both aggregate ranks were 20. Only the true one was consistent, recovering all 20 affine slots. The script checks every mask erasure through $m=24$ for even $m$. This tests the dense comparison step on a smaller array. The growing printed family is analytical.
* [Lean 4.19](../lean/UnorderedCubicIntervals.lean), `93014d60`. The checked steps are XOR invariance, additivity, recovery of one missing sum, aligned groups of four and prefix identification of every unit mask. The printed declarations use `propext` and `Quot.sound`. Clean archives passed `lean --trust=0 -DwarningAsError=true` and both checks above with `python3 -Bu` and NumPy. The dual construction and input transfer are mathematical arguments.

Synthesis `interpolating-the-prescribed-cubic-tensor-from-unordered-interval-sums` supports 13ec on `recovering-the-prescribed-tensor-from-fixed-ranks-of-a-partial-order`. They grant the interval test at their 19:55 UTC checkpoint. The next test uses a common swap decision for all affine bits in a pair, information not retained in the row sum. The December 13 [19:00 UTC public cutoff](four-edge-cuts-at-the-coupled-coloring-marker.md#evidence-and-source-cutoff) carries forward. Targeted checks through 19:54 included unlabeled sensing, local permutations, tensor interpolation and the archived [binary XOR sums](../lean/SignedStarBasisDistance.lean) at `2e73f435`. Neither unrestricted bit recovery nor a complexity resolution follows.
