# Reading the old zero set after losing the order in each demand block

December 14, 2026. In the [sign test](calibrating-a-reversed-sign-at-every-ordered-demand-group.md) at `8937472e` the positions of the standard units in each block were public. Exchanging two positions can destroy that calculation. A different operation recovers **the exact old zero set of a supplied kernel word**, even under arbitrary invertible base-field changes of coordinates inside individual blocks.

Apply it separately at three and five. With the same ordered blocks at both primes, intersect the two reported zero sets. This tests the old pair for a common zero without finding the original coordinates or identifying the group signs. The [solver](../experiments/old_zero_sets_from_full_block_images_of_demand_evaluations.py) also gives a basis for the old image and the projections of the two inputs, each up to fixed nonzero scale per active position per prime.

## Interface

Use the generated [amplified kernels](certifying-linear-check-support-at-both-demand-primes.md) and grant the [translated-point lemma](calibrating-a-reversed-sign-at-every-ordered-demand-group.md#a-base-linear-map-on-the-evaluation-alphabet). The reader receives a check matrix on $D$ ordered blocks of size $m$, and the word in those same coordinates. It uses the public dimensions, evaluation points, field bases and old-zero set $A$ at each prime. Each $A$ has at least $`127d`$ blocks for $`D=256d`$. The internal basis, the multiplier, the original graph and the local subspaces are withheld.

The coordinates of the two words may be scrambled differently. An arbitrary linear recoding can change where a word vanishes **inside** a block. Only the common zero of the two decoded old symbols is invariant here. Shared signed permutations also preserve the raw covering predicate. Computing the old space itself requires no supplied word. Finding a pair and ordering blocks from an anonymous list of demand groups remain open.

Write $`\mathcal K`$ for the received kernel and $N$ for the image of its three new parts, namely local rows, lower evaluations, and multiplied upper evaluations. Write $`W=\{x\in\mathcal K:x_A=0\}`$. A word in $W$ has vanishing upper and lower polynomials, by interpolation on $A$ in the successive true quotients. All old words belong to $W$. Its remaining free parameters are the local rows off $A$. Hence

```math
 \mathcal K=N+W,\qquad h=\dim W-(D-\lvert A\rvert)\dim L,
```

where $h$ is the old dimension. Each block separately supports only its local rows, since the other blocks in $A$ kill both polynomials and no old symbol can occur alone. Check this dimension by elimination. Recover the upper truncation from

```math
 K s_2+r=\dim\mathcal K-h-D\dim L-ks_1,\qquad 0\le r\lt s_2.
```

Here $`s_1,s_2`$ are the symbol dimensions, $k$ the lower monomial count, and $K$ the complete upper monomial count.

## Span all block maps

For each evaluation layer, let $`E_j`$ be its extension field. Solve for **all** tuples of base-linear maps $`F_i:E_j\to\mathbb F_q^m`$ such that

```math
 \big(F_i(f(\alpha_i))\big)_{i=1}^D\in\mathcal K
```

for all basis polynomials in that layer. Use the complete lower list, and include the upper prefix. Take images for every pair of a solution basis element and a polynomial basis element. Their span is exactly $N$.

First, the genuine transmitted maps in either layer are among the solutions. Each local generator also occurs, since we can take just one nonzero block map with values on its line and use the input polynomial 1. Bilinearity puts all these words in the computed span.

For the reverse inclusion work in the true coordinates only in the proof. Project each block modulo the true lower space $B$, keeping the upper symbol. An old scalar contributes a fixed nonzero vector times that scalar because no nonzero constant belongs to $B$.

* On a lower input, prescribe the input symbol at one block and vanish at $`K+1`$ other blocks in $A$, and at the at most two positions determining the old symbol there. The graph gives a triangle for each edge and the free pads repeat. This interpolation costs at most $`K+4\le k`$ values. The output upper polynomial vanishes on those $`K+1`$ points and hence everywhere. The old symbol at the chosen block must also vanish, since the determining positions give zero blocks. Thus the projection modulo $B$ is identically zero on every local input. For arbitrary lower polynomials it follows first that the upper polynomial vanishes by $A$, then that every old symbol vanishes.
* On an upper input, project on $A$ as above and divide by the true nonzero multipliers. The translated-point lemma for the $K$ complete degrees gives one common scalar $z$. On the entire input list, including the partial top, the output upper evaluations on $A$ are therefore those of $`zf`$. This identifies that polynomial everywhere, including when the input occupies the partial degree. The difference in each projected block from the corresponding multiplied evaluation of $`zf`$ is precisely the fixed vector times the old symbol. The difference depends linearly on the single input there. Prescribe it by prescribing that input, and make the inputs at the determining neighbors zero. Now the difference must vanish, by the same old relation. Degree two suffices. Thus all old symbols vanish.

No step asks the reader to recognize either quotient in a received block. In particular an upper input may also produce genuine lower outputs. The algorithm takes the span to retain these.

## Extract the old symbol at any position

On $W$, block $i$ contains just a local term and its old term. Each restriction of a check to this block annihilates the local rows. If any such restriction is nonzero on $W$, choose it, otherwise use zero. Call the resulting functional $`f_i`$. These restrictions detect every active old position, because their common kernel consists precisely of words supported on that single block, viewed there. Those are the local rows, and the old direction lies outside them.

Consequently $`f_i`$ on $W$ reads the old symbol up to nonzero scale, and vanishes at a permanently zero position. Extend its labels by zero on $N$. The labels agree on the intersection, and together determine a linear readout on $`\mathcal K`$. For a supplied $x$ the equivalent zero test is

```math
 x\in N+(W\cap\ker f_i).
```

[Lean](../lean/SeparatingOldCoordinatesThroughBlockImages.lean) checks the short-relation step from local dependence and interpolation, and this zero test from the stated vanishing and faithfulness hypotheses. The interpolation and field-map arguments themselves are external to these lemmas.

The map solves use $`Dms_j`$ scalar unknowns and at most the product of the numbers of checks and polynomial basis rows in constraints. Only pairs of basis vectors are needed for the span. The extension fields have public presentations computable in $`q^{O(m)}`$ time. All operations are deterministic and polynomial in the displayed length on the generated family. The checks can reject an unexpected dimension or an inconsistent label. Passing them alone is not a recognition theorem for arbitrary inputs.

## Counterexample and controls

The [checker](../experiments/check_old_demand_zeros_without_any_internal_block_order.py) at `f32107eba` begins with the earlier five-block singleton. Use its reported old constant at three and the zero vector at five. Reversing one sign preserves both matrices and both reported vectors, but now their middle old symbols are simultaneously zero. The block-dimension guard rejects both arms.

With nine blocks and a repeated old row, exchange positions zero and three of the first block after the same seed-583 signs. The earlier calibrated reader then loses all upper maps at three and fails its sign solve at five. With or without the swap, at each prime the full-block map dimensions are 20 and 25. Their respective images span 21 and 28 dimensions. The combined 28-dimensional span agrees exactly with the generated new space. All 15 supplied pairs give the right joint zero sets in each arrangement.

A second reduced test has 19 blocks of length eight. The old triangle is $`(x,y,-x-y)`$, with eight zero pads and eight repeated scalar pads at each prime in opposite positions. The lower dimension per symbol is three and the upper four. There are seven lower degrees and thirteen upper rows. The two image dimensions are 40 and 32, spanning the true 53-dimensional new part including 19 local rows. In particular neither layer suffices on its own.

Each of the following tests covers all $`27\cdot125=3375`$ pairs of old messages with additional new terms in their supplied words. Check every matrix row and all 19 decoded positions. Independent nonzero scales found on basis words must work on every mixture.

| Internal recoding | Exact old covers | Disagreements with the raw coordinate test |
| --- | ---: | ---: |
| Shared signed permutations | 1,456 | 1,455 |
| Independent permutations, signs and shears | 1,456 | 1,456 |

There are 14 nonzero initial value pairs, 13 choices for the next avoiding zero and the negative of the first, and $`2\cdot4`$ choices for nonzero padding scalars. The all-one coefficient tuples have their new terms switched off. In the shared permutation test this gives an explicit pair passing at all 152 physical positions. These small controls concern separation of the given pair. They do not instantiate the full amplification parameters or their false-cover probability estimate.

The signed clean archive ran the Python checks and Lean 4.19.0 with Mathlib `c44e0c8ee` at trust zero and warnings as errors. The declarations are `shortRelation` and `recoveredZero` in `b55ff24ce`.
