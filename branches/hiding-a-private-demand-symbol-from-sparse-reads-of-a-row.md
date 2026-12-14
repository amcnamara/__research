# Hiding a private demand symbol from sparse reads of a row

Satisfiability of the enlarged signed formula costs $`\Theta(DN)`$ numbered clause reads, both classically and coherently, in the worst case with error at most one third. Computation between reads is unrestricted. Here $D$ is the number of evaluation points and $N$ the total number of demand groups. Thus the cost is $`\Theta(N^2/\log N)`$ in a print of $`\Theta(N^2)`$ base clauses. The same bounds hold for individual matrix entries. We change which normalized rows get printed. The old affine feasible sets and public right sides survive every such change.

The [fixed clause reader](one-private-demand-block-behind-a-numbered-clause.md) `d7aee9e0` already gives a lower bound linear in $D$. Its unmasked comparison recovers each private multiplier using just $s$ coefficient positions. Here an independent combination of public equations is added to **each** private digit row once, before the first read. The coefficients of these combinations are hidden. Every subsequent call reads the same print. The ordinal address, all three signed variable numbers, the public data and the reader's allowed interleaved computation are exactly as in that comparison.

## More public interpolation data

Use [the ordered rows](one-private-multiplier-per-normalized-demand-row.md) from `8eecf77f3`, including their right sides, section maps and normalized activation directions. Recall the scales

```math
\begin{aligned}
 d&=14n+8\binom n3,\quad n\ge4,\quad D=256d,\quad m=4000\lceil\log_2(D+1)\rceil,\quad N=Dm,\\[0pt]
 s&=99m/100,\qquad Ks+r=31N/4000-(n+1),\quad 0\le r\lt s,\quad 2d\le K\lt D/100 .
\end{aligned}
```

The upper ternary alphabet is the field of size $`Q=3^s`$. Keep the first $d$ source positions and one padding point for extraction of the old scalar. Make $`J=K+1+d`$ ternary old-zero padding points public, adding $d$ to the original interpolation set. The first $`K+1`$ serve for interpolation as before. The number of private ternary multipliers is now $`H=D-d-J-1`$. The entire quinary side remains public.

Choose the ternary multipliers independently and uniformly among nonzero symbols on the $J$ anchors. Use the previous fixed multipliers on the source and scalar point. At **all** fixed positions use the original quinary symbol giving the all-ones block for the constant quinary polynomial with the prescribed lower part. This covers the extra anchors even when the corresponding ternary evaluation vanishes.

Let $V$ be the surjective linear map extracting the upper digits of a raw ternary block. Number the anchors by their actual points $`\alpha_j`$. On the anchor coordinates alone the following public equations cut out a space $C$.

1. Interpolate $f$ of degree at most $K$ from $`V x_j/a_j`$ at the first $`K+1`$ points. Require all but the allowed first $r$ digits of the leading coefficient to vanish.
2. At each extra anchor impose $`V x_j=a_j f(\alpha_j)`$. The old symbol there is zero.

These are precisely existing zero-right-side equations, the leading checks and $d$ additional residual blocks. Their rank is $`L=s-r+ds`$. The first evaluations are free before imposing the leading checks, and each extra block has its own surjective projection. Thus their span $E$ is the orthogonal complement of $C$, supported solely on the anchors. The kernel of $V$ in each block is free in $C$. Consequently ordinary minimum distance of $C$ would be the wrong requirement.

## The distance actually used

Set $`h=N/2048`$, an integer. With probability at least $`1-2^{-N/1024}`$ over the public anchors, **every word of $C$ of weight at most $h$ has $`f=0`$**. This concerns support in raw digits, including the freedom to choose lower digits.

Fix a raw word on these blocks. If it comes from a nonzero polynomial, the zero projection positions are exactly its roots among the anchors. There are at most $K$. Choose all those positions first, then enough other positions to obtain $`K+1`$ in total. This choice uses the word alone. Reveal the multipliers on those points and interpolate. For each of the remaining $d$ points the projected symbol is nonzero. The interpolated value is either zero, making success impossible, or determines the unique required nonzero multiplier. Therefore success has probability at most $`(Q-1)^{-d}`$. The restriction on the leading digits can only reduce this probability.

For the union bound, $`64J\lt D`$ and $`(65/64)^{32}\lt2`$. Count words by substituting $`2^{-7}`$ into the weight enumerator.

```math
\begin{aligned}
 \sum_{j=0}^{h}\binom{Jm}{j}2^j
   &\le 2^{7h}(65/64)^{Jm}\le2^{8h},\\[0pt]
 \frac{2^{8h}}{(3^s-1)^d}
   &\le 2^{8h-3sd/2}\le 2^{-2h}.
\end{aligned}
```

Here $`(3^s-1)^2\ge8^s`$ for $`s\ge2`$, by induction from two. This proves the assertion. We need no algorithm for recognizing a particular good anchor choice. Below we give both the exact comparison at any good choice and the error for sampling anchors without testing them.

## Hiding many partial views at once

For each private point $i$ keep the $s$ original homogeneous rows

```math
                 V x_i-z u_i-a_i f(\alpha_i)=0
```

and add to **each digit row separately** an independent uniform member of $E$. The known functional $`u_i`$ is unchanged. This invertible row operation preserves every affine solution on every setting of all header controls. It preserves rank and the entire row space at each prime, including the [linear support certificate](certifying-linear-check-support-at-both-demand-primes.md). The printed signs and the assignments to private vertices can change.

Fix a good anchor choice. On any set $S$ of at most $h$ raw columns the difference of the same digit row for two multipliers projects into the projection of $E$. Otherwise some linear form on $S$ annihilates the latter projection and separates the two rows. Extend the form by zero and restrict it to anchors. It lies in $C$ and has weight at most $h$, hence interpolates the zero polynomial. The row difference depends only on the value of this polynomial at $i$, a contradiction. Uniform masking therefore makes the whole observed vector independent of the multiplier. This is the coset projection argument of [Kurihara, Uyematsu and Matsumoto, Theorem 9 and Corollary 11](https://www.rmatsumoto.org/repository/e95-a_11_2067.pdf#page=4). Here the useful distance comes from the public evaluations despite the free lower digits.

Condition on the public data and all private **multipliers**, leaving the independent masks hidden. For any fixed list of addresses and desired outputs, combine every constraint concerning one row, including repeated addresses. Its joint probability is a single factor. Distinct rows multiply, even within one private block. A clause requires at most one such entry by the fixed-width construction. If a row has at most $h$ requested coefficients, its factor depends only on the public data. A contradictory request simply gives a zero factor.

Put $`t=K-d`$. In fewer than $`(h+1)(t+1)`$ calls, at most $t$ rows can have more than $h$ reads. Even if their points are all different, the probability product depends on at most $t$ private multipliers. Hence the joint agreement on $t$ points proved below suffices, without exposing the set of points to the reader in advance. For adaptive classical transcripts apply this calculation to each path at its fixed internal randomness. For quantum queries the [polynomial method](how-many-joint-block-reads-can-miss-a-false-cover.md#query-consequences) expands an acceptance probability after $b$ XOR lookups into terms using at most $`2b`$ response indicators. Apply the agreement to each term. Measurement and classical control can equally be deferred. Even the signs chosen for the same row under several different public header settings obey the same joint calculation.

## Why satisfiability still separates the two laws

Use the [independent and planted comparison](one-private-multiplier-per-normalized-demand-row.md) with the new fixed positions. All assertions in this paragraph hold conditional on any fixed nonzero anchor list.

On an independent draw the $H$ unrestricted pairs are uniform nonzero and independent across points and primes. In the three cases of both upper polynomials active, ternary only and quinary only, the lower bounds for usable positions become respectively

```math
 H-2K,\qquad 128d-1-K,\qquad 127d-J-K .
```

All exceed or equal $`\lceil0.466D\rceil`$. Indeed the sets of ternary and quinary old-zero pads lose $J$ and one fixed positions respectively. The two-active case can lose at most $K$ roots from each side. Thus the [original message union estimates](how-many-joint-block-reads-can-miss-a-false-cover.md#how-much-independence-restores-the-existing-proof) still give simultaneous failure probability at most $`3\cdot 2^{-9N/10000}`$. The zero-upper case and every honest lift remain deterministic.

On the planted draw use the same independent paired desired symbols on the unrestricted pads and the constant quinary polynomial. Take the ternary polynomial equal to one plus the source vanishing polynomial times a fresh uniform polynomial of degree below $t$. The fixed source blocks are still all ones. On all fixed pads the quinary word alone suffices. Divide desired ternary symbols by the evaluations at the remaining points, replacing at a root by fresh nonzero uniform choices. This gives both markers on the all-active false source except with probability at most $`H/Q`$. Conditional on all desired symbols, any $t$ unrestricted evaluations are independent uniform by interpolation. Division with replacement gives independent uniform nonzero multipliers on those points, independent also of the full quinary side.

For exact finite sampling at fixed public anchors let $`R=(Q-1)(5^s-1)`$. The complete cycle size can be taken as

```math
           B=R^H Q^t (Q-1)^K 3^{sHL}.
```

The first factor indexes the transport at every unrestricted pair. The next two factors give the polynomial coins and enough independent replacement symbols because a polynomial equal to one on the source has at most $K$ roots. The final factor supplies all mask coefficients. For the independent construction use the first factor for independent pairs, omit the polynomial and replacement indices, and keep the final factor. Use $`\lceil\log_2 B\rceil+N`$ fair bits to take complete cycles. Fill the remaining indices identically with legal outputs under the two laws. This preserves exact agreement conditional on good anchors and adds at most $`2^{-N}`$ to either exceptional probability. The masks cost $`\Theta(N^2)`$ random bits, additional to the earlier linear multiplier clock. The matrix and fixed-width print are generated in polynomial time.

For a uniform generator that also draws the public list, include the extra radix $`(Q-1)^J`$ in $B$ before taking cycles. The distinguishing advantage on the stated short transcripts or quantum computations is then at most $`2^{-N/1024}`$ by averaging over anchor quality. This averaging applies to the entire computation, without multiplying an approximation error by the number of monomials. No deterministic high-distance anchor is supplied as advice to this generator.

The separated satisfiability probabilities imply that a bounded-error decision algorithm correct on every print cannot use at most

```math
              (h+1)(t+1)-1
```

classical reads, or half this many rounded down coherently. At four source variables this excludes 58,740,088 classical or 29,370,044 coherent calls. The comparison asks whether the enlarged formula admits a word. Neither required mark on the all-active false source is an honest SAT solution of that source.

## Matching retrieval cost

Read one digit row on the $Jm$ anchor columns for each private point. Subtract its known part. Test on the $s$ raw words lifting all constant basis polynomials at those anchors, with the multiplier scaling included. They lie in $C$, killing the mask. The remaining values are negatives of one fixed digit of $`a_i b`$ for every basis element $b$. This determines $`a_i`$ because multiplication by any nonzero difference is onto. Solve the square linear system.

This costs $`HJm`$ coefficients or at most $`2HJm`$ signed clause probes. Recover the original unmasked equations and use exhaustive search. Since $`H,J,t=\Theta(D)`$ and $`h=\Theta(N)`$, the bounds match in order. The recovery gives decision and the pool-level feasible set. Writing an actual full word for the printed private vertices is a distinct operation. No polynomial-time upper bound or conclusion about unrestricted computation follows.

## Exact controls

```sh
python3 -B experiments/check_sparse_sign_reads_on_masked_demand_rows.py
lean --trust=0 -DwarningAsError=true lean/MaskedDemandReadBudget.lean
```

The [mask builder](../experiments/masking_private_demand_rows_with_public_anchor_checks.py) and [checks](../experiments/check_sparse_sign_reads_on_masked_demand_rows.py) are signed at `600d22a7f`. The small check uses the field of nine elements with two ternary digits, ordered points $`(0,1,2,3,6)`$ and a linear polynomial with only the first digit of its leading coefficient free. The projection is the identity. Seven checks remain. With constant multipliers one, the word `0010200102` has weight four and carries a nonzero evaluation to point four. Exactly one of 210 four-column projections loses rank. With multipliers $`(1,6,3,3,8)`$ the minimum rises to five. All 210 pass. For both lists each of the eight nonzero multipliers at either target point four or five gives rank nine even after erasing the target block from the seven checks and two residuals.

For a two-point control choose the target multipliers uniformly equal or uniformly opposite in $`\{1,-1\}`$. Keep fresh independent masks on the two second-digit rows. Among all $`2^{20}`$ subsets of the twenty anchor coefficients, all 431,910 subsets of size at most nine agree across the two laws. Exactly nine of size ten distinguish. With a reused mask, the first anchor entry in the two rows has the form $`(z+\sigma,z+\tau)`$. The two signs testing equality to one agree with probability one versus one third. Thus even a two-read loss is possible under reuse.

For the fresh control a quantum test uses actual ternary clause signs. For either address branch take the five coefficient positions $`(3,5,6,8,9)`$ on its own row. Test the pattern $`(1,1,1,1,2)`$. In the short layout a negative first copy tests for one and a positive second copy tests for two. The template polarity is public. At each of five calls use the corresponding sign bit in the minus state and every other response bit in the plus state, undoing the known sign convention and address preparation. The branch phase is the product of minus one per hit. Over all 2,187 masks the mean phases for positive and negative multipliers are $`11/81`$ and $`-7/27`$ on either branch. Interfering equally weighted branches gives plus probabilities $`3421/6561`$ and $`1055/2187`$, a difference of $`256/6561`$. This tests the first possible nonzero advantage in the small correlation control. Its task is to distinguish multiplier correlations.

In the separate 156-block SAT fixture just one further old-zero anchor is available. Nine homogeneous rows mask 260 private rows, changing 55,434 entries. A wrong start for the leading checks is rejected. Reversing the additions restores the exact earlier matrix. Rank 1,280 and the 436 kernel generators pass. Every masked digit row recovers its multiplier, and 60,632 signed clause calls to one row per private point recover all 52. The 1,536 ternary offsets and both original totals 109,596 and 109,739 persist. This verifies row operations and readout, without imposing the growing distance claim on the scaled input.

[Lean 4.19](../lean/MaskedDemandReadBudget.lean) at `e23e136eb` checks `anchorBudget`, `generating`, `sparseBudget`, `manyReads`, `bounded` and `productCounts` at trust zero with at most `propext`, `Classical.choice` and `Quot.sound`. The last theorem assumes a count for each row that is independent of its multiplier on light views. The projection, interpolation, sampling, physical lookup and quantum arguments are mathematical or computational.
