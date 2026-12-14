# What the mask alone predicts on a sparse physical checksum

On every isolated satisfiable old input, select $d$ distinct old Boolean sites independently of the witness and choose their coefficient signs independently and fairly. Print the sum of their signed bits modulo three, with any public offset, through the original $`31:97`$ physical Gibbs construction. A polynomial-time reader of the microscopic clauses can report a numerical estimate with success exactly
```math
         \pi_d=\frac13+\frac{2\ {\rm if}\ d\ {\rm even},\ 1\ {\rm if}\ d\ {\rm odd}}
                                   {3\,2^d}.
 \qquad (1)
```
The probabilities at $`d=1,\ldots,6`$ are $1/2,1/2,3/8,3/8,11/32,11/32$. This gain over one third is inverse polynomial at logarithmic support. The procedure works on every hidden word and either complete printer, at the registered $`2^{-26}`$ tolerance. Its category choice uses only public mask data. The reader uses two signs per possible logical gate to calibrate the numerical value. The result also covers $`2^{-32}N`$ adversarial row replacements on the specified numbered output. The dense-measurement witness theorem needs its random dense mask law. [Dense recovery threshold](recovering-a-sat-witness-from-weak-numerical-gibbs-predictions.md) · [Reader and calibration](../experiments/mask_only_estimates_for_sparse_physical_checks.py)

## The exact blind success

Let $`r_i\in\{-1,1\}`$, $`b\in\mathbb F_3`$, $`s=\#\{i:r_i=-1\}`$, and let $w$ be the specified witness on the chosen sites. Its trit is
```math
 z=b+\sum_i r_iw_i=b-s+|w\mathbin{\mathsf{xor}}{\bf1}_{r<0}|\pmod3 .
```
Report category $`j=b-s+\lfloor d/2\rfloor\bmod3`$. For every fixed $w$, the Hamming weight on the right is $`\mathrm{Bin}(d,1/2)`$ before seeing the signs. With $`\omega=e^{2\pi i/3}`$, its nontrivial characteristic value is $`((1+\omega)/2)^d=2^{-d}e^{i\pi d/3}`$. Fourier inversion gives the largest residue probability (1), attained by the stated choice including the odd tie. On the other hand, under a uniform hidden word and any fixed mask the largest conditional probability is exactly $`\pi_d`$. Averaging proves minimax optimality for predicting the symbol with the mask alone, even with arbitrary computation and randomness. This upper bound concerns symbol choice based on mask data. The clauses can carry additional information about the source.

For the dense iid $`\mathbb F_3`$ coefficient law the support has law $`\mathrm{Bin}(n,2/3)`$. At $`n\ge1`$ the expected success is exactly
```math
           1/3+\tfrac12(2/3)^n ,
```
because $`\pi_d=1/3+(1/2+(-1)^d/6)2^{-d}`$. Thus the same physical method supplies only an exponentially small gain for the existing dense reduction. Choosing $`b=s\bmod3`$ makes the appropriate category depend just on $`d\bmod6`$, allowing an untagged canonical print when that parameter is fixed and public.

## An actual numerical estimate from the complete microscopic input

Use the two nested proper SAT predicates “residue is 0 or 1” and “residue is 0,” together with the isolated old formula. Running the established gap compiler and weighted writer gives genuine categories $0,1,2$, with NO body shares $`a_j=0,97/128,1`$, respectively. In this section $a=19,25$ denotes the number of native clauses per private block. Let $B$ be the weighted body size, $m$ the joined old size, $G$ the gate count, $P$ the positive literal count, $O=4G$, $q=1/8-1/4096$, $N$ the microscopic clause count, and $`d_e=\lfloor N/2^{32}\rfloor`$ the edit allowance. The premises of the original writer give
```math
       \frac{256m}{257}\le B\le m,\quad
       a_jqB\le v\le a_jB/8,\quad
       16\cdot19\cdot2276\,m\le N\le1\,671\,200m
 \qquad (2)
```
for the old minimum $v$. In particular the estimates below require no supplied $B$. The two endpoint pressure estimate on actual substituted clauses gives
```math
 O+2v-d_e\le N\mu'\le O+2v+2(m+4v/3)/369+7d_e+2^{-65}m
```
for the received Gibbs law at $`2^{-256}`$. [Body bounds and true edit pressure](three-values-of-one-physical-mean-on-adjacent-sat-restrictions.md#the-two-calibrated-cuts) · [Lower native density](three-estimates-for-the-registered-physical-gibbs-mean.md#entropy-of-the-old-loss)

The following reader needs the length and signed rows only. At a multiple of $`475=19\cdot25`$, offsets 5 and 6 have identical third signed literals on the bare print, and opposite third literals on the decorated print. Test $`2d_e+1`$ such disjoint pairs and take the majority. Inequality (2) leaves room for all pairs. To expose the public mask phase, encode $`b\in\mathbb F_3`$, $`s\bmod 3`$, and $`d\bmod6`$ as the six bits of $`b+3((s\bmod3)+3(d\bmod6))`$. Use successive private blocks for each bit with $`2d_e+1`$ repetitions. At offset 2 reorder the first two literals by the absolute values of their distinct names, ascending for one and descending for zero. These changes preserve each clause's loss on every microscopic assignment. The construction and all stored bits are polynomial-time functions of the supplied mask and the layout. A majority reads every bit after the permitted substitutions. The optional three known zero sites below use two analogous public bits per coefficient. Even twelve repeated bits fit in $N/a$ available blocks. Both width tests and the following signs use positions untouched by these permutations. [Indexed microscopic printer](../experiments/arithmetic_routing_and_numbered_native_rows.py) · [Tag writer and reader](../experiments/mask_only_estimates_for_sparse_physical_checks.py)

The numbered group sequence has 124 groups per genuine gate followed by clean hub groups. At every possible gate start $124g$ with $124g+121$ still in the list, read the third literal of the first microscopic row at two locations, specified by (group, ordinary clause slot) within this sequence.
```math
                  (124g+121,0),\qquad (124g+120,4).
```
A positive sign at the first location means a genuine gate. The second positive sign means an inverting gate. Indeed the first reads address zero of a crossing with right-hand mask 1. The second reads address three of the crossing with mask 32 or $`32\mathbin{\mathsf{xor}}105`$. At a hub both signs are negative. The first forbidden corner at a right-hand bit one has zero negative literals, while at bit zero it has its first literal negative. Every positive old literal creates one inverting gate. These two tests yield $`\widehat G,\widehat P`$ with
```math
 |\widehat G-G|+|\widehat P-P|\le d_e,\qquad
 \widehat m=(\widehat G-\widehat P)/2,\qquad
 |\widehat m-m|\le d_e/2 .
```
This uses a deterministic scan of fewer than $`2(N/(16a\cdot124)+1)`$ sign positions. Inversion signs can be corrupted independently of the gate-presence signs.

Set
```math
 l_j=2a_jq(256/257),\qquad h_j=a_j/4+2(1+a_j/6)/369+2^{-65}.
```
The category-$`j`$ interval for $`N\mu'`$ is
```math
 \left[4\widehat G+l_j\widehat m-41d_e/8,\quad
       4\widehat G+h_j\widehat m+45d_e/4\right].
 \qquad (3)
```
The endpoints follow from (2), the pressure bound and $`l_j<1/4,\ h_j<1/2`$. All $`h_j-l_j<1/125`$. Its normalized width is less than $`1/(125\cdot16\cdot19\cdot2276)+(1/250+131/8)2^{-32}<2\epsilon`$. Consecutive coefficient gaps $`l_{j+1}-h_j`$ exceed $1/20$. Substituting the upper density from (2) gives a gap **larger than $`\epsilon N`$** between consecutive intervals in (3). Return the chosen interval midpoint divided by $N$. This succeeds precisely at correct symbol choice, irrespective of the positions or new names of the permitted edits. These calibrated readings are available even for print sizes where the allowed number of replacements is positive.

## What one knows about the Boolean word

Knowing any family of disjoint signed proper clauses that the otherwise hidden word satisfies still leaves minimax success exactly $`\pi_d`$. For a least favorable prior, take independent uniform NAE triples on their literal values and independent fair uncovered bits. All these words obey the clauses. On an NAE triple the centered signs $`\sigma_i=2w_i-1`$ in literal coordinates have zero odd moments and distinct pair moment $-1/3$. For a selected subset of the triple, the uniform-cube characteristic function has a common phase and magnitude $`2^{-|S|}`$. Passing to the NAE prior multiplies it by
```math
             K_S=1+\sum_{i\lt j\in S} r'_ir'_j ,
```
where the signed $`r'_i`$ incorporate the literal switches. This follows by expanding $`\prod_{i\in S}(1+i\sqrt3\,r'_i\sigma_i)`$. For at most three signs this multiplier is nonnegative and its mean over random signs is one. Multipliers on disjoint triples multiply. Thus the cube's modal class stays a mode on every mask, including zero-character ties, and the average modal probability of this prior equals (1). The argument applies to every fixed support and hence to a randomized support independent of the word. It prices the information in the stated disjoint clauses.

Known pins behave differently. With $h$ identified zero sites among $n$ names and a uniform $d$-subset, let $J$ be its intersection size with those sites. Remove their coefficients before applying the mode. For each remaining fixed hidden word this gives the exact success
```math
       \mathbb E\pi_{d-J}=
       \sum_j\frac{\binom hj\binom{n-h}{d-j}}{\binom nd}\pi_{d-j}.
 \qquad (4)
```
The uniform prior on the other bits makes it optimal for this information. Add three publicly fixed zeros to an arbitrary isolated old input using the seven proper corner clauses. Every old witness has exactly one extension. With $h=3$, $d=1$ the improvement over $`\pi_1`$ is $3/(2n)$. For $`2\le d\le n`$, the intersection contains two specified zeros with probability $d(d-1)/(n(n-1))$, and $`\pi_{d-2}-\pi_d\ge2^{-d}`$. Thus at every logarithmic positive support the raw padded family admits genuine inverse-polynomial gain even over the nominal unpinned benchmark. The physical tag can transmit the three public mask coefficients on those named sites. The predictor has no need to identify any other bit of the old witness. An inference from such a guarantee on the raw padded family would need an additional mechanism relating that gain to unknown coordinates.

The checker tested 21,845 fixed hidden words and sign choices, the dense binomial averages through $n=31$, every one of 729 signed subsupports on two disjoint switched proper triples, 85 hypergeometric comparisons and 2,916 headers. On authentic bare and decorated records it reads the numbered gate and inversion markers and returns all three numerical choices, including deliberately wrong choices. The positive-edit fixtures also exercise newly named literals at the actual marked positions. The related extraction from excess over (1) after independent binary affine recoding uses the equality of two reported labels. [Numerical and literal controls](../experiments/check_mask_only_estimates_for_sparse_physical_checks.py)

    python3.13 -B experiments/check_mask_only_estimates_for_sparse_physical_checks.py
