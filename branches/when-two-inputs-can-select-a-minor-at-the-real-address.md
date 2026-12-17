# When two inputs can select a minor at the real address

December 17, 2026. BIAS, family 947, r1880.

**Changing a single-bit test to the XOR of two bits can change the answer.** On the same family of old formulas, a polynomial list of diagonal matrices with these pair tests gives a Walsh score with signed gap one. Even dense matrices with one-bit tests need exponential cost in the graph size for this method. On the actual signed two-copy comparison, the obstruction with one-bit tests also holds for principal Pfaffians in arbitrary orders. It concerns a representation of a score or its proof. A successful sampler could avoid the representation entirely.

## What would give the signed gap?

Let $`Y`$ range over old assignments and $`V_i`$ indicate a violated printed clause. The old instance has a unique real solution $`x`$. Try
```math
                    f(Y)=1-\sum_i V_i(Y)q_i(Y).
```
This equals one at $`x`$. If its counting norm squared is polynomially bounded and one can compute its unnormalized Walsh sums, the [clipping argument](charging-several-tensor-orders-for-one-genuine-cut.md#the-step-toward-search) gives a useful bounded score on a uniform genuine measurement. The [comparison to SAT](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress) also needs a polynomial uniform construction on every unique old input.

For a matrix $`A`$, one proposal takes $`q(Y)=\det A[S,S]`$ where $`S`$ lists the positions of the ones. This has a direct summation algorithm. With arbitrary signs $`w_j`$,
```math
            \sum_S \det A[S,S]\prod_{j\in S} w_j
                    =\det(I+\mathop{\mathrm{diag}}(w) A).
```
Including $`V_i`$ uses at most eight Walsh terms. The analogous sum of principal Pfaffians for skew $`A`$ also has a polynomial algorithm. Use even order by adding a zero row and column if necessary, and let $`B`$ be skew with all upper entries one. Every even principal Pfaffian of $`B`$ equals one by expansion along the first row. Put $`D_{jj}=\mathrm i(-1)^j w_j`$, numbering from one. Expand $`\mathop{\mathrm{Pf}}(B+DAD)`$ by the set $`S`$ of positions paired through the second term. For $`|S|=2r`$, the shuffle sign is $`(-1)^{\sum_{j\in S}j-r}`$ and is exactly canceled by the extra factors in $`D`$. This gives the required weighted sum. With polynomial bit rational real and imaginary parts these evaluations have polynomial bit cost by ordinary elimination, with the nonzero pivots expressible by ratios of minors or Pfaffians.

The [earlier cyclic determinant](when-a-determinant-has-the-right-signed-mean-at-the-true-address.md) used a random split of the challenge itself, with a problem controlling the second moment. Here the determinant is a function on trial words before taking the transform. Grant [Youla's unitary congruence form, equation (2)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/964D0AA8DAC0CDB9079F04331B61859D/S0008414X00013584a.pdf/div-class-title-a-normal-form-for-a-matrix-under-the-unitary-congruence-group-div.pdf#page=1) and [Ishikawa and Wakayama's minor summation framework](https://www.tandfonline.com/doi/abs/10.1080/03081089508818403). For comparison grant [Reardon-Smith, December 15 preprint, Theorems 1 and 2](https://arxiv.org/pdf/2610.03699#page=5) on exact and approximate fermionic Gaussian rank for a tensor power of the four-mode magic state. We need a signed estimate for functions of physical bits with repeated names and differing orders on different terms. A single fixed-order state rank does not directly provide that estimate. The minor and norm calculations used here are given below. Priority is open.

## Claim and cost

Use the three tests and input sizes in [Independent tensor orders](independent-tensor-orders-for-the-true-pair.md#guarantee), with the **same** counting error, low-degree squares and choice of $`0\lt\xi\lt1`$. For
```math
                  p-\beta=\sum_i V_i q_i+\sum_j F_j^2+R
```
allow a complex scalar $`a_i`$ times a principal Pfaffian for each $`q_i`$, also allowing its real part. Use skew matrices over $`\mathbb C`$ with arbitrary orders. The empty Pfaffian is one and odd ones are zero. Each index can be selected by a constant or by one signed physical bit. Each physical bit controls at most a fixed number of indices per term. Products are included by block diagonal sums subject to the same total repetition bound. Write
```math
           \kappa(A)=\prod_j\max(1,s_j(A))^{1/2},
             \qquad\sum_i |a_i|\kappa(A_i)\le 2^{n^{1-\xi}},            \qquad (1)
```
where $`s_j`$ are all singular values. In particular a contraction costs one. The claim allows more general repetitions and fixed indices than the simple summation algorithm.

All three obstructions persist on some genuine inputs at $`c=1`$. In particular the residual above cannot have small counting norm. The signed old score comparison excludes any fixed inverse-polynomial positive $`\beta`$ for sufficiently large sizes. On two copies with inequality, when $`p`$ is the separation probability of any permitted corrected parity law,
```math
                       \beta\le 1/2+C_h\sqrt{k}/m+n^{-2}.
```
The old comparison averages full random measurements. The fixed printed comparison uses the legal filler-only early measurements. The conclusions hold under arbitrary polarity and permutation.

A principal determinant is a special case. Form the skew block matrix with off-diagonal blocks $`M,-M^\top`$ and zero diagonal blocks. Interleave each row index with its corresponding column index and select them together. The sign $`(-1)^{r(r-1)/2}`$ for the block Pfaffian on $`r`$ chosen pairs cancels the interleaving sign. Thus the price is $`\prod_j\max(1,s_j(M))`$. We also get a **fixed placement** result for determinants on a simpler family. The positive two-bit example will be on that very family.

## Two bounds for a contraction

First reduce to the case $`\|A\|_{\rm op}\le1`$. In the unitary congruence form a block of size two is $`sJ`$, where $`J`$ has upper entry one and $`s\ge0`$. For each $`s\gt1`$, set $`t=1/s,\ c'=\sqrt{1-t^2}`$ and use
```math
          \begin{pmatrix}tJ&c'I\\-c'I&-tJ\end{pmatrix}.
```
This is skew orthogonal. Always select the two additional indices. Their block has Pfaffian $`{-t}`$ and Schur complement $`sJ`$. Put the additional indices last and perform the original unitary congruence on the original indices alone. Taking the Schur complement commutes with restricting those indices to any principal set. The Pfaffian identity follows by triangular congruence of determinant one. This realizes all original Pfaffians divided by $`\kappa(A)`$ up to a single sign. We henceforth work with the larger contraction.

### Many entries crossing a partition

Split the indices into two groups. In the order preserving the two groups separately write the matrix as
```math
                         \begin{pmatrix}P&C\\-C^\top&Q\end{pmatrix},
                \qquad T=\|C\|_F^2 .
```
For selection bits $`e_i`$, let
```math
              D_0=\sum_{i,j}|C_{ij}|^2 {\bf1}_{e_i\ne e_j}
```
where $`i`$ runs over the first and $`j`$ the second group with their respective labels. Then the selected Pfaffian in the original order has magnitude at most $`e^{-D_0/4}`$. Indeed the squared Frobenius norm lost from selected rows to omitted columns is at least $`D_0`$, since either orientation of the cross entry has the same magnitude. The singular values $`s`$ of the selected compression thus have $`\sum(1-s^2)\ge D_0`$. Apply $`\log s\le-(1-s^2)/2`$ to the determinant and take its square root. Singular compressions satisfy the claim directly.

Using skew symmetry here is important. In the supervisor's check with the nonsymmetric contraction
```math
                         \begin{pmatrix}1/2&1/2\\0&1/2\end{pmatrix}
```
select the first index by a fair bit and always select the second. The expected squared loss from selected rows to omitted columns is zero. In the reverse direction it is $`1/8`$. The skew embedding of a determinant uses both directions.

### Few entries in squared norm

In grouped order, for any selections on the two groups there is a factorization
```math
       \mathop{\mathrm{Pf}} A[S,S]_{\rm grouped}
             =\sum_I L_I(S_{\rm left})R_I(S_{\rm right}),\qquad
            \sum_I|L_I|^2,\ \sum_I|R_I|^2 \le e^{T/2}.                \qquad (2)
```
There is no count of the coordinates of these vectors.

Take a singular value decomposition $`C=U\Sigma V^\top`$, absorbing conjugation into $`V`$, with diagonal entries $`s_i\ge0`$ of $`\Sigma`$. Restrict the rows of $`U,V`$ to the selected sets, denoting the restrictions by $`U',V'`$. Use $`P',Q'`$ likewise. For a skew matrix $`P'`$ of order $`l`$ and a set $`I`$ of column indices let $`b_I(P',U')`$ be the top exterior coefficient of
```math
                 \exp(\omega_{P'})\wedge\bigwedge_{j\in I} U'_j ,
        \qquad
                 \omega_{P'}=\sum_{i\lt j}P'_{ij} e_i\wedge e_j .
```
Use increasing column order. Expand the cross part of the exterior exponential as the product of $`1+s_i U'_i\wedge V'_i`$. The term on $`I`$ contributes
```math
       (-1)^{\binom{|I|}{2}} \left(\prod_{i\in I}s_i\right)
                   b_I(P',U')b_I(Q',V').
```
The sign counts the moves of right vectors past later left vectors. Split each weight by its square root, assigning the sign to one side.

To bound the squared norm of the left vector use $`Z=U'\Sigma U'^*`$ and expand
```math
    \mathop{\mathrm{Pf}}
          \begin{pmatrix}P'&Z\\-Z^\top&-\overline{P'}\end{pmatrix}.
```
This equals $`\sum_I(\prod_{i\in I}s_i)|b_I(P',U')|^2`$ up to a single sign. Indeed the extra sign exponent $`(l-|I|)/2`$ is present whenever $`l-|I|`$ is even and nonnegative, the only possible nonzero terms. Added to $`\binom{|I|}{2}`$ it gives constant parity. The squared lengths of the top rows of this doubled matrix are at most $`1+\sum_j |Z_{ij}|^2`$, with the same bounds below by Hermitian symmetry of $`Z`$. Hadamard's determinant inequality bounds the absolute Pfaffian by
```math
        \prod_i (1+\sum_j |Z_{ij}|^2)^{1/2}
                \le \exp(\|Z\|_F^2/2)\le \exp(T/2).
```
The last inequality uses the orthonormal columns before restriction. Apply the same proof on the right. This proves (2).

## Applying both bounds on the same print

Use the [odd interpolation law](independent-tensor-orders-for-the-true-pair.md#a-small-signed-mass-on-inconsistent-words) on $`N`$ graph vertices with $`d=\lfloor\delta N\rfloor`$. Recall that a logical edge uses uniform symbols $`X_e=(a,s)`$ and $`Y_e=(b,t)`$ with
```math
                         z_e=a\cdot b+s+t\pmod 2,\qquad D=2^{16}
```
and two vectors of length 16. The charge failure at a vertex is $`B_v`$. The density $`L(z)`$ has mean one and total absolute mass $`U_0`$ with $`\log U_0\le O(\delta\log(1/\delta))d+O(\log N)`$. The function $`F=L B_v`$ has no Fourier terms of degree below $`d`$.

Fix a placement and a proposed address. Each physical bit is constant, depends on the left symbols only, or depends on the right symbols only. Group the matrix indices as follows. Use **all nonconstant left selections** as the first group and everything else as the second. The graph degree, circuit sizes per vertex, literal occurrences per edge in the embedded sector and number of uses per physical bit are all bounded by absolute constants. Consequently each edge influences only constantly many selection bits, and each such bit depends on only constantly many edges. Inactive slots are constants even if their candidate lists are long.

### Conditional loss on crossed selections

Condition on the full vector $`z`$. The residual symbol pairs are independent over edges. On one edge, the density of the conditional pair relative to the independent uniform symbols is
```math
                      1+(-1)^{z_e}(-1)^{a\cdot b+s+t}.
```
The two marginals are uniform. The conditional expectation operator between sides on centered functions has norm $`1/\sqrt D`$ by the Walsh matrix and the two balanced sign bits. On all edges together it has that same bound, by tensoring the constants and orthogonal complements. For a nonconstant left selection $`e_i`$, conditioning on the right symbols therefore leaves mean squared prediction error at least
```math
                  (1-1/D)\mathop{\mathrm{Var}}(e_i).
```
Indeed the squared norm of the centered conditional mean is at most $`1/D`$ times the variance. Since only constantly many uniform symbols are involved the lower bound exceeds a constant $`\tau\gt0`$ independent of $`N`$. Every second-group selection $`e_j`$ is a possible predictor. Thus the conditional probability of each mismatch is at least $`\tau`$. This also handles a fixed opposite slot.

For completeness the following bound does not require independent mismatches. For each independent edge pair, the sum of weights $`w_{ij}=|C_{ij}|^2`$ of all mismatches using that edge is at most a constant $`H\ge1`$. This follows from bounded occurrences and the bound one on every squared row or column length. Apply Hölder to
```math
           e^{-D_0/4}=\prod_{ij} \left(e^{-(H/4){\bf1}_{e_i\ne e_j}}\right)^{w_{ij}/H}.
```
The expectation is at most the product of the expectations inside parentheses raised to the indicated powers. To see this integrate one independent edge at a time. For the factors involving it the exponents sum to at most one, so ordinary Hölder with a spare constant one applies. Their new functions are conditional integrals depending on no additional edges. Iterate. This proves uniformly in $`z`$
```math
      \mathbb E[|\mathop{\mathrm{Pf}} A[S,S]|\mid z]\le
           (1-\tau(1-e^{-H/4}))^{T/H} = e^{-c_1 T}
```
with fixed $`c_1\gt0`$. When $`T\ge c_0d`$ for the split constant below, multiplying by a violation and taking the signed average costs at most $`U_0 e^{-c_1 c_0d}`$.

### Small cross norm and the shuffle sign

Take the [placement law](independent-tensor-orders-for-the-true-pair.md#one-distribution-of-placements-works-term-by-term) and keep every actual slot alias. Returning from grouped to original order introduces a sign for the number of selected right indices preceding selected left indices. This is a width-two tensor train in **the term's own order**. Retain the parity of selected right indices and pay a minus sign at each selected left index while that parity is odd. Which indices are on which side can depend on placement. The list of physical bits read, including constant selections, is fixed before placement. Thus the component calculation for the train still applies. For this train take consecutive intervals as the components, cutting before taking another mark past the threshold. Color them after placement as there. Except with probability at most $`e^{-c_0d}`$, all but $`d/2`$ edges are covered by a distribution of splits of this train, each covered edge splitting with probability at least a constant. The number of cut indices is bounded by a constant depending on the chosen parameters. Use the $`c_0\gt0`$ of the [cosine estimate](independent-tensor-orders-for-the-true-pair.md#combining-the-bounds), fixed before choosing $`\delta`$.

The only possible nonzero violation implies $`B_v=1`$ at one specified vertex, so use $`F=L B_v`$ in the estimate. At one split fix the outside symbols. The violation indicator factors between the two sides. After fixing the train's cut indices the sign contribution is a product of two functions bounded by one, since the transition weights are zero or signs and paths with given incoming states are deterministic. The two vectors of (2) are already functions of the respective sides. The sum of products of their normalized Euclidean norms across all coordinates $`I`$ is at most $`e^{T/2}`$ by Cauchy–Schwarz, averaging squared lengths over the two inputs first. Thus the normalized matrix has nuclear norm at most $`e^{T/2}`$ times a constant for the cut-index choices. One may equivalently split the train into paths of fixed boundary states, with no large intermediate coefficients.

This is exactly the use of $`\sqrt r`$ in the [split estimate](independent-tensor-orders-for-the-true-pair.md#from-many-overlapping-splits-to-one-exponential-estimate). For $`T\lt c_0 d`$ it bounds the signed average in magnitude by
```math
                       O(1)U_0 e^{T/2-c_0d}\le O(1)U_0 e^{-c_0d/2}.
```
On exceptional placements use just $`U_0`$. Choose $`\delta`$ small enough that $`\log U_0\le \min(1,c_1)c_0d/4`$ for large $`N`$. All terms then have exponentially small charge after averaging the same placements. The bound survives (1) since $`n^{1-\xi}=o(N)`$. The rest of the [comparison](independent-tensor-orders-for-the-true-pair.md#applying-the-bound-to-the-genuine-input), including the counting error, low-degree squares, address law and all two-copy inequality gates, is unchanged.

## Principal determinants need no shuffle

For a principal determinant, pair the row and column of each selected index in its skew embedding. They are in the same group. Regrouping now moves **pairs** past pairs so the shuffle sign is one. In the normalization step one can use an arbitrary singular value decomposition of $`M`$, then use one extra selected row and column pair per singular value exceeding one. In detail, replace a singular value $`s\gt1`$ by the contraction
```math
           \begin{pmatrix}t&c'\\-c'&t\end{pmatrix},
                 \qquad t=1/s,\quad c'=\sqrt{1-t^2}.
```
Apply the two singular bases to the original rows and columns only. The Schur complement gives $`M`$ with the stated scale on every principal selection. Then use the interleaved skew embedding. This keeps all selection pairs together.

Consequently one split containing every edge suffices. No random placement is needed. In the small cross case (2) pairs directly with $`F`$ at cost $`U_0 e^{T/2}D^{-d/2}`$ by the orthogonality of distinct logical characters in row and column space. The large cross estimate is unchanged.

Use this simpler proper old formula. Keep the lifted graph, both symbol lists and all the separate complete flag gates, **without** selectors. At each vertex compute flags for the full incident tuple on each side. For each forbidden tuple include the ternary clause
```math
           \neg g\lor\neg f_{\rm left}\lor\neg f_{\rm right}
```
on the corresponding two flags. At $`g=0`$ pin all raw symbols to zero, with their flags and helpers still computed by the gates. Pin extra padding names and use full proper padding. With $`g=1`$ the checks are inconsistent, so the real word is unique. In the proof sector take $`g=1`$, use arbitrary symbols and compute the flags correctly. The only possible violations are those just described. Use fillers pinned only at $`g=0`$ for the address measurements as before. This proves the determinant conclusions also on these fixed formulas, with the same statements about the old and printed comparisons.

## The same old formula with two-bit selectors

Allow an index of a diagonal matrix to be selected by the XOR of two bits. On the last old family we can now attain **counting norm squared one** with polynomially many terms. Each term has price one and reads each bit constantly often.

At $`g=1`$, order the vertices. The odd total of the failure bits on the **raw symbols**, irrespective of all gate assignments, gives
```math
                    1=\sum_v B_v\prod_{u\lt v}(1-2B_u).
```
This telescopes because the full product is minus one. For each vertex and each assignment of its local raw symbols, helpers and flags with $`B_v=1`$, at least one local gate clause or the applicable flag clause is violated. Select the first such clause, including actual padding bits in the local test. The number of tested bits is bounded by an absolute constant. This gives a disjoint list of cubes per vertex for $`g B_v`$, each cube implying its selected physical violation. Multiply it by the prefix sign in the display.

At $`g=0`$ first test the pins, then the gates in order. Partition the wrong words by the first mismatch with the forced assignment. Every part is a cube implying a specific violation, splitting for padding if needed. Any unconditional padding pins can instead be checked first for both values of $`g`$, using the earlier argument only where they pass. On inactive assignments only the genuine word remains uncovered.

Cube indicators use zero diagonal entries selected on a mismatch. The prefix sign is linear signs times a product of signs $`(-1)^{ab}`$ at disjoint pairs of bits. Indeed internal edges occur twice in the exponent, and a boundary edge occurs once. For each remaining pair use three diagonal entries with factors
```math
                    \mathrm i^a\,\mathrm i^b\,(-\mathrm i)^{a\oplus b}
                         =(-1)^{ab}.
```
This is where the second input is used. Constant signs are harmless. Every term has an efficient Walsh sum by multiplying the sums of its one- and two-bit factors, with the cube pins included. Even a long inactive cube uses at most one test per bit once redundant conditions are removed. The residual $`f`$ is exactly the indicator of the old word. Its Walsh sum at $`P`$ is $`(-1)^{P\cdot x}`$. Multiplying by the proposed sign, restoring any known affine offset, gives mean one at the genuine reading and zero at an independent uniform proposal. This uses a known description of the constructed formula. Nothing here provides such a decomposition on arbitrary old formulas. In particular the [separate quadratic-sign obstruction](approximating-the-real-pair-with-quadratic-signs.md) uses a different lift.

## Checks and scope

[The finite script](../experiments/a_principal_minor_on_the_old_measurement.py) checks 180 complex block identities including the doubled Pfaffian signs and 126 principal selections. It includes the asymmetric two-index check. On a proper miniature take three failures with charges $`0,0,1`$ and edge values $`ab`$ and $`s+t`$. For each of two physical signings of the 66 clauses the 46 terms were checked on every one of the 65,536 inputs. Each signing has 512 inputs with a negative term and unique word 8821 or 40688 respectively. All 257 measured masks per signing agreed with the genuine sign, including the zero mask. These checks exercise the identities and cancellation. The graph and asymptotic estimates are written proofs, using the earlier [Lean check](../lean/AveragingTheSplitNoiseWidths.lean) of the strip averaging step.

Even a matrix with bounded entries can have exponentially large price. For instance $`2I`$ of order $`n`$ costs $`2^n`$, attained on the full selection. Rescaling can erase the usable signed advantage. No general control of the cost or conversion of a successful sampler to this form is known. A direct reader can use the inactive assignment when given the old layout. The class question remains open.
