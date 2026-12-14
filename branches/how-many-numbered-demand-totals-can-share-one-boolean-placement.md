# How many numbered demand totals can share one Boolean placement?

**There are growing marked inputs with $n$ groups of 133 sites for which every fixed list of $c n$ verified integer counts survives the wrong marker, for an absolute $`c>0`$.** A single Boolean placement meets all the requested residues and attains all those totals. Weights in the fixed list are unrestricted. In the other direction $O(n)$ fixed counts suffice. Each prime by itself has a placement even with all of its rows imposed.

There is also an **online** obstruction. With polynomially many literal terms per count, even an adaptive choice of counts needs $`\Omega(n/\log n)`$ questions. This order is sharp when the test requires an exact Boolean placement. The lower bound allows arbitrary tests of joint attainment after each answer, including all uncharged linear combinations of the answers. It comes from an existence argument with high probability over two small-rate random kernels. The constants in this argument are very conservative. A separate 110-group example certifies four simultaneous counts directly.

This is a lower bound on a way of certifying exclusion. The two printed signs are easily distinguished from the construction data. No hardness of the marker decision from a written input follows.

## The rule being priced

Grant the tuple of raw demand bits, their orientations and groups and the [two complete affine spaces on the same names](one-bounded-integer-from-the-numbered-cubic-syndrome.md). Also grant the exact signed intervals for the real test. A **placement** is a Boolean setting of the demand bits satisfying all these intervals. A count requests the integer value of an affine form on these bits. After a known additive shift this is a sum of literals with repetitions. For each prime at which its coefficient vector is in the projected row space, the corresponding residue is required, including the actual affine offset. Rows of either prime alone are allowed. Multiples of fifteen can read arbitrary integer data without imposing a residue on the underlying smaller form.

Here a fixed list always means a list fixed before any answers, even if chosen after reading the input. The questioner can choose counts using all information on the input. It refutes a marker by forcing a transcript of answers for which no placement realizes all values and all requested residues. Thus every stage can test exact joint attainment at no extra cost. There is no need to charge a derived comparison such as [the test at height thirteen](which-linear-comparisons-exclude-the-four-numbered-pairs.md#exact-attainment-after-the-same-two-coordinate-tests). It holds on the very same placement. Asking for an additional independent value is another question. Placements consistent with a prefix need not be the same on different continuations. The online strategy must select the next answer before seeing the continuation.

This strengthens the real test on our inputs, since [every placement has an exact witness for the real equations](two-missing-residues-after-every-single-count-passes.md#what-is-tested). The lower bound does not charge or constrain an independent proof that no placement satisfies **all** projected rows. Permitting that proof as a test at a leaf would remove the problem being studied.

## The two charges

For $q=3,5$ let $`G_q`$ have $n$ columns, let $`K_q`$ be its row space, and print a basis $`A_q`$ of $`C_q=K_q^\perp`$. The needed property of the two kernels is

```math
 \text{for every }u\in K_3,\ v\in K_5
 \text{ there is an }i\text{ with }u_i=v_i=0. \qquad (1)
```

Write $`z_i`$ for the number of positive sites in group $i$ minus sixty. Independent banks of sixty tokens of each polarity leave all integral excesses $`0,\ldots,13`$. At sign $`\kappa`$ and trial $`\beta`$ print

```math
                 A_q(z+(\beta+\kappa)\mathbf1)=0
                  \quad\text{over }\mathbb F_q .                 \qquad (2)
```

For the true trial use $`z_i=13\kappa`$ everywhere. At the opposite trial the separate choices two and four work at three and five, respectively. A joint choice would give the two kernel words $`z+\mathbf1`$ reduced at the two primes. By (1) some excess plus one would be divisible by fifteen, although it lies between one and fourteen. Conversely a pair of kernel words with no common zero would give an admissible excess at every position by taking the representative from one to fourteen of the combined residues and subtracting one. Thus (1) is exactly the obstruction.

### Numbered realization and costs

In [Dense](../experiments/dense_checks_on_numbered_demand_intervals.py), form a block of the 133 signed sites and the two sign inputs $`\beta,\kappa`$. Its length 135 is a multiple of both primes. Positive coefficients repeat the block. Negative coefficients repeat its literal complement, which negates the contribution modulo the prime. Coefficients are centered before printing. Each check becomes a sequence of the [ordinary linked shifted tori](searching-for-a-shared-signed-row-can-be-harder-than-reading-the-marker.md) with fresh internal names. The constant sixty vanishes. Successive equal and opposite links cancel, and any zero total permits filling the links in order. The two sign inputs occur in every block with their actual signs. Reordering and complementing raw site names changes the affine constants as well.

Thus the field rows on the priority tuple contain (2). To see equality, every solution of (2) at that prime can be lifted at the group level with excesses between zero and $q-1$. All permutations of the prescribed positives within each group are possible. Use the actual banks and solve the shifted modules at that prime. With independent moving defects in the other modules, [the field and binary local extensions](which-single-integer-counts-can-exclude-a-demand-trial.md#growing-rank-at-the-two-marked-signs) apply, with at least sixty available sites on each side. The two-site exchanges force a constant coefficient within each group after orientation. Varying the group residues through the affine space gives exactly the row span and constants in (2). Independent defects in both fields give the real witnesses for all interval placements. On the true trial both sets of shifts solve simultaneously and the honest placement lifts to a full word. These arguments use the earlier numbered construction and its projection hypotheses.

There are at most $2n$ check rows and $O(n^2)$ base variables and clauses. All subsequent [numbered regular checks and padding](one-bounded-integer-from-the-numbered-cubic-syndrome.md#what-the-input-determines) have size polynomial in $n$. The logarithm of the written size is $`O(\log n)`$. The true word lifts at the prescribed one-eighth radius. Because a wrong-mark assignment is impossible, the [protected difference bound](searching-for-a-shared-signed-row-can-be-harder-than-reading-the-marker.md) applies. Using actual token placements and defects in both fields at the other sign still gives a binary linear lift. Its difference from the honest one witnesses a marked kernel direction. The lower bounds price **counts on the demand tuple**, even if the questioner is given the exact grouping and the full projection. Other coordinates and proofs outside this interface can be informative.

## Fixed lists by exact character bias

Here and below use $`S=\{0,\ldots,13\}`$ with uniform independent entries $`Z_i`$. Fix one placement per $`z\in S^n`$ by taking the first $`60+z_i`$ sites positive within group $i$, then translating back to the raw orientation. A certified row at a prime becomes one linear constraint on $z$ in that field. There may be arbitrary integer lifts at different raw sites.

For $`a\in C_3,b\in C_5`$ define the character frequency
$`\theta(a,b)=a/3+b/5`$ in the torus $`(\mathbb R/\mathbb Z)^n`$. Write $`e(t)=\exp(2\pi\mathrm i t)`$. For the wrong trial we want the character $`e(\theta\cdot (Z+\mathbf1))`$ to equal one. A nonzero coordinate of $`\theta`$ corresponds to the union of the two supports, and the average at that coordinate is exactly $-1/14$, by summing over the fourteen nonzero residues.

This is the character expansion behind [Gowers and Karam, arXiv:2306.00747v1, Proposition 2.4 and the proof of Proposition 5.1](https://arxiv.org/pdf/2306.00747v1#page=15), also used for the prime case in [Karam, arXiv:2405.04391v1, Proposition 1.2](https://arxiv.org/pdf/2405.04391v1#page=3). The single-prime statement alone does not treat the same excess in both fields. The exact factor here will also matter for the small test.

Let $H$ be the subgroup of characters generated by all requested prime constraints, including the separate prime factors. For any subgroup write $`L_H`$ for simultaneous satisfaction of its characters. The sum of all characters in $H$ is $`|H|`$ on $`L_H`$ and zero off it, by translation within $H$. Thus if the minimum nonzero support in either check space is at least $d$ and there are $t$ questions,

```math
 \left|\,|H|\Pr(L_H)-1\,\right|
 \le (|H|-1)14^{-d}\le(15^t-1)14^{-d}.                 \qquad (3)
```

In particular $`t\le d/2`$ works. One actual placement then answers all of the questions. This includes different integer representatives of the same modular equation. If instead one wants a fixed refutation, ask for every group count multiplied by fifteen, and all the rows of (2). The first $n$ counts force integral group counts even on the real image. The others would force the forbidden joint assignment. This proves the matching linear upper when $d$ is linear.

## Existence and generation

Independently draw the two $`r\times n`$ matrices with uniform entries, where $`r=\lfloor n/100\rfloor`$. Use $`\delta=2^{-18}`$. The following events have exponentially small total probability.

* A row dependence in either matrix costs at most $`\sum_q q^{r-n}`$.
* For fixed message vectors, the two words have a common zero at a given position with probability at least $1/15$, independently across positions. A union bound for failure of (1) gives $15^r(14/15)^n$. This tends to zero because $`15(14/15)^{100}<1`$.
* There are at most $`2^{n/512}`$ words over fifteen symbols within Hamming distance $`\delta n`$ of a given word. Indeed weight the binomial sum by $`x=2^{-14}`$ and bound it by $`x^{-\delta n}(1+14x)^n`$. Use $`1+u\le 2^{2u}`$ for $`u\ge0`$. Each fixed nonzero word at prime $q$ belongs to $`C_q`$ with probability $`q^{-r}`$. Thus a union bound gives minimum nonzero support greater than $`\delta n`$ with high probability.

The stronger online property proved next holds in the same random experiment. This gives existence at every sufficiently large size and a polynomial sampler of matrices good with high probability. It does not give a deterministic polynomial certificate that sampled matrices have these properties.

There is a weaker **deterministic** option for unbounded fixed lists. On $m$ groups build the two matrices with just the three properties above in $`2^{O(m)}`$ time. Reveal a pair of columns at a time, minimizing the conditional expected number of bad messages, message pairs and sparse words. A dependence or missed common zero already defeated by a column contributes zero. Otherwise use the one-column probability raised to the remaining length. For a sparse word the conditional chance of orthogonality is $`q^{-r}`$ if any of its nonzero columns remains, and otherwise is the directly checked indicator. Enumeration of candidates and all events has the stated cost, with rational arithmetic of polynomial bit length. The initial sum is below one for large $m$. By averaging it stays below one and the final sum is integral. Take a direct sum of $2^m$ copies. This gives polynomial generation at $n=m2^m$, preserves (1) and has distance greater than $`\delta m`$. All fixed lists of order $`\log n`$ up to the resulting constant survive. This construction will not support the stronger online conclusion. A reader given the blocks can pack one entire contradictory block into a polynomial number of terms and use the two-question attack below.

## Adaptive counts

For a count of signed integer weights on the raw sites let $W$ be the sum of their absolute values. Ignore constant questions. Price the question by $`b=\lceil\log_2(2W+1)\rceil`$. This is a bound on the bits needed to state the raw answer after removing known constants. It charges the available range even if the current transcript already rules out some values. In the unconditioned placement image the range length is at least $(13/133)W$. Indeed in each group a median $c$ of the oriented coefficients with thirteen appended zeros gives width $`\sum_i|w_i-c|+13|c|`$ by the [median identity](which-single-integer-counts-can-exclude-a-demand-trial.md#why-thirteen-controls-every-single-count). Apply the triangle inequality to the original 133 entries. No lower bound on conditional answer entropy is intended.

For all sufficiently large $n$, put

```math
 B=\lfloor n/2^{48}\rfloor,\quad K=256B,\quad T=\lfloor n/2^{40}\rfloor,
 \qquad R^2=n/2^{32}.
```

**Claim.** With high probability there is a reply strategy through total cost $B$. After every prefix, every further fixed list of up to $T$ additional counts, even of unbounded weight, has a common placement extending those answers. The placement for one list can differ from the placement for another. Neither the strategy nor the choice of placement needs to be computationally efficient.

### Which characters can affect a transcript?

On our fixed representatives of the placements, the $`j`$th count has the form $`F_j(Z)=c_j+\sum_i f_{ji}(Z_i)`$. No linearity of the individual functions is needed. For a transcript use the integer matrix $D$ with entries $`f_{ji}(1)-f_{ji}(0)`$. Its $`j`$th absolute row sum is at most $`W_j`$. Call a character close if its distance on the torus from the image $`D^\top\lambda`$ for real $`\lambda`$ is at most $R$. Distance is Euclidean after taking each coordinate difference modulo one in $`[-1/2,1/2]`$.

Write $E$ for the event of all exact answers on this path. For a character that is not close,

```math
 \left|\mathbb E\big[\mathbf1_E e(\theta\cdot(Z+\mathbf1))\big]\right|
       \le \epsilon=\exp(-2R^2/7).                            \qquad (4)
```

Indeed insert the integral of $`e(\lambda\cdot(y-F(Z)))`$ over the unit cube for equality of the integer answers to $y$. At a fixed $`\lambda`$ factor over $i$. The contributions of values zero and one differ in phase by $`2\pi u_i`$ for $`u_i`$ the reduced coordinate of $`\theta-D^\top\lambda`$. The other twelve terms have modulus one. The factor is at most

```math
       \frac{12+2\cos(\pi u_i)}{14}
       \le 1-2u_i^2/7 .
```

Here $`1-\cos(\pi u)\ge2u^2`$ on $`[-1/2,1/2]`$ by concavity of sine on the positive quadrant. Multiplication proves (4). The path itself may depend on answers because on a fixed path the equations specify the entire answer event.

### A uniform bound before the first question

For every possible matrix $D$ of budget at most $B$, let $H(D)$ be the subgroup generated by all close characters from $`C_3\times C_5`$. With high probability over the initial matrices **each prime projection of each $H(D)$ has dimension less than $`K`$**.

To prove it, suppose the projection has dimension at least $K$. Choose $K$ close characters whose components at this prime are independent. Round each coordinate of its corresponding $`\lambda`$ modulo one on a grid of size $`2^{36}W_j`$. This changes the torus point by at most $`t/2^{36}`$ in sum of absolute coordinate distances, for $t$ queries. The squared distance between the two images is at most $`t/2^{37}`$, since each coordinate distance is at most a half. Consequently the squared distance between the rounded image and the close character is at most $4R^2$. Rounding the image to the nearest fifteenth in each coordinate makes at most $`3600R^2<\delta n`$ errors relative to that character. A wrong rounding costs at least $(1/30)^2$. Each fifteenth identifies both prime components uniquely.

There are at most $`2^{(n+2)B}`$ choices of $D$ and its costs. The sequences of positive costs of sum at most $B$ take at most $B$ bits by composition counting. The $`W_j`$ take at most another $B$, and the integer entries take at most $nB$. The grid takes at most $37B$ bits per character. The Hamming ball above costs at most $n/512$ further bits in the logarithm of the number of choices. For each fixed independent $K$-tuple at one prime, all its vectors belong to $`C_q`$ with probability $`q^{-rK}`$. Independence here is of the vectors as linear forms on each random row of $`G_q`$. The union bound, including both prime choices, is at most

```math
       2^{1+(n+2)B+(37B+n/512-r)K}<2^{-nB/4}.
```

Use $`r\ge n/128`$ at these sizes. The union is over potential matrices and rounded points before seeing the two kernels. It therefore covers arbitrary dependence of questions on the input. This step is stronger than bounding the number of close characters for a fixed path. It bounds the **rank of their span**.

### Choose the next answer

After a prefix of $j$ questions and cost $`b_*`$, let $H=H(D)$ and maintain

```math
                |H|\Pr(E\cap L_H)\ \ge\ 2^{-j-b_*}.          \qquad (5)
```

Initially only the trivial character is close, by the minimum support bound and coordinate separation $1/15$. The empty history satisfies (5).

Upon receiving the next question, first enlarge $H$ to $H'$ defined using the new row of $D$ but **keep $E$ unchanged**. The old torus image is contained in the new one. Every newly added character outside $H$ was not close before. By summing (4) in the character expansion,

```math
 |H'|\Pr(E\cap L_{H'})
       \ge |H|\Pr(E\cap L_H)-|H'|\epsilon
       \ge \tfrac12\,2^{-j-b_*}.                             \qquad (6)
```

Indeed $`|H'|\le15^K`$, and even $`15^{K+T}\epsilon<2^{-2B-1}`$ by the chosen constants. The row itself is protected in this enlargement. If a prime residue is verified, the oriented coefficients are constant within each group at that prime, so its character frequency is the new row of $D$ divided by that prime, reduced modulo one. It is exactly in the new torus. Its prescribed value is precisely the normalization $`Z+\mathbf1`$ after subtracting the known raw offset. A question certified at both primes gets both guarantees.

Choose an answer maximizing the mass in (6) among at most $`W_{j+1}+1\le2^{b_{j+1}}`$ possibilities. This proves (5) at the next step. Positivity gives a single Boolean placement realizing **all** answers at that step. Every answer counted earlier remains fixed. At any prefix one can instead enlarge $H$ by the prime constraints of an arbitrary fixed additional list of length $T$. Its order is at most $`15^{K+T}`$, so the same calculation gives a nonempty extension, with no bound on those additional weights. This proves the claim.

There is a further safeguard against extracting an unpaid affine consequence of the exact answers. Any projected character constant on all placements at this transcript is constant on $E$. Its unnormalized correlation in (4) has magnitude $`\Pr(E)>\epsilon`$ by (5). Hence it was included and its constant must be one. In particular appending the equations of the raw answers to either entire affine field system cannot make that system inconsistent. An inconsistency would give a linear combination of the answers whose prime value disagreed with a projected field row. This does not test simultaneous Boolean feasibility of the two whole field systems.

### Where the price matters

For $`W\le n^{O(1)}`$ the strategy implies depth $`\Omega(n/\log n)`$. With exact Boolean placement required, an adaptive upper bound uses successive blocks of $`\Theta(\log n)`$ groups. Ask fifteen times a base-fourteen encoding of the positive counts. Subtract the known contribution of sixty per digit. Exact placement recovers all excesses in that block, and the weights have polynomial size even when written out as repetitions. Once all excesses are known, (1) gives a violated check found by direct evaluation. Ask for its count, which has a certified residue and cannot be attained with the previous answers. The cost in range bits over the path is $O(n)$. Without a magnitude restriction the first question can pack all groups and the second can expose a violated check. These upper bounds use exact Boolean attainment. A single packed equality on the real relaxation need not determine the digits.

The lower bound does not furnish a fixed unknown word answering all queries. It prices refutations by adaptive integer counts at one marker, even with exact comparison of the transcript. In particular a direct implementation of the marked sign test on a different representation is outside it.

## Finite discriminator

[The check at 110 groups](../experiments/check_common_zeros_against_four_numbered_demand_rows.py) takes 110 distinct normalized projective columns of dimensions five at three and four at five, using the public seed one in the [constructor](../experiments/dense_checks_on_numbered_demand_intervals.py). The dimensions are the verified ranks of the two $`G_q`$. There are 121 and 156 nonzero message directions. Every one of their 18,876 pairs vanishes together in at least one position and at most sixteen. Thirty pairs attain one. Zero messages are therefore covered as well. Distinct nonzero projective columns preclude check support one or two. Both bases contain a check of support three.

Here is why **any four** counts survive at this smaller size. In (3) the pure characters number at most $80+624$. For a fixed ternary component of weight three, no more than four nonzero quinary components can keep the union at weight three. This uses the elementary bound that a subcode supported on $s$ positions has dimension at most $s-2$, by dropping any two positions and using injectivity on the remaining ones. For a ternary component of weight four, at most 25 choices keep the union at most four. For weight three and union at most four, project the quinary subspace outside those three positions. If the kernel dimension is $`h\le1`$, the image has dimension at most $4-h$. Read that many independent coordinates of the image. An image of weight at most one has at most $1+4(4-h)$ possibilities, each with $5^h$ preimages, for a total at most 65. There are at most 80 nonzero ternary components. Overcounting by the successive cumulative bounds gives a normalized error at most

```math
     \frac{80+624+80\cdot4}{14^3}+
     \frac{80+624+80\cdot65}{14^4}+
     \frac{15^4-1}{14^5}=\frac{213}{343}<1 .
```

This proves the fixed-list comparison by actual check ranks and supports. It makes no quantitative online assertion at just 110 groups.

### Verification

* `22b351ac`. For **each** sign the checker streamed the indexed base printer, with 14,630 demand sites, 3,785 shift packets, 11,234,842 named bits and 131,567,638 satisfied ternaries. It relabels the signed templates and checks all literals on the assigned word. At each trial and sign the sparse packet law spans the intended 105 and 106 rows with their actual constants. The modular packets account for 71,063,780 clauses. The base diagonal count is 943,443,150. The [indexed padding formula](../experiments/split_order_five_clusters_for_one_weighted_count.py) gives 2,841,564,540 variables, 8,622,556,732 clauses and 66,041,026,204 labels at scalar degree 42. The positive demand sites then run from 1,243 through 732,693 in steps of fifty. The added variables can all be set to zero. Reverse containment for the field projection and the subsequent regular matrix transfer use the preceding proofs. The large padded files were not generated.
* [Online arithmetic and packing](../experiments/check_adaptive_integer_replies_and_a_packed_attack.py), `9a282ffc`. On both sets of numbered sites, four groups per packet use 28 answers to expose the excesses, and unrestricted packing uses one. Each is followed by the violated check on the opposite trial. The checker also verifies the numerical exponents by rational arithmetic. In a separate three-variable control, answering fifteen times the sum of the excesses by an unconditioned mode gives 285 or 300. Neither survives asking the unscaled sum next. Imposing the newly visible character first gives 180 with 91 placements. Adding the second direction leaves seven. A final independent requirement is impossible. The control verifies the character sums exactly by reduction modulo the fifteenth cyclotomic polynomial. The large random-matrix assertion follows independently by the union bound.
* [JointDemandReply.lean](../lean/JointDemandReply.lean), `029b21a4`. The declaration `noJoint` assumes the common-zero condition on the two supplied images. It checks the implication for bounded excesses. The declarations `actual` and `separate` check the two signs and prime controls. The declaration `chooseReply` proves the largest-class step from a lower bound on mass, on scaling to integer counts. This does not formalize the Fourier or probability estimates. Lean 4.19 with `--trust=0 -DwarningAsError=true` passed from a clean signed archive. The axiom reports use at most `propext`, `Quot.sound` and `Classical.choice`. Both Python checks passed with NumPy and `python3 -Bu` from their respective clean signed archives.

The earlier [thirteen and fourteen free demands](one-bounded-integer-from-the-numbered-cubic-syndrome.md) use one common sum. Here the free width stays thirteen **in every group**, and the two genuine affine spaces can impose far more than any short list of common sums. The obstruction is to short lists on the same tuple. It does not address unrestricted proofs using the matrix or construction of an address pair from an arbitrary SAT formula.
