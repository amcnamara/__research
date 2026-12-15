# Which noisy parity examples can answer a public witness question?

For a logarithmic cap on the number of witnesses, returning **any verified witness** from passive forced replies is equivalent to the same task on a restricted class of noisy parities. Both receivers get the **same signed formula**. The parity can have one odd tag and several raw differences between solutions. It need only have appreciable correlation with the true signed response under the original history law at one width. Only $`O(\sqrt{\log n})`$ extra raw masks can then occur.

There are two separate reasons for the restriction. Every compatible direction has nonzero correlation at every width that can hold it. But the largest of these correlations can be superpolynomially small. Conversely one can discard all sufficiently small correlations together in the [forward reduction](recovering-a-passive-parity-as-the-number-of-witnesses-grows.md). Neither direction of the equivalence tests a hidden correlation or uses an answer at a chosen history.

## Input and guarantees

Use the [passive experiment](passive-parity-examples-with-the-verifier-in-view.md#what-the-receiver-gets). A public proper ternary formula has $n$ source names, including all verification and auxiliary names in that formula. Its distinct solutions $`x_i`$ are indexed by $W$, where $`1\le M=|W|\le K`$. A fixed logarithmic cap $K$ suffices. Assume the odd power-sum tag $E$ of length $D$ decodes through the largest odd integer at most $K$, as already true for sufficiently large $n$. In particular different odd subsets have distinct tag sums.

The width indices are independent and uniform below $`q=2^{\lceil\log_2(n+2)\rceil}`$. Use width zero when the second index is below four and the first index otherwise. Keep all $`q-1`$ uniform binary affine rows including the inactive ones. At width $m$, write $`R=[a\mid A]`$ for the first $m$ and $`\bar x=(1,x)`$. Exactly the solutions with $`R\bar x_i=0`$ survive. The full $D$-bit mask $h$ and the polarity $z$ are independent uniform. Define $`g_m(h,R)`$ to be zero if there are no survivors or their tag parities disagree. Otherwise it is their common sign $`(-1)^{h\cdot E(x_i)}`$. Write $`p=\Pr[g_m\ne0]`$ over all widths.

The two input promises are as follows. In both, observations are independent. Running time and observations are charged on every trial, and candidates are checked against the original clauses.

1. **Passive replies.** The receiver gets ordinary histories and one reply $b$ each. The guarantee is $`\mathbb E[(-1)^{b+z}g_m]\ge pc`$. Replies on dead and flexible histories are unrestricted.
2. **Noisy directions.** At a specified $`0\le r\le m\lt q`$, each example supplies a uniform mask $h$, independent uniform $n$-bit columns $`G_1,\ldots,G_r`$, and the bit

```math
 h\cdot e+\sum_{j=1}^r G_j\cdot y_j+\nu.
```

Here $`e=\bigoplus_{i\in U} E(x_i)`$ for a nonempty odd subset $U$, and $`y_1,\ldots,y_r`$ are independent vectors in the binary span of pairwise solution differences. Neither the direction nor the witnesses are given. The noise bits $`\nu`$ are identically distributed and independent across examples and of all masks, with $`\mathbb E(-1)^\nu\ge\eta\gt0`$. The true overlap promise is

```math
 |\widehat g_m(e,P_Y)|\ge\delta,\qquad
 (P_Y)_{j,\cdot}=\begin{cases}(0,y_j^\top)&j\le r,\\[0pt]0&j\gt r.\end{cases}
```

Use the zero matrix for no extra columns. Hats are normalized Walsh coefficients over **all** mask and active affine row bits, including the constant column. In particular $`\widehat g_m(e,P)`$ is the expectation of $`g_m(h,R)(-1)^{h\cdot e+\langle R,P\rangle}`$, where the matrix pairing is entrywise.

The equivalence is for polynomial costs at every inverse-polynomial lower bound on the biases and overlap, allowing polynomial changes to these parameters. Either randomized classical or quantum processing of the classical observations is allowed. An efficient learner for these parities or a usable supplier of passive replies for arbitrary formulas remains missing. On a negative formula neither promise requires successful recovery. Cap both algorithms and reject every candidate failing the public check even off promise.

## One ordinary history from one noisy example

Draw both indices, all affine rows and $z$ independently with their original laws. Use the example's $h$. If the drawn width equals the specified $m$, replace the first $r$ coefficient rows of $A$ by the independent columns of $G$, transposed, leaving their constant bits intact. Return the noisy label plus $z$ and a trial flip. On every other width, return a fresh fair bit. The example is spent in either case. The history law is exact, including row repetitions, rank failures, unused entries and both signs.

One fixed choice of the flip across a trial gives conditional signed agreement at least

```math
 \frac{w_m\eta|\widehat g_m(e,P_Y)|}{p}\ge\frac{\eta\delta}{36},
 \qquad w_m=\frac{q-4}{q^2}+\frac4q1_{m=0}.
```

This uses $`w_m\ge 1/(2q)`$ and the [unconditional force bound](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced) $`3/(32q)\le p\le18/q`$. Run the two choices as separate capped trials with fresh samples and verify each output. Randomizing a fresh flip per example would destroy the correlation. With a supplied column of right-side coefficients $w$ as in the previous calculation, use $`P=[w\mid Y]`$ on the first $r$ rows and add $`\sum_{j=1}^r a_jw_j`$ to the reply. The same argument applies.

## Nonzero at every compatible width

For $`T\subseteq W`$, put $`V_T=\mathrm{span}\{\bar x_i:i\in T\}`$ and $`d_T=\dim V_T`$. Write $`P\subset V_T`$ as shorthand for every row of $P$ belonging to that span, allowing equality. For the odd tag sum $e$ indexed by $U$,

```math
 \widehat g_m(e,P)
 =\sum_{\substack{U\subseteq T\subseteq W\\[0pt]P\subset V_T}}
   (-1)^{|T|+1}2^{1-|T|-m d_T}.
 \qquad (1)
```

Indeed the [two-product expansion](recovering-a-passive-parity-as-the-number-of-witnesses-grows.md#two-products-test-force) picks just this $U$ on averaging over $h$. To annihilate all augmented words in $T$, each row must lie in $`V_T^\perp`$. Its Fourier coefficient at a row frequency is $`2^{-d_T}`$ inside $`V_T`$ and zero outside by pairing with a translation. Multiply over the independent rows. This calculation includes all signed residual relations. It does not model dependent words by independent survival events.

If $`P\subset V_W`$, multiply (1) by $`2^{M-1+m d_W}`$. Exactly one summand is odd, the full set. Each proper subset has at least one more factor of two because its size is smaller and its dimension no larger. Thus

```math
 |\widehat g_m(e,P)|\ge 2^{1-M-m d_W}.
 \qquad (2)
```

This covers every mixed direction of the earlier reduction. Its right-side bit in each row is precisely the parity of the number of solution words used in that row. At the first fitting width $`m=r`$, (2) is inverse polynomial for all ranks if $`K=O(\sqrt{\log n})`$, and at constant rank even for $`K=O(\log n)`$.

### Four-point comparison

Let $`t=2^{-m}`$. For affinely independent points use the unique coordinates of the rows of $P$ on the augmented solutions. Let $a$ now denote $`|U|`$ and $d$ the number of indices outside $U$ used in any row. The expression (1) is

```math
 2^{1-a}t^a(-t/2)^d(1-t/2)^{M-a-d}.
 \qquad (3)
```

Every term must contain the $a$ chosen points and those $d$ extra points. Sum freely over all remaining points. For the plane on words $`(0,1,2,3)`$ and $`|U|=3`$, the two terms give $`t^3/8`$ for every compatible direction. For a singleton $U$, take the row rank $r$ modulo the selected augmented point. At ranks zero, one and two the values are respectively

```math
 t-\tfrac32t^2+\tfrac58t^3,\qquad
 -\tfrac12t^2+\tfrac58t^3,\qquad
 \tfrac58t^3.
```

Every triple spans the plane. At rank one there is also precisely one allowed pair. At rank zero every superset contributes.

Use first tag $`E(0)`$ and all three other augmented words as rows, then add the first such row to the other two. This normalizes the right side to $`(1,0,0)`$ and preserves both row spans. At width three the plane gives $`5/4096`$ before the trial flip. The independent quartet $`(0,1,2,4)`$ gives $`-1/32768`$. A universal orientation chosen from rank and width alone misses one sign here.

## Remove small overlaps before asking for a learner

The following proof lets us use only the stated inverse-polynomial overlap promise. It never supplies a table of good frequencies.

For each width, the total absolute sum of the transform of $`g_m`$ is at most $`2^M-1`$. In (1) the factor $`2^{-m d_T}`$ sums to one over its allowed matrices. There are $`2^{|T|-1}`$ odd subsets paired with weight $`2^{1-|T|}`$. The triangle inequality over nonempty $T$ gives the claim.

Set $`B=2^K`$ and $`\alpha=3c/(32q)`$. Some width has $`\mathbb E[f_m g_m]\ge\alpha`$, where $`f_m(h,R)=\mathbb E[(-1)^{b+z}\mid m,h,R]`$ integrates out all remaining variables. Work at such a width for the proof. With $`\delta=\alpha^2/(4B)`$, the scalar product on frequencies with $`|\widehat g_m|\lt\delta`$ has absolute value at most $`\alpha/2`$. Indeed Parseval gives $`\sum\widehat f_m^2\le1`$, and on this part $`\sum\widehat g_m^2\le\delta B`$. Apply Cauchy–Schwarz. Only this analytical step uses a cutoff on the unknown transform.

### One representative with no constant column

Fix an odd tag frequency $e$ and let $`x_*=\bigoplus_{i\in U}x_i`$. This word may fail the source formula. Every $`V_T`$ in (1) contains $`\bar x_*=(1,x_*)`$. Add this augmented word to each row of $P$ that starts with one. The rows now start with zero and their last $n$ positions span a space with some ordered basis $`y_1,\ldots,y_r`$. These are differences or sums of differences of solutions. For a fixed choice of basis let $Y$ have these rows, and put $`Y_0=[0\mid Y]`$. The entire class of raw frequencies is

```math
 P=L Y_0+v\bar x_*^\top,\qquad
 L\in\mathbb F_2^{m\times r},\quad \mathrm{rank}(L)=r,\quad
 v\in\mathbb F_2^m.
 \qquad (4)
```

The first column of $P$ determines $v$ and the remaining coordinates after subtraction determine $L$ uniquely. Conversely every such pair gives that space. These classes partition the frequencies for $e$. The coefficient of $`g_m`$ is constant across a class, because the rows satisfy exactly the same span tests in (1). The coefficient of $`f_m`$ need not be constant.

The retained scalar product therefore sums each true coefficient times the size of its class times the **average** reply coefficient there. Its value is at least $`\alpha/2`$, and the corresponding sum of absolute true coefficients with class sizes is at most $B$. Some retained class has reply average of absolute value at least $`\alpha/(2B)`$. Its representative is $`P_Y`$. Moreover each contributing $`V_T`$ contains the independent rows of $`Y_0`$ and the additional augmented word $`\bar x_*`$. By (1),

```math
 \delta\le|\widehat g_m(e,P_Y)|\le B2^{-m(r+1)},
 \qquad r\le m,\qquad m(r+1)\le\log_2(B/\delta).
 \qquad (5)
```

For the logarithmic cap and inverse-polynomial bias this forces $`m=O(\log n)`$ and $`r=O(\sqrt{\log n})`$.

### Realizing the average without the hidden basis

Try every pair $`(m,r)`$ allowed by (5) and both signs. For each output example, take a fresh ordinary observation. If its width differs from $m$, output a fresh uniform mask of the requested length and a fair bit. Sample $L$ as independent uniform binary entries. If deficient, make the same replacement. Otherwise sample a fresh uniform $m$-bit vector $v$. With $J$ embedding a raw word into the linear mask positions, output

```math
 \big(h+J(A^\top v),\,A^\top L\big),\qquad b+z+a^\top v+\text{trial flip}.
```

This is precisely the public operation needed for (4). Taking the inner product with the unknown $`(e,Y^\top)`$ and adding the label gives the raw test at $P$, with the chosen flip. The shifted mask is uniform even given $A$ and both selectors. Given the selectors, the other columns are jointly uniform by full rank of $L$ and uniformity of $A$. The full-rank probability is $`\prod_{i=0}^{r-1}(1-2^{i-m})\ge1/4`$. Indeed the largest missing factor costs at most half and the remaining deficits sum to less than half. With $`w_m\ge1/(2q)`$, some stream thus has positive direction coefficient at least $`\eta=\alpha/(16qB)`$.

Grant the [passive heavy-coefficient projection](removing-the-seed-from-passive-replies-on-two-satisfying-words.md#turning-a-useful-coefficient-into-the-promised-noise-model) using [Feldman, Gopalan, Khot and Ponnuswami, full version Lemmas 1–2 and Theorem 8](https://cs.nyu.edu/~khot/papers/hs-parity-monomial_SIAM.pdf#page=10). Apply it after the mask conversion. It preserves a particular heavy direction and with suitable probability makes the samples close to that direction with independent errors. Thus it suffices that the receiver solve the independent-noise promises **only for the retained directions**. The projection need not recognize which directions those are.

With a cap of $H$ examples and success at least two thirds on the promise, use $`O(H^2)`$ independent capped receiver calls per stream, at most $`O(H^3)`$ original observations per stream. Try at most $`q(q+1)`$ streams including both signs, fewer using (5). Charge all rank failures, wrong widths and unsuccessful projections. On the reverse path charge one independent example per history and two capped orientations. All matrix operations, fresh coins and verification work cost polynomial time. Charge the public input once, the prefix on each observation, and $`8\binom N3`$ positions per full signed layout on $N$ body names when printing both trials. The supplied stream and the replacement stream can have different answer laws. Only the specified bias guarantee is transferred.

This proves the equivalence. In particular, a solution of arbitrary parity learning with independent classification errors would suffice in the forward direction. The reverse applies to returning any verified word on this restricted public family. It gives no arbitrary parity learner.

## The square-root rank can be necessary for these views

Take the zero word and $r$ unit words on the first $r$ of $`n\gt r\ge3`$ names. Enforce at most one active bit by negative pairs with both signs on one spare name. Pin the rest to zero with all four signs of two distinct first names. This is a proper ternary source and direct clause inspection immediately gives the zero solution.

Use $`e=E(0)`$ and the $r$ unit directions. With $`m\ge r`$, (3) gives absolute overlap exactly

```math
 2^{-r-m(r+1)} .
```

Even the first fitting width gives only $`2^{-r(r+2)}`$. At logarithmic $r$ this is smaller than every inverse polynomial. Nonvanishing cannot guarantee the larger unrestricted promise for these injections.

On the other hand choose $`r=\lfloor\sqrt{\log_2 n}\rfloor`$ and use only width $`m=r`$. Reply with $`z+h\cdot E(0)+r+\sum_{j=1}^r A_{jj}`$ modulo two there, and fairly elsewhere. The forced agreement is at least $`2^{-r(r+2)}/36`$, inverse polynomial. At any smaller number of extra columns every fixed view in the forward construction has exactly fair replies. Condition on the selectors and constants, even allowing the receiver to keep them. The shift leaves the first bit of $h$ unchanged. A nonzero vector orthogonal to all selected columns of $L$ exists. Add it to a column of $A$ indexed by a nonzero coordinate of the vector and compensate in $h$ to keep the shifted mask fixed. This preserves the view and flips the trace bit. The map is an involution. This comparison allows only selectors independent of $A$ and the designated mask shift. Full inspection of $A$ reveals its trace.

## Verification

[The checker](../experiments/turning_a_noisy_parity_direction_into_one_passive_answer.py) at `d1a45307c` compares (1) to full Walsh transforms of the actual survivor signs at all widths through three, including every mask. It checks the orbit counts by generating every independent frame and every shift. Across all eight widths, the formula agrees with the two closed expressions on 280 plane and 832 independent choices of odd subset and quotient space. At width three, deliberately reversing replies on some matrices breaks symmetry within twelve retained classes on each source. The discarded scalar products are $`1731/1048576`$ and $`9711/8388608`$ respectively. The retained averages still meet the guarantee.

The rank-three example with mask $`(37,3,0,4)`$ enters the active affine rows $`(6,0,8)`$, leaving $`(5,1,11,12)`$ untouched. Both orientations and polarities pass the predicted signed gates. The separate normalized checks cover both signs and a negative source, with 416 expected successes in 2,688 complete signed trials. Unit-vector sources through nine active names match the overlap formula. These checks use actual prefix pins and the signed verifier. They do not simulate an efficient learner.

[Lean 4.19](../lean/NoisyDirectionOverlap.lean) checks `NoisyDirectionOverlap.distinctTop` and `discarded`, respectively the odd-summand argument after scaling and the small-coefficient estimate. From the adjacent Mathlib checkout run `lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/NoisyDirectionOverlap.lean`. Both use `propext`, `Classical.choice` and `Quot.sound`. The other arguments are mathematical proofs.

The closest local controls are the [three-word reverse injection](removing-public-hash-rows-from-passive-replies-with-three-witnesses.md#independent-classification-errors-and-the-converse) and [the rank-three failure of a two-column view](recovering-a-passive-parity-as-the-number-of-witnesses-grows.md#a-rank-that-cannot-just-be-discarded). Searches also covered spectral norms, heavy parity, rank-metric orbits and linear invariance testing. [Economical Sieve, STACS 2026 Lemma 8](https://drops.dagstuhl.de/storage/00lipics/lipics-vol364-stacs2026/html/LIPIcs.STACS.2026.30/LIPIcs.STACS.2026.30.html) uses queries to a Boolean truth table. Here the receiver has only passive observations and no oracle for the true forced sign. The independent-error projection is granted. The change is the joint test of the true and observed spectra, with every used direction realizable by one ordinary history. General SAT and the implication under $P=BQP$ remain open.
