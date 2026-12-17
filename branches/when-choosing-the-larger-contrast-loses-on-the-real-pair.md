# When choosing the larger contrast loses on the real pair

December 17, 2026. BIAS, family 947, r1875.

Use [the same one-bit reply and two scores](one-old-reply-to-a-choice-of-affine-rows-on-the-measured-address.md) with no other old communication. An old processor has a proper unique source with its uniform independent polarity flips on the old clauses alone. The receiver has the rest of the generated input. Fix the physical layout independently. Charge every bit toward the old side, including visible timing, to a cap $s$. Its sole answer goes to the receiver, who chooses the physical parity with a correction on at most a fixed $h$ positions. As in the [preceding communication bound](the-price-of-choosing-which-old-bits-to-forget-after-a-question.md#two-budgets-and-a-choice-of-masks), grant arbitrary local work and even the old solution on its side for impossibility. For the constructions we supply no old solution. We need the answering side to evaluate the indicated functions of its word. This is polynomial on the old parity examples. Obtaining those answers on arbitrary unique sources remains open.

Write $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$ old bits, $`b=2k`$ root bits, $`a=26k`$ measured bits and $`r=2k`$ visits. The diagonal length is $`d=ML`$, with $M$ high groups of $L$ low positions each. Use the [signed readings and indicator](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) of distinct full positions $E$. Put

```math
 e=\frac{(d)_r}{d^r},\quad
 U=-\frac{\mathbb E S_{\rm act}}e,\quad
 V=\frac{\mathbb E (S_{\rm syn}-S_{\rm act})}e.
```

Then $`e=\exp(-2k^2/d+O(1/k))`$ is bounded away from zero and below $`0.37`$ for large $k$. Here $`U/2`$ is the excess over chance given distinct hits. The [remaining promise exceptions](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) cost $`o(1)`$. For $V$ keep the chosen report on the same input, including the appropriate reservations, then use a fresh address with its own distinctness test. Both averages include **all** original calls.

## Two separate transitions

Fix a nonnegative integer $t$ and write $`D=2^t`$. Use these budget conventions. At the row count $R$ the upper bound holds through $`s\le (R+1)(n-104k)`$. The construction uses $`s\le Rn+2^{O(\log^4 k)}`$. Thus the difference in overhead from $R$ whole rows is $`o(n)`$ at the construction end. All scores below are up to additive $`o(1)`$.

* At $`R=b-t`$ the maximum $U$ is $`u_D=\binom{2D}D/4^D`$. So the conditional excesses at the first three values of $t$ are $`1/4,3/16,35/256`$. The maximum $V$ is strictly larger than $`u_D`$ by a constant depending only on $t$. Equation (3) gives it by a polynomial size list of pairs. At $`t=0`$ this maximum exceeds $`0.56249`$.
* Even allowing $`R=a-g`$ with $`g\to\infty`$, $`0\le R\lt a`$, we have

```math
                U\le 1/2+o(1),\qquad
                V\le 9/16 - (U-1/4)_+^2 + o(1).                      \qquad (1)
```

* At $`R=a-1`$ put $`w=1-(1-e)^2`$. With unlimited questions put $`w=e`$. In each case

```math
     U\le 1/2+o(1),\qquad
     V\le 1-w/2 - (1-3w/2) U_+ - w U_+^2 + o(1).                    \qquad (2)
```

The maximum $V$ is $`1-w/2+o(1)`$ in each case, attained with $`U=o(1)`$. The last case needs only $a$ rows with the stated overhead, and the whole curve there is attained for $`0\le U\le 1/2`$. Thus deleting even one whole question row can have a constant cost on the matched score after the genuine maximum has already stopped changing.

These are statements on the generated average with uniform old flips. The upper bounds also apply to a pointwise guarantee on the actual pair by averaging. They do not limit general joint computation on the signed clauses.

## Removing the communication from the estimate

Fix all tapes, including any private coins. Before the sole response, the question depends only on the exterior, so there are at most $`2^s`$ possible Boolean functions of the old data. Pad shorter paths in the binary tree, with a dummy reply if needed. Any later receiver messages give no further old information. For a given exterior there are just two possible reports. The uniform old word $x$ parametrizes all the flips bijectively. The measured address $`Q(1,x)`$ is uniform at full rank, which fails with probability at most $`2^{a-n}`$ on drawing the rows.

Take a fixed Boolean answer $f$ from the menu, and set

```math
                 c_\lambda=\mathbb E_x f(x)(-1)^{\lambda Q(1,x)} .
```

On $j$ linearly independent masks, the expected product of the $`c_\lambda^2`$ over $Q$ is at most $`2^{-nj}`$, by Parseval on the old cube and independence of the resulting rows. With $`j=R+1`$, the probability that any answer has $j$ independent coefficients of modulus above $`m^{-36}`$ is at most

```math
                2^{s+26kj+72kj-nj}\le m^{-6}.
```

Thus the conditional probability of replying one, as a function of the address for this exterior, can be replaced by its average on cosets of a single subspace of codimension at most $R$. Use the annihilator of the span of all the large coefficients. The mean absolute cost is at most $`2^{a/2}m^{-36}=m^{-23}`$ by Parseval. This replacement is for estimates only.

To justify applying it to **both** scores, first remove each correction at cost $`O_h(1/k)`$. A change requires hitting one of at most $`2h`$ underlying array indices per report. The unconditional mean incidence at any specified index is at most $`r/d`$. For each index its empirical frequency over the measured addresses differs by at most $`1/k`$ with high probability, simultaneously. For example, at each fixed suffix use bounded sixth moments over roots with independence through six lists, then the triangle inequality in the sixth norm over suffixes and a union bound over $d$ sites. The low field polynomials give independence of the needed evaluations given the high lists. This pays for either adaptive report even when the correction otherwise reads the old word. The fresh evaluation is uniform by reservation. For the pure parities the common positions cancel, so the readings now depend on the old word only through the measured address and the one reply. At unlimited feedback just allow the best reply point by point.

On a fixed exterior let $`A,B`$ denote the signs of these two pure reports at an address, including the indicator. Let bars denote averages in a cell and let $`\alpha_0,\beta_0`$ denote their averages over all addresses. The best unnormalized contributions for that cell, separately, are

```math
       -\min(\bar A,\bar B),\qquad
       \max(\alpha_0-\bar A,\beta_0-\bar B).
```

In particular after averaging cells the second quantity is $`\mathbb E|(\bar A-\bar B-\alpha_0+\beta_0)/2|`$. Refining the partition can only raise either optimum. The two fresh means are report-specific. A common replacement by zero would lose the effect in (1).

## The information left at a root

First take $`R\le a-g`$ with $`g\to\infty`$. Write $`p_H`$ for the conditional probability of distinct full positions at one root, given its high list $H$. With $`j_i`$ visits to group $i$,

```math
                     p_H=\prod_i (L)_{j_i}/L^{j_i},\qquad
                     \mathbb E_H |p_H-e|=O(k^{-1/2}).
```

Indeed changing one high visit changes the chance of distinctness by at most the sum of the other occupancies of the old and new groups divided by $L$. Couple their low draws identically. For a random independent replacement the second moment of this bound is $`O(1/L^2)`$ since $`r/M=O(1)`$. Summing the resampling variances proves the claim. The same absolute estimate holds on average over the roots except on a negligible event, by the high moment estimate below.

Within the communication cells, replace each report by its independent low expectation at every point before forming the cell averages. Here and below, an independent low expectation uses fresh low labels and a fresh uniform initial latent vector, conditional on that high list. The cost is $`o(1)`$ in the mean of the absolute errors of the averages, **uniformly** over the reports and the chosen partition. To see this, refine each direction to any subspace of dimension $`j=\min(g,\lfloor\log_2 k\rfloor)`$ within it. In a small cell of size $`2^j`$, the expected absolute error is at most $`2^{-j/2}`$ by independence of the evaluations conditional on the high data. The average over all such small cells concentrates at this upper bound plus $`1/k`$. For clarity, these are the two concentration calculations used here.

1. For an average of $u$ bounded variables independent through even order $p$, the centered norm of that order is at most $`C\sqrt{p/u}`$ by the ordinary bounded independent moment estimate. It applies because the expansion uses at most $p$ variables per term. For low data take $`u=2^{a-j}`$, $`p=2k^4`$. Each cell uses at most $k$ evaluations. This is within the [low polynomial independence budget](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels). The addresses at distinct measured points are distinct since the chart is injective. At tolerance $`1/k`$, failure $`\exp(-\Omega(k^5))`$ pays for every subspace and every pair of masks on the upper triangle, in total $`2^{O(k^4)}`$. For cells of size one or two later on, apply this same calculation to any of the bounded statistics involving **both** reports directly, using the same low labels and latent vector within one point. An outside global centering value may be discretized to mesh $`1/k`$ by Lipschitz continuity.
2. For high data grouped in parallel affine flats of $D$ roots each with $D$ fixed, take $`u=2^b/D`$ and the greatest even $`p\le T/D`$. The [high lists](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#the-estimate-to-replace) are independent to order $`T=\Theta(k)`$. Failure $`\exp(-\Omega_D(k^2))`$ pays at tolerance $`1/k`$ for all directions, at most $`2^{bt}`$ when $`D=2^t`$, and any stated collection of $`2^{O(k\log k)}`$ fixed bounded functions of the lists. In particular take $`D=1`$ for the estimate of $`p_H`$ above.

By [the autocorrelation identity](a-polynomial-choice-at-the-best-fresh-address-score.md#the-array-reduction) each independent low expectation of a pure mask is a fixed convex combination of those for diagonal masks. For any diagonal mask, let $`f(i)`$ be its mean sign in group $i$, one of the $`L+1`$ values $`1-2j/L`$. Write

```math
                F(H)=\prod_{u=1}^r f(H_u),\qquad
                W=\sum_i (1-|f(i)|)/2 .
```

The low expectation can be replaced by $`eF(H)`$ with $`O(k^{-1/2})`$ cost, on average in absolute value over the roots and simultaneously for all profiles. It is important to keep the count, even in a group with a large majority.

* For $`W\le\sqrt k`$ couple uniform positions without replacement, as used conditional on distinctness, to a fresh independent low position on **each visit**. At visit $j$ within a group, redraw from the unused positions if the independent draw collides with one of the $`j-1`$ earlier without-replacement draws. The collision probability is $`(j-1)/L`$. Given a collision, the old and replacement positions are both marginally uniform by symmetry, so the probability of a sign change given that collision is at most $`1-|f(i)|`$. Multiplying by $`p_H`$ covers also impossible distinctness. Since $`\mathbb E j_i(j_i-1)=r(r-1)/M^2=O(1)`$, the high-list expectation of the absolute cost is $`O(W/L)`$. Replacing $`p_H`$ by $e$ costs another $`O(k^{-1/2})`$. In contrast, rounding to **one** random sign per group would charge two visits to the same group, losing the divisor $L$.
* For larger $W$ both magnitudes are at most $`\exp(-2Z)`$ where $`Z=\sum_{i:j_i=1}(1-|f(i)|)/2`$. A group is a singleton with probability $`(r/M)(1-1/M)^{r-1}`$ bounded below by a positive constant. The two-group probability $`r(r-1)M^{-2}(1-2/M)^{r-2}`$ differs from the square by $`O(1/k)`$. Hence $`\mathbb E Z\gg W`$ and $`\mathrm{Var}(Z)=O(W+W^2/k)`$. Splitting at half its expectation gives cost $`O(1/W+1/k)`$. Apply high concentration to the absolute errors for all $`(L+1)^M`$ profiles.

Both score optima are convex in the pair of complete reading tables. Taking independent mixture components for the two reports therefore reduces the upper bounds to two profiles $`f,g`$ at the **same** high lists, with products $`F,G`$. This use of convexity is after averaging the low evaluations. We have no independence assumption on two readings at a fixed address.

## The optimum from a partial root

For $`R=b-t`$, the projection of a cell to the root positions is an affine flat of dimension at least $t$, with constant multiplicities. All projected directions are the same for this partition. Refine to parallel $t$-flats. Each root retains its uniform total weight. Apply high concentration to the two-score optimum over the refined cells, separately for all pairs of profiles. Thus use $D$ independent high lists. Denote the average over these $D$ copies by a bar. Write $`\alpha=(\mathbb E f)^r`$, $`\beta=(\mathbb E g)^r`$, using uniform group means inside the powers. For the matched score the answer is

```math
             \max_{f,g}\ \mathbb E\left|
                \frac{\bar F-\bar G-\alpha+\beta}{2}
                              \right| + o(1).                         \qquad (3)
```

Indeed this gives an upper bound, and the physical protocol below realizes it. Even if only $`R\le a-g_0`$ for some $`g_0\to\infty`$, we can refine to single roots in this calculation, giving the bound at $`D=1`$.

For an upper bound replace the products in each copy by conditionally independent signs $`A,B`$ with those means. This can only help by Jensen. Their unconditional means and product mean are $`\alpha,\beta,\rho=(\mathbb E(fg))^r`$, all nonnegative since $r$ is even. Order the profiles so $`\alpha\ge\beta`$. Write

```math
       Z=(A-B)/2,\quad
       \mu=\mathbb E Z=(\alpha-\beta)/2,\quad
       p=\Pr(|Z|=1)=(1-\rho)/2\le1/2.
```

The probabilities of steps $`(-1,0,1)`$ are $`((p-\mu)/2,1-p,(p+\mu)/2)`$. At $`D=1`$ the two mean sign pairs $`\mathbb E A=1/2`$, $`\mathbb E B=0`$ with joint positive probability $`3/8`$ or $`1/2`$ give respectively $`(p,\mathbb E|Z-\mu|)=(1/2,9/16)`$ or $`(1/4,3/8)`$. The common draw matters.

For the genuine score the normalized optimum for these signs is $`\mathbb E|\bar Z|-(\alpha+\beta)/2`$. Symmetrizing the nonzero steps costs at most $`\mu`$ by coupling one copy at a time. Increasing $p$ to $`1/2`$ at zero mean can only raise an absolute moment by convexity. These two steps are [singleStep](../lean/CenteringTwoGroupAnswers.lean). Thus the upper bound is the expected absolute average of $`2D`$ independent fair signs, equal to $`u_D`$ by summing the binomial probabilities, or by telescoping $`(2D-2j)\binom{2D}j=2D(\binom{2D-1}j-\binom{2D-1}{j-1})`$. Two whole-group masks with exactly balanced signs and half overlap attain it. Their signs are independent and fair per visit, giving equality in all the replacements in the limit.

The centered objective is strictly larger at each fixed $D$. Keep $p$ at $`1/2`$ in the limit and take $`\mu\gt0`$ small. The derivative at zero from the right of $`\mathbb E|\bar Z-\mu|`$ is the strictly positive mass of a zero sum. Indeed the probabilities are polynomials and the terms with nonzero sum combined are even near zero. Take $f$ negative on $j$ whole groups, $g$ balanced, and overlap nearest $`j/2`$. Then $`\beta=0`$, $`\rho\le(2/M)^r`$. Since $`r/M\in(1/512,1/256]`$, a sufficiently large fixed $j$ puts $`\mu=(1-2j/M)^r/2`$ in a closed subinterval of the region of strict increase, uniformly for large $k$.

A polynomial size list suffices for (3). If $W$ for one profile is larger than a sufficiently large constant depending on $D$, that product has absolute mean at most $`(1-2W/M)^r\le\exp(-2Wr/M)`$. The other centered product alone contributes at most $`1/(2\sqrt D)`$ by variance. But $`u_D\ge 1/(2\sqrt D)`$ by the consecutive binomial ratios starting at one, and we have strict improvement by a fixed amount. Thus both total minorities can be bounded by some constant $`C_D`$. There are at most $`2^M\binom{M+\lfloor C_D L\rfloor}{ M }=2^{O_D(k)}`$ such profiles. The protocol scores the actual table, without enumerating all ideal lists.

## The cost of optimizing the centered response

At $`D=1`$, [exactCentered](../lean/CenteringTwoGroupAnswers.lean) gives

```math
     \mathbb E|Z-\mu|
        =p+(1-p)\mu-\mu^2
        =9/16-(\mu-1/4)^2-(1/2-p)(1-\mu).
```

The genuine score is bounded above by $`p-(\alpha+\beta)/2\le 1/2-\mu`$. Hence (1) follows for this pair of profiles. The right side of (1) is concave and nonincreasing in $U$, so the inequality survives mixtures of masks, conditioning on the exterior and averaging over the tapes, with the stated small errors.

One can even evaluate the maximum in (3) at $`D=1`$ to vanishing error by the discrete expression

```math
              \frac9{16}-\frac14\min_{0\le j\le M/2}
                          \left((1-2j/M)^r-\frac12\right)^2 .            \qquad (4)
```

The whole-group construction with nearly half overlap proves the lower bound. The nearest integer to the real minimizing index puts the power within $`r/M\le1/256`$ of $`1/2`$ by the derivative bound. This already gives the stated lower estimate $`0.56249`$.

To see why fractional counts cannot improve (4) asymptotically, take any pair reaching $`0.56249`$ in the product model. Negate either group function if needed to make their means $`a_1,b_1`$ nonnegative. The products are unchanged since $r$ is even. The last centered identity gives

```math
       |\mu-1/4|\le0.004,\qquad \rho\le 0.00004,\qquad
       \alpha\ge0.492 .
```

Also $`\rho\ge\alpha\beta-O(1/r)`$. Indeed $`\mathbb E fg\ge a_1+b_1-1=a_1b_1-(1-a_1)(1-b_1)`$. The loss compared to the power of $`a_1b_1`$ is at most $`r(a_1b_1)^{r-1}(1-a_1)(1-b_1)\le1/r`$ by convexity at $`a_1b_1`$. In particular $`\beta\le0.001`$ for large $k$.

There is a cost in the Jensen step from $F$ to $A$. First randomize $G$ to $B$ and then, on $`B=-1`$, use the chord from minus one to one of $`|(F+1)/2-\mu|`$. The difference between chord and function is at least $`\mu(1-|F|)`$, by evaluating the two affine pieces. Put $`v=r(1-\mathbb E|f|)`$. The Jensen loss is at least

```math
 \begin{aligned}
   \frac{\mu}{2}\mathbb E(1-G)(1-|F|)
    &=\frac{\mu}{2}\big(1-(\mathbb E|f|)^r-\beta+
                             (\mathbb E(g|f|))^r\big) \\[0pt]
    &\ge \frac{\mu}{2}v\big(\alpha-b_1^{r-1}\big)
      \ge 0.05v .
 \end{aligned}
```

For the middle inequality sum the geometric series and use the tangent at $`b_1`$ for the last power. Moreover $`(1/2-p)(1-\mu)\ge0.17\beta-O(1/r)`$. Thus $`v\le0.0002`$. Let $`\mu'=(\mathbb E\,\mathrm{sgn}(f))^r/2`$, resolving zeros as plus one. Then $`|\mu-\mu'|\le(v+\beta)/2`$. Replacing $`\mu`$ by $`\mu'`$ in the square in (4)'s comparison costs at most $`0.005(v+\beta)`$, less than the paid losses. This proves the upper bound. In particular a law optimizing the contrast here has $`U\le 1/4+1/512+o(1)`$, compared with an available $`1/2`$.

## When at most one address bit is unknown

For unlimited feedback let the cells be singletons. For $`R=a-1`$ refine to pairs differing by any one fixed nonzero vector in the cell direction. Write $`D'=1,2`$ respectively. **Do not** use the reduction to root products at this point. Use the two physical reports jointly. Conditional on distinct hits, let $`\alpha,\beta,\rho`$ be the empirical means of the signs and their product on the full address space. Each is nonnegative up to $`o(1)`$ uniformly, since the product is also a pure report and [the best negative fresh mean](a-polynomial-choice-at-the-best-fresh-address-score.md) is $`O(\sqrt k/m)`$. Use $`\mu=|\alpha-\beta|/2`$ and $`p=(1-\rho)/2`$, ordering the reports as before.

At a point, condition on its high list. Keep the joint low distribution of the two signs given a hit. It may depend arbitrarily on the point. Replace just the chance of a hit by $e$ and sample the two signs jointly from that conditional distribution on a hit. Use arbitrary signs where that probability was zero. The average error in total variation is $`O(k^{-1/2})`$ by the estimate of $`p_H`$. On pairs use independent low draws **between** the points. The average error is at most twice the single cost. The low cell concentration proved above, now applied directly to the min and the centered maximum, justifies this experiment. It also applies to the three sign averages and the distinctness average. Thus one may use $`\alpha,\beta,\rho`$ for the new average hit law, at cost $`o(1)`$. All scalar bounds below are continuous, so errors of that order in nonnegativity or the center have no effect on the conclusions.

The count $J$ of hits in a cell now has law $`\mathrm{Bin}(D',e)`$. Conditional on a nonzero count replace the average sign pair among its hits by the pair at one uniformly chosen hit in the cell. This is an upper bound for both objectives by convexity. That point is uniform over the entire address set after averaging the cell. Thus the signed difference step $Z$ there has the three probabilities above independently of $J$. In particular the genuine objective is at most $`p-(\alpha+\beta)/2`$. For the other objective we get

```math
     V\le e^{-1}\mathbb E\left|(J/D')Z-e\mu\right|+o(1)
       =p+\mu(1-w(p+\mu))+o(1),\qquad w=1-(1-e)^{D'} .
```

Here the center is $`e\mu`$, fixed by the two reports. For positive $J$, $`J/D'\ge1/2\gt e\mu`$. The zero count contributes $`(1-w)\mu`$ after division by $e$. The expression increases with $p$ up to $`1/2`$, then with $`\mu`$ up to $`1/2-U_+`$, since $`w\le2/3`$. Substitution gives (2), as checked in [eligible](../lean/CenteringTwoGroupAnswers.lean). Again the right side is concave and nonincreasing in $U$. This handles randomization over exteriors and all tapes. For an absolute contrast bound alone the same value at $`U=0`$ applies also to the opposite orientation by interchanging the choice of report on every reply.

## Transmitting the rule in the recovered coordinates

Use [recovery from the exterior](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#finding-the-questions-without-a-layout) and the [erased displacement table](one-more-degree-on-two-signed-lists-can-select-the-genuine-pair.md#computing-a-small-table-of-physical-differences). Enumerate the keys of the latter, use the two readings for each key and record the diagonal toggle vector, without assuming any physical orientation. Use the [recovered groups](one-public-parity-law-with-equal-gain-at-every-legal-address.md#which-grouping-is-visible) for the root quotient. The key has at most $a$ bits, since an old change with zero measured aggregate leaves all downstream readings fixed, with its own affine changes on earlier gates.

In fact the key has full $a$ bits with high probability. Any smaller dimension at full measurement rank would leave every toggle constant on translation by some nonzero address displacement. Test just the hit indicator, computed by weight $r$ of the toggle. For every nonzero displacement the mean fraction of pairs with differing indicators is $`2e(1-e)+o(1)`$, simultaneously, by the two-point estimate used for (2). Thus the key is an invertible affine change of the measured address. Take as its first $b$ coordinates a canonical basis of the root forms, and extend by the other recovered rows. Compute the change of table indices by elimination. Uniform old words still give uniform keys. The choice of physical orientation here affects neither simultaneous concentration nor the availability of a last direction preserving the root.

All diagonal toggle functions on the $a$ key bits have binary degree $`O(\log^3 k)`$. Squaring in either defining field is binary linear. The powers below $T$ have degree at most the bit length of $T$. Each low-index polynomial of length $`2k^5`$ contributes another such logarithmic factor after composition. Testing an index uses $`\log_2 d`$ bits, and the toggle adds those tests over the visits. This is the [physical degree calculation](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#testing-every-correction-on-a-small-section) after the power substitution. An invertible affine change cannot increase the degree. The receiver computes the algebraic normal forms from the truth table by subset sums over the binary field. Sending all coefficients through this degree in canonical order, including for zeros, costs

```math
                  d\sum_{i\le O(\log^3 k)}\binom ai
                      =2^{O(\log^4 k)}=o(n).
```

Also send the two diagonal masks and flags, and the first $R$ key rows in the physical order of the old variables, with their constants. Use a fixed message length for each size. The answerer evaluates only those $R$ rows on its locally recovered solution. In the transmitted table it enumerates completions of their values, computes eligibility from the toggles and takes the best of the two reports by the corresponding cell criterion. It can compute fresh means from the whole transmitted table. The answer is one bit. In particular the receiver never learns the partial key. Candidate selection needs only the recovered table. Use the original caps with a uniform fallback on failure, checking degrees, ranks, group sizes, message and table lengths. With $`2^a=m^{26}`$ even exhaustive completions and all polynomial size lists above are polynomial. The same holds off promise with time caps and a capped local solver. No additional coins of unbounded length are used.

* At $`R=b-t`$ use the best pair from the bounded profile list for (3), or the balanced overlapping pair for $U$. Choose arbitrary positions realizing each count. The estimates for this specific partition are equalities up to $`o(1)`$ because the answerer takes the exact cell optimum, the reports are diagonal, and the projection already gives parallel $t$-flats. This is an average comparison. For a version attaining the genuine optimum on each eligible key of a typical exterior, use two independent uniformly random whole-group masks. On any one $t$-flat the high parity vectors are independent over the binary field with high probability, simultaneously over the flats of this fixed direction. For a fixed nonempty subset of $j$ vectors their sum is a walk of length $`rj`$. Its probability of returning is $`2^{-M}\sum_{i=0}^M\binom Mi(1-2i/M)^{rj}`$, at most that for $r$ by evenness. Pairing visits bounds the latter by $`(r/M)^{r/2}`$. The union over $`2^b 2^D`$ tests costs $`o(1)`$. Here the canonical direction is fixed by the old aggregate and the initial order, independently of the high coefficients. Use the smaller **unweighted** average of the two signs on the $D$ roots, ignoring misses for this choice only. Every key in that flat then has the same expected sign before multiplication by the indicator, by exchangeability. The result at any eligible key is $`-u_D`$.
* At $`R=a-1`$, use the empty parity and a balanced whole-group mask. Both points in each cell have the same root. On every hit in a cell the sign pair is identical. In the bound for (2) the sampling of a representative hit is therefore exact. The balanced mask has mean $`o(1)`$ conditional on a hit by the root estimate above. Thus $`\mu=p=1/2+o(1)`$. Prefer the empty parity if the cell has no hit.
* At $`R=a`$ the same reports give the last maximum. For the full tradeoff fix a desired normalized genuine value $`u\in[0,1/2]`$. Choose two diagonal masks with hit means $`1-2u+o(1)`$ and $`o(1)`$ and product mean $`o(1)`$. For $`u\lt1/2`$, take the first mask negative on the nearest integer to $`d(1-(1-2u)^{1/r})/2`$ positions. This number is $`O_u(k)`$. The iid sign product has mean within $`O(r/d)`$ of target. The distinct draw changes it by $`O_u(1/k)`$ by the same collision coupling, this time in one population of size $d$. At $`u=1/2`$ use a balanced mask. Choose the second mask balanced with overlap nearest half the first count. Both this mask and the product are within one position of balanced, hence their hit means are negligible by the central Krawtchouk bound. The empirical estimates apply simultaneously, by the low and high profile estimates above. Choose the lower sign on hits, using the report of larger fresh mean for ties and on misses. This optimizes both objectives for this pair with $`p=1/2+o(1)`$, $`\mu=1/2-u+o(1)`$. Each fixed target can use rational approximations, or just vary the integer count for the entire family.

## Two signed checks

The [first replay](../experiments/two_group_masks_on_the_same_incomplete_root.py) starts from the mixed hit table used for [one affine reply](one-old-reply-to-a-choice-of-affine-rows-on-the-measured-address.md). The exterior passes only the public rows and two binary polynomials to the old side. The latter uses its old parity equations. Here the reply criteria use unweighted roots to measure the effect of centering alone. The scored quantities still include both hit indicators, with no division by the hit probability in this table. The test averages all $`256^2`$ ordered pairs of masks, including equal masks. For a fixed subset of the pairs it checks all $`65536`$ answers on the signed old variants directly and $`2048`$ placements on the two verified words.

| Root bits withheld | Genuine gain | Contrast | Genuine gain using centering | Contrast using centering |
|---|---|---|---|---|
| $0$ | $`3/8`$ | $`21/64`$ | $`3/8`$ | $`52029/131072`$ |
| $1$ | $`9/32`$ | $`27/128`$ | $`8653/32768`$ | $`34173/131072`$ |
| $2$ | $`105/512`$ | $`105/1024`$ | $`2415/16384`$ | $`2415/16384`$ |
| $3$ | $`2415/16384`$ | $0$ | $0$ | $0$ |

In the [second replay](../experiments/paying_for_the_last_eligibility_question_on_a_signed_pair.py), two effective root bits select which remaining measurement controls the collision. This changes the late coefficient placement on the reduced fixture. The public table has $32$ keys. The receiver finds difference mask $8$ on the five-bit key and parity mask $23$ on the eight physical diagonals. The toggle formulas have maximum degree two. For each of the two parity values there are $`4,8,4`$ keys with respectively $`0,1,2`$ hits among the paired completions. The four-row and five-row questions give normalized $`V=5/8,3/4`$ respectively at $`e=1/2`$, with $`U=0`$ in both cases. The two actual words at key $9$ are checked against all $`5118749`$ signed clauses. These are reduced controls. The second one changes the grouping, and neither establishes the high probability estimates by finite enumeration.

```sh
python3.13 -B experiments/two_group_masks_on_the_same_incomplete_root.py --signed
python3.13 -B experiments/paying_for_the_last_eligibility_question_on_a_signed_pair.py
```

[The Lean checks](../lean/CenteringTwoGroupAnswers.lean) cover the indicated real scalar inequalities and the common-draw arithmetic. The concentration, rounding, communication and asymptotic transfer are mathematical arguments. No unrestricted class conclusion follows from these budgets.
