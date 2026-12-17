# One old reply to a choice of affine rows on the measured address

December 17, 2026. BIAS, family 947, r1875.

Use the [communication split before the measurements](the-price-of-choosing-which-old-bits-to-forget-after-a-question.md#two-budgets-and-a-choice-of-masks) at parameter one. Use $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$ old positions, $`N=m^2`$ roots and $`P=m^{26}`$ measured addresses. The old processor has the original clauses with the uniform old polarity flips. The receiver has the entire independent exterior. The budgets in a binary communication tree are at most $S$ bits from the old processor and $s$ toward it. Write $`l=n-S`$ for the number omitted. Count the entire conversation, including visible timing. Both upper bounds permit private and public coins and unlimited local work by fixing all tapes first. Giving the old processor the old solution for an upper bound can only strengthen it.

Let $`\sigma=\sqrt{k}/m`$, $Y$ be the actual sign including the distinct-hit indicator $E$, $A$ the fresh mean sign with its own indicator at the **same** chosen report and $`\Delta=\mathbb E(A-Y)`$. Use [the original printed grammar and reservation](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) including every auxiliary site. There are two different thresholds.

* If $`l/k\to\infty`$ and $`s=O(l)`$, then $`-\mathbb E Y\le O_h(\sigma)`$, even with any fixed number $h$ of corrected positions. Here and below constants also depend on the bound on $`s/l`$. With $`h\le1`$, even $`|\Delta|=O(\sigma)`$. With two corrected positions, a question of length $`l+1`$ can already give $`\Delta=\Theta(1/k)`$ on the signed distribution. This has poor actual separation. For any fixed $h$ the contrast remains $`O_h(\sigma)`$ if the actual separation is at least chance.
* If $`s/l\to\infty`$ and $`S\ge1`$ in that same range of $l$, one can exceed every fixed multiple of $`\sigma`$ in both actual gain and contrast. After sending $`S-1`$ ordinary bits the old side needs only **one** more bit. This reply evaluates one of several affine rows according to an initial part of the measured root. It does not reveal which. In particular $`S=1`$ is enough if $`s/n\to\infty`$.

These are order statements about budgets. The lower constructions concern old sources on which the indicated affine answers can be obtained. They have polynomial caps once the old calculation does, including on the family of old parity examples. They give no general method of computing the replies. The upper bounds are for the actual signed experiment on every fixed old source under its random flips. They leave arbitrary joint access to the print open.

## Why an arbitrary old cell can be replaced by affine slices

For a fixed old solution $x$ drive the old turns with fictitious feedback tapes. There are at most $`2^s`$ old cells through it, fixed before the exterior draw. At a reached leaf with the exterior fixed, the true old input is uniform in its cell. For cell size $T$ the [leaf count](the-price-of-choosing-which-old-bits-to-forget-after-a-question.md#how-the-old-input-can-vary-at-a-leaf) gives $`\mathbb E(1/T)\le2^{-l}`$. Thus we may pay $`m^{-6}`$ for $`T\lt2^{l-6k}`$.

Take one such cell, any possible support of $h$ correction sites, and reserve one unseen raw summand per bit by that support. Hold fixed all nonreserved measurements. For each inspected early site, record its value with the reserved summand deleted where appropriate. A partial sum containing the reserved summand can be written as the final aggregate plus the omitted summands. Thus at most $h$ binary readings, denoted $`\alpha`$, suffice to make the corrected evaluation a function of the proposed address and generator. The readings use no reserved rows. The physical role of each site and the wire order are fixed independently of the measured coefficients, as in the [original one-row argument](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word). Outputs of downstream gates need no guess. For this support split the cell according to $`\alpha`$. At a reached large cell the parts of size below $`2^{l-12k}`$ together have conditional mass at most $`2^h m^{-6}`$.

In one remaining part $C$ the measured address law $`\pi`$ is the image of the uniform words in $C$ by a fresh uniform affine map $Q$ to $`26k`$ bits. Here we work **before** selecting a transcript or support. The uniforms in the reserved summands survive the fixing above. For a nonzero frequency $w$ write
```math
                 a_w=\mathbb E_{x'\in C}(-1)^{w\cdot Q(x')}.
```
On an ordered tuple of $j$ linearly independent frequencies the expected product of squared coefficients is $`|C|^{-j}`$, by independence of their projected rows and orthogonality. This is the [dual independent tuple step](the-price-of-choosing-which-old-bits-to-forget-after-a-question.md#measuring-the-mass-after-feedback). By union the chance of $j$ independent coefficients of magnitude greater than $`m^{-36}`$ is at most
```math
         2^{26kj} m^{72j} 2^{-(l-12k)j}=2^{-j(l-110k)}.              \qquad (1)
```
Fix $`s\le a l`$. Choose a constant integer $`j\gt a+1`$. There are only $`2^s m^{O_h(1)}`$ cells through $x$, supports and early classes together, so failure costs $`O_h(m^{-6})`$ as $`l/k\to\infty`$. Integrate the fixing for each support separately before the union.

Let $V$ be the span of these large frequencies. Replace $`\pi`$ by its average over translations in $`V^\perp`$. The discarded squared coefficients sum to at most $`P m^{-72}`$. By Parseval and Cauchy–Schwarz the change in expected value of any test bounded by one is at most $`m^{-23}`$. Thus **a mixture of uniform affine spaces of codimension at most** $`j-1`$ suffices. It has the actual pushforward weights on cosets. This is used on each corrected class only after the old expectation at the leaf has been taken. The bad event for the union through $x$ may depend on $x$ itself. Charge it against that bounded leaf expectation, without assuming independence of the selected cell.

## Costs on a slice

There are $`2^{O_j(k)}`$ candidate affine spaces of bounded codimension. For the uniform probability on any one of them, the three quantities in the [weighted high and low estimates](how-many-old-bits-can-be-omitted-before-the-signed-measurements.md#revealing-the-low-data) satisfy
```math
           \|p\|_2\le 2^{j/2}m^{-13},\qquad
           \|q\|_2\le 2^{j/2}/m,\qquad
           \|q\|_\infty\le 2^j/m^2,
```
where $p$ is the address law and $q$ its root marginal. These bounds follow from the equal fibre sizes of a linear projection on an affine subspace. The same estimates hold for the uniform law on all addresses. Include every slice in the union by increasing the constant in the even moment Markov estimate as in [the feedback calculation](the-price-of-choosing-which-old-bits-to-forget-after-a-question.md#choosing-a-corrected-physical-parity). Include all early readings. This gives simultaneous error $`O_{j,h}(\sigma)`$ at cost $`O_{j,h}(m^{-4})`$.

More precisely write $B$ for the fresh mean of the **pure** part of the chosen mask. Its ideal mean with new high and low data is independent of the address, and differs from $B$ by $`O(\sigma)`$. On an affine slice the same ideal pure mean applies. For the [relative bound on a correction](charging-a-correction-against-the-same-printed-parity.md#comparing-the-ideal-contributions), the ideal cost after averaging the visible initial string is at most a constant times the pure ideal mean plus $`m^{-5}`$, multiplied by $`O_h(1/k)`$. To use it here, the only distributional replacement needed in that ideal inequality is for each visible initial string. Its frequency error is $`O_h(k^2\|p\|_2)`$, by the weighted low estimate. The other fluctuation estimates can use their full $`O_{j,h}(\sigma)`$ errors, separately for pure and corrected masks. For both the actual cell average and the fresh average the cost relative to $B$ is therefore
```math
                            O_{j,h}(\sigma+|B|/k).                    \qquad (2)
```
When $`h\le1`$ the correction is affine, so fold it into the parity and omit the second term. The ideal pure mean is nonnegative up to $`o(\sigma)`$ by the even Krawtchouk bound. Hence $`B\ge-O(\sigma)`$. For positive $B$ the second term in (2) is absorbed by $B$ in a lower bound on the actual sign. This proves the claimed upper bound on negative actual sign. It also implies
```math
               |\Delta|\le O_{j,h}(\sigma+1/k),\qquad
               |\Delta|=O_{j,h}(\sigma)\quad\text{if }\mathbb E Y\le O(\sigma).
```
For the second assertion use $`\mathbb E|B|\le\mathbb E B+O(\sigma)`$ in the lower bound from (2) and absorb. The [ordinary promise failures](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) cost $`O(m^{-4})`$ on distinct draws. Conversion from signed gain to conditional separation excess divides by $`2p_*`$ with $`p_*=(d)_{2k}/d^{2k}=\Omega(1)`$, up to that error.

## A visible trigger detects the real setting

On the signed input [recover the old names and the erased key table](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#finding-the-questions-without-a-layout). The reduced echelon basis of the root row space gives $`2k`$ canonical root coordinates, an invertible affine change of the original ones. The rows and their physical order are fixed before the high draw. Find a common site $C$ as follows.

1. Require membership in an unsigned triple with exactly seven legal configurations after erasure.
2. Require a common value across the two readings at every key, given by a nonconstant affine bit of the canonical root.

A root bit is available. Each enters the pair products in the power chart, where the complete AND implementation uses one ternary and two separately padded implications. For a full truth table implementation one can use any essential nonlinear table with no translation instead. In this grammar there is no such use of an internal measurement prefix. The first test freezes the site under the old displacements. Constants and the guard fail the second test. The site is therefore downstream of the aggregates, so its value under substitution is the same affine bit of the proposed root. A common arbitrary wire with unknown dependence on the reserved rows would not suffice.

Send the first $`S-1`$ old bits. Request the linear part of $C$ on the remaining $`l+1`$ positions, and restore the constant and original contributions at the receiver. Use a correction equal to the product of the indicator that $C$ equals this received value and one uniformly chosen diagonal site, with no ordinary mask. On true distinct hits the separation probability is $`r/d`$, with $`r=2k`$. On substitution the indicator is fair. For every affine half of the root space the fraction of distinct hits is $`p_*+O(\sigma)`$ simultaneously at cost $`O(m^{-4})`$, by the moment bound on roots and a union over $`2^{2k+1}`$ affine bits. Thus even with adaptive choice of $C$,
```math
                       \Delta=p_*r/d+O(\sigma)=\Theta(1/k).
```
This is a difference in the matched score at poor actual separation. At the same question length an ordinary mask can use one affine root bit and [two equal bins](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#probability-of-the-check-and-matched-score) to attain $`\Theta(\sigma)`$ contrast.

## The same group mask serves several questions

Take a power of two $`q=2^v\le\sqrt{ m }`$. Partition the canonical roots by the first $v$ bits into $q$ bins of size $`n_1=N/q`$, ordered by the remaining bits. Send $v$ linear rows and $q$ affine rows. The sender of old data evaluates the linear rows on its word and returns the single value of the affine row indexed by that bin. It does not return a bin number. After an initial message of $`S-1`$ bits, only
```math
                          (v+q)(l+1)+q                            \qquad(3)
```
question bits are required. Send the rows on the remaining bits with the known contributions included in the constants. For the selectors permute the bin list to absorb the known contributions.

Draw one uniform balanced mask $a$ on the $M$ groups. Write $`f_i=(-1)^{a\cdot J_i}`$ for its sign at root $i$, using the [public group parity vectors](one-public-parity-law-with-equal-gain-at-every-legal-address.md#which-grouping-is-visible). In a bin let $`\chi_\beta(i)`$ be an affine Walsh sign on the index inside that bin, including its constant bit. Put
```math
 R=\sqrt{j n_1},\quad
 W_\beta=\left(R-\sum_{i\text{ in bin}}\chi_\beta(i)f_i\right)^{2j},
 \quad \mu=\mathbb E_{\rm iid}\left(R-\sum_{i=1}^{n_1}\epsilon_i\right)^{2j},
 \quad Z_a=\mathbb E_\beta W_\beta/\mu .
```
The signs $`\epsilon_i`$ are independent fair. Use the largest power of two $`j\le k/512`$ making $R$ integral. Then $`j=\Theta(k)`$. Given the **same** $a$, sample each bin separately.

* If $`Z_a\gt2`$, use the constant one reply in this bin.
* Otherwise give each affine bit $`(1-\chi_\beta)/2`$ integer weight $`W_\beta`$ on the smallest power of two slots covering $`2\mu\cdot2n_1`$. Leftover slots give constant one. The ratio of total slots to $`2n_1\mu`$ is a common $`c_0\in[2,4)`$.

On a zero answer report $a$ lifted to the diagonal. Otherwise use fair parity. Round the initial balanced-mask count up to a power of two and fall back fairly on overflow too. Its acceptance probability $`\alpha`$ is at least one half. The mean sign at a root on any distinct change is
```math
 \frac{\alpha}{2c_0}\mathbb E_{a,\beta}
       \left[{\bf1}_{\{Z_a\le2\}} f_i(1+\chi_\beta(i))W_\beta/\mu\right].  \qquad(4)
```
The truncation here concerns only this root's bin. Discarding the mask after a failure in **another** bin would change the law.

### Why the conditional weights fit

For a fixed balanced mask the high draw gives fair independent $`f_i`$ through order $`4j+2`$. In particular $`\mathbb E Z_a=1`$. On two affine characters with distinct linear parts exactly half the indices agree and half disagree. Pair them across the halves. Each pair contributes $`(\pm 2,0)`$ or $`(0,\pm 2)`$ uniformly to the two sums in the independent-sign experiment.

Conditional on the other pairs, replacing one joint contribution by independent marginals cannot lower the product expectation of the two even-power weights. The gain is the product of the two nonnegative rises from each central value to its marginal average, by convexity. Replace in succession. The original joint moment is therefore at most $`\mu^2`$. The high draw agrees with the independent-sign calculation by degree. Equal linear parts, with either constant, cost at most $`2^{8j+1}\mu^2`$ by Cauchy–Schwarz and [the weight second moment](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#small-bins). The exceptional fraction is $`1/n_1`$. Hence
```math
    \mathbb E(Z_a-1)^2\le 2^{8j+1}/n_1,\qquad
    \mathbb E[Z_a{\bf1}_{\{Z_a\gt2\}}]\le 2^{8j+2}/n_1.                 \qquad (5)
```
The second step uses $`z\le2(z-1)^2`$ beyond two. Average over balanced masks. Since $`|1+\chi_\beta(i)|\le2`$, this prices the truncation error on every root of a bin at once. Set $`\tau=\sqrt{j/n_1}/48`$. The chance that truncation costs more than $`\tau/4`$ in the expectation inside (4) in some bin is at most
```math
                   O\left(q2^{8j}/\sqrt{j n_1}\right)=o(1),
```
as $`q\le m^{1/2}`$, $`n_1\ge m^{3/2}`$ and $`2^{8j}\le m^{1/64}`$.

### The untruncated coefficients

For each fixed $`\beta`$, average $`f_i W_\beta/\mu`$ over balanced $a$. In the independent-sign model the expectation is $`\chi_\beta(i)t_0`$ where $`t_0\le-\tau`$ by the [paired lower bound](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#small-bins), since the list of signs multiplied by the characters is again fair. Multiplying by $`1+\chi_\beta(i)`$ and averaging over the constant of the character gives exactly $`t_0`$.

The mean squared error of the balanced average relative to this model, over the random high draw, is at most
```math
                       2^{8j+1}(M+1)2^{-8k}.
```
Indeed in the [two-mask covariance calculation](one-public-parity-law-with-equal-gain-at-every-legal-address.md#why-balanced-masks-suffice) multiplication by the fixed characters does not change the cross-correlation. The test has Walsh degree at most $`2j+1`$. Every nonconstant Walsh term incurs at least one power of the absolute correlation, priced by that calculation, and the squared norm is bounded by the weight second moment. The canonical root order is fixed before the high labels, even though it is read from the eventual print. By Jensen the squared error of the untruncated expectation in (4) is at most four times this estimate. A union over $N$ roots at tolerance $`\tau/4`$ costs $`o(1)`$.

Together with (5) this proves a negative sign of magnitude at least $`\tau/32`$ on every root, with probability tending to one. Verify those inequalities by direct enumeration before sending any questions. There are only $`2^{O(k)}`$ masks, rows and indices in the individual sums. There is no need to enumerate joint lists of rows because (4) uses only the relevant marginal. The integer weights and sums have $`O(k^2)`$ bits, including the binomial calculation of $`\mu`$. The remaining choice, matrix multiplications, affine replies, sampling and verification all use polynomially many bits and operations given a polynomial old calculation. Keep the original caps and fair fallback, including on a failed coefficient check. With the correct exterior these declines cannot reverse the sign. Old name and table failures cost $`O(m^{-4})`$. Thus the genuine unconditional gain is at least of order $`\sqrt q\,\sigma`$. The high-probability guarantee on a checked exterior is simultaneous in all true old keys.

Every lifted balanced mask has fresh score of magnitude $`O(\sigma)`$ simultaneously with the [original failure budget](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#summing-the-errors-at-the-correct-scale). Its ideal mean is a central Krawtchouk moment on all $d$ sites and is negligible. Fair parity contributes zero on distinct entries. Consequently the contrast also exceeds every fixed multiple of $`\sigma`$ if $`q\to\infty`$. Under $`s/l\to\infty`$ one can let $q$ grow subject to (3) and the stated size cap. This proves the second assertion. The same argument with $q$ a sufficiently large fixed power reaches any specified fixed multiplier.

The [prior short-question comparison](one-old-answer-after-the-high-coefficients-arrive.md) gave the old side the early root measurement. Here the old side receives no such map free. Also, the ability to determine a bin internally is stronger than merely providing one parity of the old bits. It would be incorrect to replace that operation by a reader of one old literal.

## The same signed print with live and repeated hits

The [choice test](../experiments/a_reply_on_one_of_the_affine_rows_in_the_signed_table.py) and [finite inequalities](../lean/IndependentLargeAddressCoefficients.lean) passed on a clean archive of `3d99f173f`. Lean 4.19 at trust zero checks the pair replacement, overflow inequality, exceptional-pair sum and discarded-coefficient sum with standard axioms. The address and communication arguments are separate.

Change one coefficient in the first group map of the eight-root control from 17 to 49. Use the old 37-name triple system and the same construction and renaming seeds 400 and 847. Of the 32 measured addresses, 24 have four distinct hits. The reader takes 1,236,892 signed names and 5,118,749 clauses. It recovers the old names, 222 old clauses, projected keys, groups and their affine order. After old erasure, direct full clause checks cover both readings of every key. Both actual words of the initial print were also checked. Old polarity flips yield all 32 keys and the sender recovers its own input by binary elimination of the signed odd-literal equations. This last step is special to that old source.

* The trigger test finds 27 sites and uses 141492. Its common reading is the parity at key mask 9 plus one. The two true polarities each occur on twelve live and four repeated keys. The actual mean sign is zero and the fresh mean is $`3/8`$ in all cases. Here $`r/d=1/2`$ at the reduced size. Every live key has exactly chance separation.
* As a separate control, let the receiver get a full reply and choose a least frequently hit changing diagonal, counting only live addresses. In the [information comparison](charging-the-information-revealed-before-the-printed-parity-is-chosen.md#actual-readers-and-the-two-different-constants), fair parity on a detected true miss gives signed difference $`29/32`$. Empty parity gives $`35/32`$. The increment $`3/16`$ is precisely the mass of a true miss and fresh hit.
* For the one-bit choice take two bins, $`j=2`$ and $`R=3`$ in this finite check. Then $`\mu=337`$. The 70 balanced masks give 140 bin sums, 80 at 2504 and 60 at 2888. Neither hits the truncation threshold. Count all overflow slots and both replies. The 32 keys, 70 masks and two lists of nine choices give 181,440 response cases before weighting. Every root has negative coefficient in (4). Including the individual hit indicators the actual and fresh scores are $`-19803/524288`$ and $`225/524288`$. Their contrast is $`5007/131072`$.

```sh
python3.13 -B experiments/a_reply_on_one_of_the_affine_rows_in_the_signed_table.py
D="$PWD"
(cd ../math && ~/.elan/bin/lake env lean --trust=0 -DwarningAsError=true "$D/lean/IndependentLargeAddressCoefficients.lean")
```

Nothing in the count supplies the selected affine answer for an arbitrary uniquely solvable proper formula. In particular, exceeding the sufficient absolute scale **after** that answer does not give a class conclusion.
