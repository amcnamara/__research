# Shortening the substitution on an indexed pair

December 17, BIAS, r1879, family 947.

**A lower bound on the actual signed reader.** Take $`c=1/128`$ in the [constant comparison](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md) with any fixed $h$. There is a family of old uniquely satisfiable formulas with two rows of public pin values $`x,y`$. Any reader satisfying the following restrictions on the family fails to attain the sufficient constant on all large promised prints.

* Fix the wiring, generator data including all shares, signs and order, and the reader's coins. On the whole pin cube, each output parity-mask bit is an XOR of a term of binary degree at most $`D_0`$ in $x$, with arbitrary $y$ coefficients, and a term of degree at most $`D_0`$ in $y$, with arbitrary $x$ coefficients. Each bit can have its own decomposition.
* A correction can use **any** $h$ named positions, even chosen from the measurements and the pins together. Require the bits of the output code specifying their indices and the Boolean table to have total binary degree at most $`D_0`$ on the pins. This clause is unnecessary for ordinary parity.
* Here $`n=\lfloor m/k^3\rfloor`$, $`m=2^k`$ and $`D_0=\lfloor n^{1/12}\rfloor`$. The restrictions are on the outputs, including the prescribed fallback on losing calls. They need not hold at intermediate gates.

In particular this allows opposite sides of the same output to have high degree on different rows, the missing case in [the common-row comparison](a-joint-sign-and-missing-row-views-of-the-genuine-address.md). The proof uses the [index calculation](sorting-the-sides-of-a-planted-index.md) at `b9921364c`. Its error is only an inverse power. Paying for all the suffixes or for all possible choices of $h$ names by enumeration would swamp the bound.

This result concerns the [same true pair requirement](../metrics/2026-12-17-rp-gap.md#the-exact-comparison) at a smaller fixed exponent. It gives no unrestricted lower bound, nor does it transfer the degree restrictions on a reader from one exponent to another.

## Which suffixes have to vary

Use the [original print](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source), retaining every old measurement and marker, all checks and all late randomness. Write $`b=\lfloor 2ck\rfloor`$, and set

```math
  j=\lceil 2ck\rceil+20\lceil\log_2 k\rceil,\qquad q=b+j.
```

Use the root bits and only the first $j$ measured suffix bits as the active rows. On the other measured suffix bits choose all old affine forms to be zero. This is an allowed coefficient choice. With the guard zero the suffix beyond $j$ is zero. With the guard one every marker is still present, so the formal exterior and public promises involving all addresses stay unchanged. In particular the [group and weight tests](one-public-parity-law-with-equal-gain-at-every-legal-address.md#the-check-on-the-weights) are made on their full domains.

Hold all old data fixed. Use the sign $S$ of [the original two scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores), zero unless the full hits are distinct and negative for separation on that event. In the substituted evaluation replace the answers of one untouched chain per **active** row to give a uniform string of $q$ bits. Keep the same signed input and output. The substituted estimate still holds, with an extra $`o(m^{-c})`$ term.

Indeed, in [the low-label averaging step](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels) use the $`2^j`$ distinct points at each root given by these suffixes. A fixed correction code still has all its inspected early names determined from the candidate string and frozen data. Conditional on the freeze of the late computations for those names and on the high matrix, the same independence through order $`2k^4`$ applies. The moment test uses

```math
    N=2^j,\qquad t_0=2k^4,\qquad
    \tau=k^6 2^{-j/2}\le k^{-4}m^{-c}.
```

For a fixed test the failure bound $`(2t_0/(\tau\sqrt N))^{t_0}`$ beats the same $`2^{O_h(k^4)}`$ choices including all masks, tables, supports and roots. This applies also to the frequencies of visible initial strings. The mean still depends on the low labels only by the allowed visible hits. The estimate for [ordinary groups in equation (3)](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#a-net-which-keeps-the-minority-counts) allows an arbitrary bounded suffix average independent of the high matrix. Its profile count, the high moments, the number $`2^b`$ of roots, and the errors from lost public tests are unchanged. Hence one can keep the same constant in the high estimate, with the indicated extra error in the low step.

For a particular old word the actual distinctness probability remains $`p_*=(d)_{2k}/d^{2k}`$, with $d$ the original latent dimension. This holds for every fixed choice of the early coefficients. On distinct hits, losing a public or family premise or getting a zero endpoint costs $`O_c(m^{-c-3})`$ in unconditional probability by [the original transfer](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair). Thus if the sufficient gain held everywhere, the mean actual sign minus the shorter substituted mean would be less than $`-m^{-c}`$ on each old input for all large $k$. The factor $`\sqrt k`$ and the constant slack in the transfer absorb the added error. This is an adverse distribution on **permitted** prints. It does not change the full generator in the original implication to randomized search.

## The two rows and their measured positions

In the [old index source](sorting-the-sides-of-a-planted-index.md#disagreement-on-two-rows), write $`B=2^a`$ for the number of cells, $R$ for the number of majority bits per cell and $`r_0`$ for the odd group length. Choose

```math
 B=\Theta(n^{1/5}),\qquad R=k,\qquad
 r_0=\Theta(n^{4/5}/k)
```

with the group length constant sufficiently small to fit. The first row gives independent uniform $`u_i\in\{0,1\}^R`$, the second an independent uniform $v$ in $`\{0,\ldots,B-1\}`$. These are computed inside the old formula. The only old names using both rows are $`C_{i,t}={\bf1}_{v=i}u_{i,t}`$. Keep them consecutive, in order of $t$ **first**, then $i$, both from zero.

For the active rows use independent uniform coefficients on all these cross positions in every share and zero elsewhere. Any local terms in the scores may still use all pins. Fix the layout before the pins, with the full slots even at zero coefficients. Sign and shuffle in a way independent of the pins. A reader may know the layout and the roles of the pins. No values of gates are supplied. For each cell $i$, active row $p$ and share $l$, let $`U_{p,l,i}`$ be its uniform $R$-bit row on that cell. Write $W$ for the old word and $Q$ for the active measurement matrix. At the genuine pair,

```math
                 (QW)_p=\left(\sum_l U_{p,l,v}\right)\cdot u_v .
```

The active measurement count is $q$. All $`s+2`$ shares of each row are used, where $s$ is the original logarithm of the latent dimension. For each correction code reserve one share per active row as in the original comparison. No prefix, answer or alias in that share is directly inspected. There is such a share for all sufficiently large $k$.

## Grouping the physical taps

Fix a candidate $`\omega`$ of length $q$. Set the reserved answers to give this candidate, recomputing the final sums. The endpoint difference on every site is now a function of the candidate and public generator choices alone. All early sites are common and later raw measurements have zero coefficients on the early work sites. For each fixed correction code the initial reading of every inspected bit can be written as

```math
              f(x)+g(y)+\eta(v)\cdot u_v .
```

Constants, including sign changes, can go into either local term. The functions $`f,g`$ may depend on the code and all public coins. For the last term, each tap requires only one of the following types, allowing the **choice of type and its parameters** to depend also on $v$.

* Zero, or a coordinate vector for an old cross position if its cell equals $v$. Old local gates, fixed private inputs, and all candidate-dependent downstream calculations need only zero.
* A truncation of $`U_{p,l,v}`$ to its first $r$ positions, for $`0\le r\le R`$. At a chain prefix ending on cell $i$ of coordinate $t$, the length is $`t+{\bf1}_{v\le i}`$. This uses the chosen order and includes copied values. An inspected raw answer uses the whole share.
* A sum of whole shares at that row **excluding the reserved one**, plus a possible candidate bit in the local part. If a partial final sum includes the reserved answer, use its complement among the shares and add $`\omega_p`$. Markers are zero.

Retain the row and reserved-share index in each nonzero share description. Group together only descriptions agreeing on the reservation for each row mentioned. This is a consistency condition on the descriptions, even if the optimal reservation would depend on the chosen code. There are $`k^{O_h(1)}`$ lists of descriptions, since only $h$ rows need to be mentioned, $`2^{s+2}=O(k^2)`$, and the truncated length already incorporates the comparison with $v$. In particular no cell index is needed in a description. For a **fixed list** every coefficient $`\eta(i)`$ is now specified for every $i$. The test that the actual list is that description may still depend on $v$.

Here it matters how the support is chosen. Let $`I_e(x,y)`$ indicate that the reader emitted the exact code $e$. It is a product of $`O_h(k)`$ bit equalities. Therefore it has total degree $`D_1=O_h(k D_0)`$, allowing the constant to be at least one. There is exactly one selected code. For any particular list the indicator that it applies is an XOR of $`I_e`$ times tests depending only on $y$, once the code and the public data are fixed. Hence its degree in $x$ is at most $`D_1`$. Merely bounding the number of possible codes would not suffice. For example an unrestricted selection between the two constant bit answers could already report the desired bit.

To include an arbitrary correction table at the two endpoints, expand its sign of change in the initial $h$ readings by Walsh characters on those bits. For a fixed code and candidate the coefficients belong to a finite set depending only on $h$. Fix a subset of taps $T$. Its local exponent on the actual selected code is

```math
         F_T(x,y)=\sum_e I_e(x,y)
                    \sum_{\nu\in T}\big(f_{e,\nu}(x)+g_{e,\nu}(y)\big)
               \quad\text{over }\mathbb F_2 .
```

This has the required opposite degrees at most $`D_1`$. Add the ordinary parity mask evaluated on the fixed candidate difference. It is an XOR of the mask bits, so the same degree condition holds. Keep this local calculation over **all codes**. Group separately by the descriptions and by the value of the Walsh coefficient. The indicator $J$ of such a group still has degree at most $`D_1`$ in $x$, since the coefficient is fixed at each code. Multiplying a real sign by $J$ uses $`(1-(-1)^J)/2`$, so this step only adds an allowed exponent, with total absolute weight one. Multiplying the binary terms of $`F_T`$ by the comparison with $v$ could have destroyed the degree condition. The separation of these two steps avoids doing that.

## One remaining share

Let $`\Delta(x,y)`$ denote the mean difference of the two signed scores. At the actual candidate the substitution has no effect. For each fixed code, the weight difference at candidate $`\omega`$ is

```math
       {\bf1}_{QW=\omega}-2^{-q}
             =2^{-q}\sum_{\theta\ne 0}(-1)^{\theta\cdot(QW+\omega)} .
```

Fix a nonzero $`\theta`$ and a group above. Each resulting sign, apart from a bounded factor independent of the pins, has the form

```math
 (-1)^{F(x,y)+\lambda_v\cdot u_v},\qquad
 \lambda_i=\sum_{p,l}\theta_p U_{p,l,i}
               +\sum_{\nu\in T}\eta_\nu(i).
```

Here $F$ has opposite degrees at most $`D_1`$, with arbitrary dependence on the shares and coins. The remaining bounded factor can include the distinctness test. The group is fixed as an **index of summation**, never as a conditioning event. At any row where $`\theta_p=1`$ the group leaves at least one share out of all its tap descriptions. Thus $`\lambda_i`$ is uniform for each cell, even if the term vanishes on some draws. If the row is unmentioned take any share. The [prefix and fresh-term checks](../lean/OneUntouchedCellInTheAddressPrefix.lean) at `310b5665a` give the truncation identity and the count of one exceptional value after the other contributions are fixed.

Apply [the disagreement bound (2)](sorting-the-sides-of-a-planted-index.md#disagreement-on-two-rows). Each term has signed mean of magnitude at most

```math
   O((BR+a)D_1/\sqrt{r_0})+B^{-1/2}+2^{-R}
                =O_h(n^{-1/10}).
```

In fact one can control absolute values **after** averaging over the measurements. Multiply the score by any sign of the pins, then apply Cauchy in the pins and use two independent draws of the shares inside the square. The arbitrary sign disappears. The two exponents add, preserving both degree restrictions, and for each cell the two independent uniform coefficients add to a uniform row. The same calculation gives $`O_h(n^{-1/20})`$ for this term before summing. This does not require a lowered degree for the extra sign or conditioning on the selected tuple.

Sum over the $`k^{O_h(1)}`$ groups and Walsh subsets, average over candidates, and sum over the nonzero characters. Choosing the extra sign to be the sign of $`\Delta`$ gives

```math
     \mathbb E_{x,y}|\Delta(x,y)|
       \le k^{O_h(1)} 2^q n^{-1/20}
       \le k^{O_h(1)}m^{4c-1/20}
       =o(m^{-c})
```

since $`5c\lt 1/20`$. This contradicts the required gain on every genuine print. All computations by a reader, including attempted verification and failing branches, are allowed insofar as the output obeys the stated restrictions. In particular nothing limits a general polynomial-time reader to this form. Computing all the gates is easy on this family.

## Physical check

The [reduced experiment](../experiments/grouping_adaptive_taps_on_a_selected_public_address.py) at `310b5665a` uses three active root bits, one active suffix bit and one fixed suffix bit. It orders the twelve cross names by coordinate. A four-position correction reads an old bit, a measurement prefix, a partial share sum and a diagonal site. Two output mask bits use opposite dependencies. A public assignment chart is supplied in this check. The old readings are used only to score the output.

On $`4096`$ pin settings the test compared direct substitution and the grouped tap calculation on all sixteen candidates using a fixed reduced late circuit. There were $`256`$ correction choices, $`231`$ distinct coefficient descriptions used and $`916`$ actual changes of the correction. Including the five candidates failing distinctness, the signed mean difference was $`1571/8192`$. These are identities on fixed data, with no assertion of a uniform large-size rate. Allowing all five share answers to be read without a reservation would take the zero-residual fraction from $`1/64`$ to one on the six-bit check.

With `--print`, both real words satisfied $`2242301`$ proper signed rows on $`552240`$ names. The active address was $`4`$. The signed positions were $`419759,-154356,165843,518392`$. After undoing the displayed polarities the initial common readings were $`1,1,0`$, the correction changed, and the complete score was $`+1`$. A clean archive reproduced the check. The two Lean 4.19 declarations passed at trust zero with only the three standard axioms.
