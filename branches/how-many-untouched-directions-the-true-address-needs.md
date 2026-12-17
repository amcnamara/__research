# How many untouched directions the true address needs

December 17 UTC · BIAS · r1877 · family 947.

On the [actual two-word test](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md) take $`c=1`$ and any fixed correction size $h$. Give a reader all but $`2k+\lceil3\log_2 k\rceil`$ of the measured answers. We bound its separation on the true satisfying pair under a restriction concerning **one specified chain per remaining answer**. That chain can still provide three adaptive complete failure lists and a small linear number of dense parity probes. The reader may use arbitrary computation on the other chains. There is also a version with correlated shifts in all the measurements. It permits public linear combinations of answers involving every coordinate.

The conclusion is an upper bound $`1/2+O_h(\sqrt{k}/m)`$ on the worst promised separation under the respective restriction, where $`m=2^k`$. This excludes a diverging factor and a sufficiently large constant. The constants in the bounds do not locate an optimal threshold. Unrestricted processing of the signed ternaries can read the displaced coefficients directly, so the main class question remains open.

## Which data the bounds concern

Start with any proper unique old formula. Use the [encoding and disjoint centers](what-the-parities-on-a-single-address-trial-must-contain.md#protect-all-original-directions) and the [pair recoding](three-adaptive-lists-and-four-fixed-lists-at-an-address.md#the-recoding). Write $X$ for the resulting full binary word, without an extra constant coordinate. There are $N$ designated positive centers carrying the bits of a binary encoding of the original word with a leading one. Every nonzero encoded message has weight at least $`N/4`$. The encoding and its layout are public.

Use exactly $`m_0=\lfloor m/k^3\rfloor`$ old positions. For instance, take $k$ just large enough to fit twice the initial construction plus a complete additional repetition of the code and three spare names, above a fixed minimum. Add as many complete repetitions of the positive centers with their opposite blocks as needed to obtain $`N=\Theta(m_0)`$. Each extra pair of blocks costs $`4096`$ names and can be inserted in the cycle of the corresponding already computed bit. Reserve at least three spare names. On the remaining names impose zero by forbidding the seven nonzero patterns on consecutive triples. These clauses are separate from the designated trees and have unique extension. The old size and $m$ are polynomial in original length.

Use the [unchanged signed construction](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). The true measured string $`Z=(z,y)`$ consists of $`2k`$ root bits and $`24k`$ suffix bits. All other suffix positions are zero on the true source. The markers are retained everywhere. The private affine coefficient rows, including their constants, remain independent uniform. The signing, order, slots and layout may be fixed independently of coefficients, including a slot for a copy at a zero coefficient. For a marked chain we vary the coefficients of its $`m_0`$ old positions, keeping its constant. The chain is used only through its terminal in the aggregate XOR. In particular the raw address forms use no prefix directly. An inspected private interior, terminal or alias of either counts as touching this chain. Subsequent aggregate sums and their auxiliaries are recomputed from the inputs to the sums.

Use the [two scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores). Write $S$ for the sign of agreement of the two corrected parities multiplied by the indicator of distinct full hits. Use zero without distinct hits, and give malformed outputs a fixed parity. The reader always runs within its stated clock including off-promise calls. For the comparison its effective output consists of the ordinary parity restricted to the late array, the support $J$ of at most $h$ physical names, and the correction table, with any status affecting the score. Ordinary terms at other positions cancel between the two words. All internal work and any use of raw coefficients to select or reject an output have to be included when checking the distribution of this effective output.

### Observation condition

On one variation by a uniform row $u$ of length $`m_0`$, fix a tuple of data jointly independent of it. A simulator for the effective output can receive this fixed data, the base matrix when used, the old word itself and all the late data. Its only dependence on $u$ is through the following observations.

* It can inspect three ordered lists of all failed old clauses at $`u+v`$, choosing each translation $v$ from everything seen so far.
* It can use the whole answer $`Mu`$ for a matrix fixed before $u$. This includes adaptive probing of its row space. Price the matrix by
```math
       \mathcal D(M)=\min\left(1,\sum_{\lambda}
          (1-p)^{\lvert (X+M^{\mathsf T}\lambda)_*\rvert}\right),
       \qquad p=6561/16777216 .
```
Here the star restricts to the $N$ centers and the exponent denotes Hamming weight. Sum over all binary combinations of the rows.

Require mean total variation at most $`\epsilon`$ between true and simulated **conditional** output laws, given the fixed data and $u$, averaged over these data and the uniform row. Include any auxiliary matrix coins among the fixed data if comparing conditional laws. Denote the average price by $`\delta=\mathbb E\mathcal D(M)`$. The [prescribed-probe bound](what-the-parities-on-a-single-address-trial-must-contain.md#a-bound-before-drawing-the-reports) gives, for any function $f$ of the effective output and fixed data bounded by one in absolute value,
```math
       \left|\mathbb E(-1)^{u\cdot X} f\right|
                    \le \delta+2\epsilon .                        \qquad (1)
```
Indeed that bound gives the first term on the simulated law, and total variation pays the second. For zero probes $`\delta`$ is exponentially small in $N$. The same holds with up to $`pN/4`$ rows if each nontrivial combination is uniform on the centers, since then
```math
 \delta\le (1-p)^{N/4}+(2^{pN/4}-1)(1-p/2)^N.
```
Independent uniform rows suffice. Prescribed rows of low price are also allowed. Individual uniform marginals do not guarantee low price when a pair sums to $X$.

This is an upper bound even granting the solution to a simulator. There is no operation here for obtaining it from the print. Reading the entire shifted formula gives additional information. The choice between a copy and an XOR can depend on $u$ at every old position.

## Pool the low labels across the whole substitution

Keep the print and reader output fixed. Change just uninspected private terminals in the evaluation, recomputing all subsequent sums, powers, constraints and their auxiliary values, addresses and late readings from that choice. The new words need not satisfy the private chains. For any fixed possible support the candidate probability law $`P(z,y)`$ and the rule giving the selected early values at each candidate must be fixed independently of the late data. They may depend on the old measurements and true word. The following estimate permits $`\exp(O_h(k))`$ such choices, including the different supports, provided uniformly
```math
       \max_z P_z=O_h(m^{-2}), \qquad
       \sum_{z,y} P(z,y)^2=O_h(m^{-2} k^{-3}),\qquad
       P_z=\sum_y P(z,y).                                      \qquad (2)
```
The substituted average satisfies
```math
          S_{\rm syn}\ge -A_h\sqrt{k}/m                         \qquad (3)
```
simultaneously for these choices and all cuts except on late data of probability $`O_h(m^{-4})`$. Here and below the constants include the fixed bounds in (2) and in the size of the family. In the applications the family consists just of one law per support.

The [shorter substitution for indexed pins](shortening-the-substitution-on-an-indexed-pair.md#which-suffixes-have-to-vary) uses zero trailing forms and an estimate at each separate root. We also grant the [weighted comparison with restricted old information](how-much-of-the-old-source-must-reach-the-last-parity-choice.md). To use only $`k^3`$ suffix choices per root while keeping the actual trailing forms and answers, sum the centered low terms **over the entire law** before taking a moment.

Specifically, grant the [protected-gate conditional calculation](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels). For fixed $J$ take $`q=4h`$ visible latent sites, adding sites if necessary. Freeze their initial polynomials, complete polynomials with inspected internal computations and the specified incident data. For each high sum leave a share row without such inspections as the dependent row. The freeze is independent of the whole high matrix. Conditional on the freeze and that matrix, the score at a candidate has the cited conditional mean. The table sign after conditioning on hits can depend on the point and the ordered visible hits, with no other dependence on the hit list. In the absence of visible changes its value is one. Outside initial bits are fresh uniform.

The remaining random evaluations are independent through $`K=2k^5`$ distinct **points**. The address map is injective on $`(z,y)`$ and unfrozen polynomials enter only through their values there. This holds even when high labels repeat. Apply the [even Bernstein moment bound (8)](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#summing-the-errors-at-the-correct-scale) at order $`t=2k^4`$ to the weighted scores minus their conditional means. The maximal absolute term is at most $`2\max P_z`$ and the sum of variances is at most $`\sum P(z,y)^2`$. The moment norm is at most
```math
       O_h\left(\frac{\sqrt{t}}{m k^{3/2}}+\frac{t}{m^2}\right)
                   =O_h(\sqrt{k}/m).
```
Take a sufficiently large constant multiple. Markov's inequality then pays the union over $`2^{O_h(k^4)}`$ tests including **every** array mask, table, support and law, still leaving exponentially small failure in $`k^4`$. Integrate each bound over its own freeze. Apply the same argument on the original initial polynomials to every visible string indicator before freezing. The weighted visible frequencies then differ from uniform by $`O_h(\sqrt{k}/m)`$. No conditional frequency estimate at an individual root is used.

For the high step use the [count-profile factorization (3)](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#factorization-and-finite-differences). Average the suffix with conditional law $`P(y\mid z)`$ and multiply the coefficient at root $z$ by $`m^2P_z`$, using zero where $`P_z=0`$. This changes only the bounded factor outside the product over groups disjoint from the visible sites. Indeed none of the fresh low choices in such a group influences the ordered visible pattern. The changed factor is still independent of the high matrix and common to the minority profiles in that product. Divide by the uniform bound in (2) for $`m^2P_z`$ and use the [same finite differences and summed errors](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#summing-the-errors-at-the-correct-scale). The extra family costs $`\exp(O_h(k))`$ tests, absorbed by increasing the constant in the moment bound of order $`\Theta(k)`$. This gives simultaneous coefficient errors $`O_h(\sqrt{k}/m)`$.

Finally the [Fourier contraction and ideal energy calculation](the-price-of-improving-a-prescribed-public-advantage.md#the-resulting-sign) count at most $`2^{2q}`$ pairs of visible strings, with cost at most one per pair in units of the coefficient error. With fresh uniform labels, replace the signed products on visible hits by the negative absolute coefficient times the half sum of the two squares. This lower bound at a point depends only on its visible initial string. Thus the single pooled frequency estimate suffices. Replacing by the uniform string leaves a negative term of magnitude $`2^{-\Omega_h(k\log k)}`$. This proves (3).

## One chain on each of the active coordinates

Choose all $`2k`$ root coordinates and $`\rho=\lceil3\log_2 k\rceil`$ suffix coordinates. Mark one fixed chain per chosen coordinate. Give away the other measured answers. For each mark separately, require the observation condition when its row of old coefficients is the uniform $u$, freezing every other row. This is a separate bound per coordinate. The whole simulation need not factor by coordinates.

Let $T$ be the set of marked chains touched by the returned $J$, so $`|T|\le h`$. Preserve those chains exactly and substitute independent fair terminals on every other mark. Conditional on the initial data and a possible support, the candidate distribution is uniform on a slice with at least $`2^{2k-h}`$ roots and at least $`2^{\rho-h}`$ suffix values at every retained root. In particular (2) holds. No late coefficient is used to specify this slice for a given support. Apply (3) simultaneously.

Telescope the difference from the actual score, making replacements in a fixed order. At a single step include the indicator that the **returned** support does not touch this mark. On the complement the two adjacent evaluations agree. Freeze the earlier replacement coins. On the indicated event evaluate both hypothetical terminal values, introducing a bit $g$ for the inner product with $u$ before adding the known constant. Write $`S_g`$ for the two scores. The ordinary part only sees the array difference. Once the effective output is fixed the inspected early names outside the private chain can be evaluated from the fixed data and $g$, including partial XORs of the aggregate sum. Thus the bounded function
```math
                   {\bf1}_{i\notin T}(S_0-S_1)/2
```
is independent of $u$ given the fixed data and output in the sense that its evaluation takes only these arguments. Set it to zero on a touched mark without evaluating the hypothetical interiors. Its product with $`(-1)^{u\cdot X}`$ has expectation equal to the adjacent difference. Crucially there is **no conditioning** on the choice to avoid this mark. By (1),
```math
    \left|\mathbb E(S_{\rm act}-S_{\rm syn})\right|
          \le (2k+\rho)(\delta+2\epsilon) .                     \qquad (4)
```
Use the maximum cost over the separate hypotheses. The clock of a reader or any off-promise status influencing the outcome cannot be exempted as an independent choice.

## Simultaneous shifts and dependent restrictions

Alternatively fix a binary subspace $H$ of the $`26k`$ measured coordinates before drawing the rows and the late data. Require that projection onto the root is surjective with kernel dimension at least $`\rho`$. For example take all $`(z,Fz+y)`$ with arbitrary fixed linear $F$ and $y$ in a fixed suffix space of dimension $`\rho`$. The whole coset of $Z$ modulo $H$ may be given to the reader.

Mark one fixed chain in **each** coordinate. Grant the [shared shift of all rows](recovering-the-old-word-from-shifted-address-pairs.md#put-the-same-unknown-bit-into-every-shifted-row). Draw a base array $R$ of independent uniform coefficient rows and a uniform independent direction $`a\in H`$. In each marked row reprint with
```math
                            R'_i=R_i+a_i u .
```
The row $u$ is independent uniform on the $`m_0`$ old slots as above. Keep constants and all other rows. The observed print uses $`R'`$ alone, which is independent of $`(a,u)`$ by translation. The coset on this print is the same as on the base since the true measured shift is $`a(u\cdot X)`$.

Now require (1) via the observation condition on the effective output at $`R'`$ with base, $a$ and all the other fixed data supplied to the simulator. Average the prices over base and direction. The original output law is that on the observed input including any supplied coset, with no extra dependence on the base, $a$ or $u$. This differs from the separate hypotheses of (4).

For output touches $T$ set
```math
 \begin{aligned}
    H_T &= \{a\in H:a_T=0\},\\[0pt]
    w(a,T)&={\bf1}_{a\in H_T}\,[H:H_T]
      ={\bf1}_{a\in H_T}\,2^{\dim\{a_T:a\in H\}}\le 2^h .
 \end{aligned}
```
Substitute a uniform direction from $`H_T`$ added to the terminals of the observed print. The selected early values are well defined since the touched private chains have not changed. The root image of $`H_T`$ has dimension at least $`2k-h`$ and the kernel of this projection has dimension at least $`\rho-h`$. The translated uniform law again meets (2), with possibly different suffix cosets at different roots.

On a retained direction $a$ calculate $`S_g`$ from the base terminals shifted by $`ag`$. Their difference depends only on the fixed data and the effective output. On a discarded direction set the difference to zero. Then
```math
 \mathbb E(S_{\rm act}-S_{\rm syn})=
      \mathbb E\left[(-1)^{u\cdot X}w(a,T)(S_0-S_1)\right].       \qquad (5)
```
Indeed, on a retained direction the signed difference on the right is the actual score minus its score after flipping the marked terminals by $a$, times the weight. At fixed $u$, change variables from $R$ to $`R'`$ separately for each $a$. At fixed observed print and reader coins, $T$ is now fixed and the weighted law of $a$ is uniform on $`H_T`$ with total mass one. This proves (5). [Lean 4.19](../lean/SelectingUntouchedMeasurementsAtTheTruePair.lean) verifies the exact sum with arbitrary per-print sets, their index equation, the two score identities and a bijection per direction. The checked identity uses standard axioms at trust zero. The construction and probability estimates are mathematical arguments here.

Apply (1) after dividing the weighted score difference by $`2^{h+1}`$. This gives
```math
          \left|\mathbb E(S_{\rm act}-S_{\rm syn})\right|
                \le 2^{h+1}(\delta+2\epsilon).                    \qquad (6)
```
This price has no factor for the number of marked rows. A fixed-chain argument that charges every touched coordinate separately in the exponent can even get the sign wrong when using its charge as an equality in (5).

## Return to the real two words

Use either bound, with right side $e$. Averaging (3), including failures, gives
```math
                 \mathbb E S_{\rm act}\ge -A_h\sqrt{k}/m-e-O_h(m^{-4}).
```
The [actual-pair comparison](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) has distinctness mass $`p_*=(d)_{2k}/d^{2k}\ge p_0\gt0`$ for large $k$. On distinct draws, all endpoint, family, public test and optional span losses together have unconditional probability $`O(m^{-4})`$. These estimates apply unchanged because all the actual measurements still have their original distribution. In particular we have used no conditioned distribution for the reader. Thus separation at least $`1/2+B\sqrt{k}/m`$ on every promised print implies
```math
                  2p_0 B\le A_h+(m/\sqrt{k})e+o(1).
```
For exact simulation and the independent probes above, $e$ is exponentially small in $`m_0`$. This proves the claimed restricted upper bound on the actual pairs. With those probe prices, to support a constant satisfying $`2p_0B\gt A_h`$ one needs mean total variation at least of order $`1/(m\sqrt{k})`$ on some coordinate of (4), or of order $`\sqrt{k}/m`$ under the distinct simultaneous test in (6).

A public algorithm can use a shifted chain in other ways. Even [four designed lists on the recoding](three-adaptive-lists-and-four-fixed-lists-at-an-address.md) can preserve full-row score information on the blocks. Paying for the three permitted lists does not cover a fourth. No consequence for all public algorithms has been established.

## Two different selection errors

The [first check](../experiments/choosing_the_untouched_measurement_from_the_reported_tap.py) changes the first two private rows of the **same** root coordinate independently on four old slots with true mask $3$. For uniform four-bit rows $`a,b`$ their terminals are $`t_0=\mathrm{parity}(a\bmod 4)`$ and $`t_1=1+\mathrm{parity}(b\bmod 4)`$ over the binary field. The low root bit is $`1+t_0+t_1`$. At both reachable roots diagonal $2$ flips. Correct by its product with one terminal. The ordinary part uses eight address guesses and $`256`$ diagonal masks per guess, giving expected corrected sign $`(-1)^{1+t_0+t_1+t_j}/8`$ at terminal $j$.

Each fixed choice of $j$ averages zero. Select $`j=1`$ when the old clause $`(\neg A\vee B\vee Z)`$ fails on the first row and $`j=0`$ otherwise. This chooses the second terminal at $`a\in\{1,9\}`$. On all $`256`$ pairs the actual mean is $`1/64`$. Replacing the uninspected terminal yields zero. Replacing the inspected terminal gives $`1/64`$ and loses the entire difference. This control checks the support selection issue only. The signed archive at 7a98b2f8e also verified both words on four prints of $`1{,}110{,}940`$ names and $`4{,}615{,}660`$ clauses each. Each measured correction used the actual indexed terminal and diagonal.

The [second check](../experiments/weighing_the_untouched_directions_at_a_signed_power_address.py) uses the reduced five-coordinate chart before outer numbering. Vary two coefficient bits on the first share of each aggregate. Use all three root shifts and duplicate the single free suffix shift on both suffixes. The same literal failure chooses terminals $`\{3,4\}`$ in place of $`\{1,3\}`$, indexing from zero. Correct by the AND of both terminals with diagonal $1$. The two projections have ranks one and two respectively. Among the $`1024`$ base matrices and $`65{,}536`$ joint trials the substituted mean is zero, the actual mean and (5) both give $`1/256`$. Omitting the weight gives $`-3/512`$ and always weighting the two inspected shifts by four gives $`-3/128`$. These are exact chart calculations from 4e9a1bbe1. They involve no extra million-name replays and do not test asymptotic scales.

```sh
python3 -B experiments/choosing_the_untouched_measurement_from_the_reported_tap.py --literal
python3 -B experiments/weighing_the_untouched_directions_at_a_signed_power_address.py
```
