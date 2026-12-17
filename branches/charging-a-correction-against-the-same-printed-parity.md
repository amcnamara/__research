# Charging a correction against the same printed parity

December 17, 2026. BIAS, family 947, r1882. This is a sufficient comparison in the [genuine-pair test](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress). The unresolved step is to achieve it on every old unique source.

## Two computable baselines

Take $`c=1`$ in [the generated family](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) and keep [the actual and substitute scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores). A reader gets just the arity and shuffled signed proper clauses. Its coins and computation have polynomial caps including off promise. It chooses the linear parity, a support $J$ of at most a fixed $h$ physical names, and the entire Boolean correction on that support. We allow all gates, aliases and copies. Use a default parity for a malformed answer.

Use a fixed old unique word $x$, good contradiction core, and layout independent of the random measurement coefficients and late coins. The generator knows this layout. Say $`m=2^k`$, $`r=2k`$, $`k^2\le d\lt 2k^2`$, $`\sigma=\sqrt{k}/m`$. For a single draw of the print and reader tape write $S$ for the genuine sign, $`+1`$ on agreement and $`-1`$ on separation. Score zero off the event $E$ of $r$ distinct full labels. Use the same convention in all formal evaluations.

For each possible $J$ reserve by wiring one untouched affine chain per measured bit. In the evaluation only, substitute fair bits for the reserved answers. Denote the **mean** substitute score for the drawn cut by $A$. This mean averages the $`2^{26k}=m^{26}`$ measured root and suffix choices with the unmeasured suffix zero. It can still involve the unknown word.

1. Write $B$ for the mean using just the linear part of this same draw. All common readings drop out. Only the array and its copies can differ. Thus $B$ is computed exactly from the generator data and draw without $x$.
2. Keeping the correction, enumerate all assignments to at most $h$ unknown early readings with the reserved answers deleted. These are bits in the old source, unreserved chains or affine prefixes. A prefix including the reserved answer can instead be written as the proposed aggregate plus the XOR of the omitted chains and the known marker. Use this convention consistently across all proposed addresses. Any relevant constants or polarities are known. Every subsequent inspected gate is evaluated from the proposed address, and the common part of the dense parity again cancels. The minimum $D$ and maximum $F$ over these at most $`2^h`$ **means** are computable exactly and $`D\le A\le F`$. We allow infeasible early guesses for this bound. Rebuilding the print is unnecessary during this enumeration.

The costs per drawn cut are $`2^h m^{26}\mathrm{poly}(m)`$ including the evaluation of all selected positions. Neither computation supplies a reading to the cut chooser.

**Relative bound.** With failure probability $`O_h(m^{-4})`$ on the late draw, simultaneously for every cut, including every early guess,
```math
 B \ge -C\sigma,\qquad
 \max(|F-B|,|D-B|)\le \frac{C_h}{k}(|B|+\sigma).                 \qquad (1)
```
Constants need not be found to evaluate $`B,D,F`$. For an actual comparison with any reader use $D$ directly. In particular an inverse-polynomial positive value of $`\mathbb E[D-S]`$ suffices for $`\mathrm{NP}=\mathrm{RP}`$ if obtained uniformly on sufficiently large unique inputs. The other orientation works with $`\mathbb E[S-F]`$. In the first case, for instance, $`\mathbb E[A-S]`$ is at least as large, and [the support-by-support one-row recovery](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word) applies with the actual gap, divided by the polynomial number of supports and steps. Its extra guesses stay fixed across all challenges. Verification, isolation, padding and clocks are unchanged. An inverse-polynomial lower bound may be hard-coded by exponent. All expectations include failed calls. Good cores can be drawn with constant probability as there, without detecting goodness.

For a sufficient test using the linear part alone, by (1),
```math
  \mathbb E |B|\le \mathbb E B+2C\sigma+O_h(m^{-4}).
```
If $`\mathbb E B=O(\sigma)`$ or even just $`\mathbb E B\le C'\sigma`$, then
```math
        \mathbb E[B-S]=\omega(1/(m\sqrt k))
```
in the positive direction suffices. The inverse-polynomial comparison uses all draws, including the rare ones on which (1) can fail. Without this restriction use a gain dominating $`(\mathbb E |B|+\sigma)/k`$. This changes the required precision from a worst-case guarantee at an unknown constant times $`\sigma`$ to a test against the actually sampled parity. A pointwise promise on success must still be converted to this unconditional signed comparison. On the standard generator $`\Pr(E)=(d)_r/d^r`$ stays bounded away from zero and all other promise and endpoint failures on $E$ cost $`O(m^{-4})`$ [before conditioning](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair). For a smaller inverse-polynomial test with $D$ the failures must be charged at the actual precision of the test.

## The centered error pays for hitting the support

Use the [protected low-label comparison](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels), with $`q=4h`$ visible latent sites $U$ and the same support-dependent freezes. These include all inspected protected intermediates while keeping the whole high matrix independent of the freeze. Originals, copies and comparisons are included as there. Each fixed early guess only gives a fixed pattern of early readings at each proposed address before drawing the late data. Union over those guesses costs at most $`2^h`$. Use both the drawn correction and the constant zero correction with the **same** marked sites. The low empirical error and the errors in the frequencies of visible initial strings are each $`O_h(k^6 m^{-12})`$ except with probability $`\exp(-\Omega(k^4\log k))`$.

Subtract the two [coefficients (5)](the-price-of-improving-a-prescribed-public-advantage.md#then-average-the-high-labels-without-paying-for-every-parity) before taking the high average. The multiplier $`\eta`$ is replaced by $`\eta-1`$. It vanishes unless a visible site was hit. In particular if the table reads only common gates it has no effect. A group is untouched in the expansion if it meets $U$. Write $`j_i`$ for the occupancy of group $i$ in the ordered high list $I$, and $`U_i`$ for its visible sites. The factor $`G_z(I)`$ left after taking out the ordinary groups in [factorization (3)](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#factorization-and-finite-differences) now satisfies
```math
       |G_z(I)|\le 2\min\left(1,\sum_i j_i |U_i|/L\right).         \qquad (2)
```
Indeed each fresh low hit within that group is uniform on $L$ positions. Keeping distinctness inside the coefficient can only reduce this absolute bound. Summing the occupancy in at most $q$ specified groups under fresh high labels gives a binomial variable of mean at most $`rq/M=O_h(1)`$ and bounded eighth moment, by expanding into falling factorials. Since $`L=\Theta(k)`$, the eighth norm in (2) is $`O_h(1/k)`$.

Here are the changes needed in the [rounded count proof](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#a-saving-from-singly-occupied-groups). Keep its symbols $`D_{z,p},u,J,Z,B_0`$ locally. The expansion order is $u$, the occupancy of groups with positive derivative order is $J$, and $Z$ is the product over selected singleton groups. For a rounded bin, Hölder gives
```math
 \|D_{z,p}\|_2\le \|G_z\|_8 \|2^J\|_8 \|Z\|_4
   \le O_h(1/k)\exp(A_1 u-\kappa B_0).
```
Here $`\mathbb E 256^J\le\exp(255ru/M)`$ and the fourth moment of $Z$ has exactly the Poisson conditioning bound there. There is no independence requirement between those three factors. For exact counts use (2) directly at order zero.

In the [limited-independence summation](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#summing-the-errors-at-the-correct-scale), double the envelope and tail, replace $`A_1`$ by the increased constant and choose the rounding parameter sufficiently small **after** this replacement. For $`N=m^2`$ the variance term sums to $`O_h(\sqrt{k/N}/k)`$. The envelope term $`O_h(km^{1/2}/N)`$ and the tail $`O(m^{-3})`$ are smaller. The net still has $`\exp(O_h(k))`$ tests so the same order of failure $`O_h(m^{-4})`$ holds. Cauchy–Schwarz against the two norm-one rows costs at most $`2^{2q}`$ overall. Thus the difference of the two scores is within $`O_h(\sigma/k)`$ of its ideal difference with fresh high and low labels and fresh outside initial bits. The visible initial strings still have their empirical frequencies. Also, by the same proof with no marked sites and no subtraction, $B$ is within $`O(\sigma)`$ of its ideal value $`I_0`$.

## Comparing the ideal contributions

Write $`\lambda_{n,j}(w)`$ for the expected product in $j$ draws without replacement from $n$ signs with $w$ negatives. Set $`\beta=1-2w/n`$. Averaging the next sign conditionally on the list already drawn gives
```math
 (1-j/n)\lambda_{n,j+1}(w)=\beta\lambda_{n,j}(w)-(j/n)\lambda_{n,j-1}(w),
 \qquad \lambda_{n,0}(w)=1,\quad \lambda_{n,1}(w)=\beta .
```
Indeed multiplying the sum of removed signs by the product deletes each factor once. We need a comparison uniform in the weight. For $`0\le w\le d-q`$, any $`0\le t,e\le q`$, and sufficiently large $k$,
```math
 \lambda_{d,r}(w+t)\ge -m^{-5},\qquad
 |\lambda_{d-q,r-e}(w)|\le C_h'\big(\lambda_{d,r}(w+t)+m^{-5}\big).       \qquad (3)
```
To see this, the two population means differ by $`O_h(1/d)`$. If the absolute full mean is below $`1/48`$, both absolute means are below $`1/32`$. Once $`j/n\le1/1024`$, induction in the displayed recurrence bounds either absolute moment at order $j$ by $`16^{-j}`$. Thus both final moments are $`o(m^{-5})`$.

Otherwise orient each population to have positive mean $`b=|\beta|\ge1/64`$. Its consecutive moments $`x,y,z`$ at orders $`j-1,j,j+1`$ obey
```math
        by/2\le z\le by,\qquad b(by-z)\le 2(j/n)y
```
whenever $`bx/2\le y\le bx`$, $`x\ge 0`$ and $`4j/n\le b^2`$. These follow by substitution in the recurrence. The [two induction steps](../lean/VisibleHitOnSignedParity.lean) are checked as `VisibleHit.central` and `VisibleHit.step` over rational numbers. It follows that the oriented moment at order $j$ lies between $`b^j\exp(-O(j^2/n))`$ and $`b^j`$, by multiplying ratios, since $`1-a\ge e^{-2a}`$ for $`0\le a\le1/2`$. Here $`j^2/n=O(1)`$. The powers differ by a bounded factor because the bases are bounded below, their difference is $`O_h(1/d)`$, and the orders differ by at most $q$. The full order $r$ is even so restoring the original signs preserves its positivity. This proves (3).

Let $f$ be the parity sign restricted to the array as a function of the $d$ initial bits. Use normalized Walsh coefficients. With $`p_*=\Pr(E)`$ the pure value is
```math
        I_0=p_*\sum_{R\subseteq [d]}\widehat f(R)^2\lambda_{d,r}(|R|).
```
This follows by autocorrelation at a fixed hit set and averaging over uniform distinct hits. It also gives the claimed lower bound for $B$ using (3) and Parseval.

For visible initial string $`\alpha`$ write $`g_\alpha(P)`$ for the coefficient of the restriction of $f$ to that string, at outside mask $P$. Conditional on $E$, a visible hit subset $u$ and its ordered pattern, the remaining hits are a uniform subset of size $`r-|u|`$ outside $U$. The conditional mean of the table sign sees only the visible pattern and fixed data. On subtracting the pure value, the difference vanishes at $`u=\varnothing`$. At any other $u$ its magnitude after averaging the outside bits and hits is bounded by
```math
    \sum_P \left(g_\alpha(P)^2+g_{\alpha+u}(P)^2\right)
               |\lambda_{d-q,r-|u|}(|P|)|.
```
This uses $`2|ab|\le a^2+b^2`$. This bound is at most two and has lost all dependence on the point except through $`\alpha`$. The distribution of $u$ in the ideal calculation is independent of that string. Hence replace the empirical string frequencies by uniform at cost $`O_h(k^6 m^{-12})`$. Each of the two squares now has mean
```math
       \sum_{T\subseteq U} \widehat f(P\cup T)^2
```
by Walsh orthogonality. Apply (3) with $`e=|u|`$ and $`t=|T|`$. The visible-hit probability given $E$ is at most $`qr/d=O_h(1/k)`$. Restoring its weight and $`p_*`$, the ideal contribution to the absolute difference is at most
```math
     O_h(1/k)\,(I_0+p_*m^{-5})+O_h(k^6 m^{-12}).
```
Use $`I_0\le B+O(\sigma)`$ and the centered comparison. All estimates hold simultaneously. This proves (1).

## Both terms can matter without giving a search signal

As the supervisor pointed out, take zero parity and inspect one uniformly random diagonal bit. Conditional on a full-distance reading the mean sign drops from one to $`1-2r/d`$. Thus the order $`1/k`$ term at large positive score is necessary, even for one inspected name. On the synthetic side the average mass of $E$ over prints is $`p_*`$.

For the smaller scale, begin with [the equal-gain law](one-public-parity-law-with-equal-gain-at-every-legal-address.md), which uses only group parities. Add a uniformly chosen physical diagonal to its linear part. On passing prints, at every distinct address with calibrated excess $a$, the new excess is $`(1-2r/d)a`$. Now add the product of that diagonal and a common old bit. If the bit is one this restores $a$ simultaneously on all those addresses. We can choose a constant one instead for a one-position control. The gain is $`2ra/d`$. The calibrated excess is at least a constant times $`\sigma`$ on passing prints. Thus even at the calibrated scale one cannot discard terms of order $`\sigma/k`$. More explicitly the law's **mean** signed synthetic improvement has this lower order after averaging over prints, since $E$ has constant mass and failed tests have negligible mass. Its pure mean has order $`O(\sigma)`$ by the pure lower bound and nonpositive sign on passing prints, so the absolute pure score has that same upper order in expectation. The gain is matched at each retained address. It supplies no evidence about which address is genuine.

## Which hidden value survives all the addresses?

Here is a way to use the same comparison when the law has a lower success guarantee on genuine words. It can certify a gap even when *each* substitute address in isolation admits a favorable early guess.

The [averaging observation in Remark 4.4 of Ben Daniel, TR26-246](https://eccc.weizmann.ac.il/report/2026/246/download/#page=13) needs a literally identical description across designations. Keep it here by marking a candidate only in the scorer. [Theorem 1.4 there](https://eccc.weizmann.ac.il/report/2026/246/download/#page=3) asks for pruning on both singleton and doubleton circuits and concludes nonuniform containment. We use neither hypothesis nor conclusion. The uniform substitute for the covering argument here is a small dual probability vector per generated print.

Fix the generator and reservation conventions above. Let $V$ be the candidate set of measured addresses $a$ with distinct full labels and nonzero latent endpoints. Discard the whole comparison by emitting zero if $V$ is empty, if [premise 1](a-prescribed-public-advantage-without-a-known-word-or-address.md#late-coefficients-and-promise) fails, if a high list uses at most $k$ groups, or if any required public check fails. These tests are polynomial in the generating reduction. A reader's promise may include [the span condition](one-public-parity-law-with-equal-gain-at-every-legal-address.md#a-span-check-on-the-generated-prints) with its stated negligible failure probability. No assumption about the genuine address is a check. After these gates the untested premise 2 fails with unconditional probability at most
```math
         m^2 L^{k/2}(2^{-f}+L^{-k})=m^{-\Omega(\log k)}
```
by [the full suffix calculation](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator), with $f$ denoting the free suffix length. The probability is charged **before** any adaptive selection, and the verifier need never enumerate those full suffixes.

Assume on every sufficiently large promised input the probability of separation over reader tapes is at least a known $`\tau`$ in $`[0,1]`$, possibly a public rational function of the print computable with polynomial bit length. At the candidate $a$, a tape producing support $J$ has a separation bit $`s_{a,J}(b)`$ for each of the possible early guess strings $b$. Use a fixed deletion convention per support. Thus at the true address the bit for the true string $`b_J(x)`$ is exact. At every other address use that *same* string. Corrections on partial XORs require removing the reserved answer before fixing this string. A different support can have a different reserve.

Use a polynomial-size explicitly given rational polytope $`\mathcal P`$ in which each $`y_J`$ is a probability vector on the early strings. Require it to contain the point $`y_J=\delta_{b_J(x)}`$ simultaneously for all supports. Products of simplices always suffice. One can identify marginals of identical affine forms of $x$ and use any additional valid consistency constraints. The polytope itself must be constructed in uniform polynomial time without $x$. Do **not** impose that every candidate is the measured address of the same word.

Define the following affine objective, where $J$ inside the expectation is the random output support and may depend on the whole print.
```math
 p_a(y)=\mathbb E_{\rm tape}\sum_b y_J(b)s_{a,J}(b),
 \qquad
       \rho=\max_{y\in\mathcal P}\min_{a\in V} p_a(y).
```
If $`\rho\le \tau-\epsilon`$ on an inverse-polynomial fraction $`\pi`$ of the draws **passing the gates in unconditional mass**, this suffices for $`\mathrm{NP}=\mathrm{RP}`$. Require fixed inverse-polynomial lower bounds on $`\epsilon,\pi`$ uniformly for all sufficiently large unique sources with a good core, as above.

Indeed estimate the coefficient of every $`y_J(b)`$ for every $a$ using independent pilot tapes on this same print. Score zero on a support mismatch. There are only polynomially many coefficients. With $R$ the polynomial number of supports, additive error $`\epsilon/(8R)`$ per coefficient costs polynomially many tapes by Hoeffding and a union bound with failure at most $`m^{-\log m}`$. This gives error at most $`\epsilon/8`$ uniformly over $`a,y`$. If the estimated value is above $`\tau-\epsilon/2`$ emit zero. Otherwise linear programming duality gives computable weights $`w_a\ge0`$ summing to one on $V$ such that on good estimation
```math
              \sum_{a\in V} w_a (p_a(y)-\tau) \le -3\epsilon/8
                      \qquad \text{for all } y\in\mathcal P .
```
Use the dual weights on the candidate inequalities, or minimize the worst weighted payoff by dualizing the maximization over the explicit polytope. Exact rational LP takes polynomial bit complexity here. Set all weights outside $V$ to zero. On a fresh reader tape evaluate the score
```math
              w_a\big(s_{a,J}(b_J(x))-\tau\big).
```
The mean on the true candidate is nonnegative except for the negligible untested failures. If it is outside $V$ the weight is zero. The mean on a uniform substitute is at most $`-3\epsilon/(8m^{26})`$ on accepted good estimates. Elsewhere it is zero on rejection and bounded by one on bad estimates. Thus the actual minus substitute mean is at least $`3\pi\epsilon/(8m^{26})`$ up to negligible error. One can round rational means to binary with negligible error for a fixed polynomial clock.

For the reduction split this bounded score by the **fresh** output support, putting both the bit and the threshold term to zero on mismatch. For each support the [one-row argument](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word) uses the same deletion and a fixed correct early guess. The weights, public checks and pilot estimates may depend on the challenged row in the print. Recompute them before testing either proposed response, with no information given about which response is real. Thus the two evaluations use exactly the same print, weights and output cut. Arbitrary bounded scoring in place of a sign works by linearity. This justifies the transfer even when pilot randomness affects the selected set. It would fail to use an oracle for $`b_J(x)`$ that depended on the varying challenge.

## Signed check and the obstruction to using it

[The test](../experiments/comparing_one_corrected_cut_at_all_the_signed_addresses.py) at `9457ad945` uses the [reduced printed instance](one-public-parity-law-with-equal-gain-at-every-legal-address.md) at seed 400 and relabeling 847. It verifies both genuine words against all 4,614,867 clauses and calls the existing reader on the 1,110,940 numbered names. The generator separately checks all 32 measured settings. The physical probe is 734324, the complemented first old bit on this signing. The code tries both polarities. The reader does not get its value. These reduced parameters test the observable algebra only.

* In the calibration check, the exact loop-tweaked pure separation rate is $`1/2`$ at each of eight images. The two corrections give $`1/2`$ and $`10134233/16777216`$ at **every** image including the genuine 142, counting all fallback tapes.
* In the joint test choose a uniform target image $v$ and a uniform group parity $P$. At one loop hit by $v$ add the product of this loop with $`(P\cdot v)\oplus{\bf1}_{u=c_v}`$, where $u$ is the physical probe bit and $`c_v`$ is the parity of the target's zero-based index in sorted order. At $v$ separation is exactly that indicator. At every other image $w$ the random character is still uniform since either $w$ or $`w+v`$ is tested, and both are nonzero. Thus at any candidate the success possibilities are $`7/16,9/16`$ as $u$ varies. With the marginal of $u$ identified across all supports, the LP value is $`1/2`$. Uniform averaging over images and uniform mixing over $u$ certify dual and primal equality. The actual rate was $`9/16`$. Complementing all targets' required bits gave $`7/16`$ on those same actual words and the same $`1/2`$ substitute score.
* Consequently this joint test alone gives no uniform genuine floor above $`1/2`$. In fact if one varies the affine answers while keeping the print's recovered list and the old probe independent of them, a uniform genuine image cancels the effect. Choosing the better polarity separately after scoring would use a hidden answer.

A clean `git archive 9457ad945 experiments lean/VisibleHitOnSignedParity.lean` reproduced the rates with Python 3.13 and `python3 -B experiments/comparing_one_corrected_cut_at_all_the_signed_addresses.py`. With the project math dependency on the Lean path, `lean -t 0 -DwarningAsError=true lean/VisibleHitOnSignedParity.lean` on Lean 4.19.0 reported just `propext`, `Classical.choice` and `Quot.sound` for both lemmas at `e4f254e57`. The Fourier bounds, probability estimates, public operations and conditional search reduction are mathematical arguments, outside this finite Lean check.
