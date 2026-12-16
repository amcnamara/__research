# Both halves of a public walk after the reader sees the clauses

December 16, 2026. Family 947, BIAS, r1871. The [two-position correction](choosing-a-cut-by-the-number-of-changing-diagonal-positions.md#an-actual-correction-at-distance-two) makes the mean product of signs **negative** even on two independent uniform steps. Thus simply squaring a walk eigenvalue would give the wrong answer. We can pay for this by using the very same printed steps with a small extra weight on neutral pairs. This gives two different conclusions. The first is a limitation on simultaneous cuts. The second is a search implication for an actual reader.

## Bounds on the fixed public family

Use the [same inputs](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#inputs-and-decisions) throughout. There are $`m=2^k`$ source names. The number $d$ of diagonal positions and the address length are both $`2^{\lceil\log_2 k^2\rceil}`$. The walk computes all $`2k`$ enabled flips and all field polynomials have $`K=2k^5`$ coefficients. The true pair consists of the two array readings at the unique source solution. Their latent vectors are nonzero and different. Let $`1\le t\le k`$, possibly depending on $k$, and promise that at most $`2t`$ diagonal positions change. Fix the maximum number $h$ of individual positions in the correction to an unrestricted parity.

The following statements hold even when the address has full rank after taking every affine consequence of the entire formula derivable in Boolean polynomial calculus through degree $`\Omega(m)`$. The meaning and constant of this rank condition are specified below.

1. **Simultaneous guarantee.** There are honest two-word prints in this family with formal readings covering every address. Each reading satisfies every affine and quadratic consequence at the stated proof degree. Even after inspecting the entire print, no distribution on the allowed cuts, regardless of computing time, has excess over one half greater than
```math
             \frac{1+O_h(t/d)}{2\binom dt}                        \qquad (1)
```
on every formally admissible independent pair at once. These test assignments need not satisfy the original clauses. The conclusion applies to providing a uniform guarantee on that set of candidates. It does not prohibit choosing the right bit on the actual pair.

2. **Actual input.** For polynomial-time computable $t$ there is an explicit threshold $`\beta_t`$ of the form (1). If for some fixed $`c\gt0`$ a uniform randomized polynomial-clock procedure returns a corrected cut with success at least
```math
                 \frac12+\beta_t+m^{-c}                           \qquad (2)
```
on the actual pair on every sufficiently large promised print, then $`\mathrm{NP}=\mathrm{RP}`$. In particular [the signed BIAS implication](two-public-words-with-a-local-correction-to-the-cut.md) would apply. This is conditional. It gives no unconditional time lower bound for a reader on the actual words.

Together with the [explicit reader](choosing-a-cut-by-the-number-of-changing-diagonal-positions.md) this locates the useful distance scale at full address rank. At $`t=O(k/\log k)`$ the reader gives inverse polynomial excess. Improving its asymptotic leading constant by any fixed positive fraction uniformly on that family would already give the search implication. If $`t=\omega(k/\log k)`$, **any** inverse polynomial excess uniformly would suffice, since $`\binom dt\ge(d/t)^t\ge k^t`$. The unrestricted radius on this layout is $k$. The previous [rank comparison](getting-square-root-advantage-from-unsatisfied-dummy-prefixes.md#why-a-stronger-uniform-guarantee-would-find-the-source) covered that endpoint with high address bits pinned directly. Such pins are removable by the local affine filter.

## Keeping every address after affine and quadratic filtering

For degree $D$ use [the binary proof space](when-every-certified-affine-projection-keeps-both-words.md#the-method-under-test) $`W_D`$. Clauses enter as their violation indicators. Close under sums and multiplication by single variables when the parent has degree below $D$, reducing squares. An affine substitution preserves this closure when every initial image belongs to the destination proof space.

Start with any proper unique formula on the first $`m/2`$ names, padding by pins if needed. Add $d$ marker bits $`z_i`$. Use **one** further guard $g$ and the [contradictory core](why-an-affine-symmetry-can-fix-both-public-words.md#cores-at-growing-widths) $F$ on $`r=3\lfloor m/108\rfloor`$ private names $Y$. Take a good core with $`8r`$ clauses, no low-degree consequence
```math
              W_D(F)\cap P_2(Y)=\{0\}
```
for $`D=\lfloor\lfloor\eta r\rfloor/1000\rfloor`$ and the absolute expansion constant $`\eta`$ in that construction. Here $`P_2`$ denotes functions of degree at most two. Require each marker or private variable at one to imply $g$. For each clause $`(a,b,c)`$ of $F$ compute $`u=g\land\neg a`$ with its three defining clauses and add $`\neg u\lor b\lor c`$. Give every short clause its full proper padding. Pin unused names to zero. There is room since $`1+d+9r\le m/2`$ for large $k$. Duplicated clauses can be removed. A genuine solution has $`g=0`$, so all the extra names vanish and uniqueness is preserved.

The effective address is
```math
                     \alpha(x,z)=R(1,x)+z,                         \qquad (3)
```
where $x$ is the old part of the source. Each row is still a sum of the prescribed number of affine chains. Thus the actual address is $`R(1,x)`$. For **any** target address $y$, fix the genuine $x$, set $`g=1`$, set $`z=y+R(1,x)`$, keep $Y$ formal and compute all the gates. Use either reading at $y$. Early positions are affine in $Y$. All late positions are constant in $Y$, since the effective address is fixed. Aliases and signs preserve affineness.

Each violation becomes zero or one of the violations of $F$. This remains true when the address coordinates themselves are pinned to $y$ or when a particular formal array reading is pinned. Therefore any line whose image has degree at most two becomes identically zero. In particular both readings with $`Y=0`$ satisfy every affine and quadratic line in the full proof space. They even satisfy all its lines using only positions constant under this substitution. Consequently all addresses survive simultaneous restriction to the derived affine and quadratic lines, and the address projection of the affine relaxation has rank $d$. This statement concerns *all lines of low output degree* under a linear proof-degree cap. An initial ternary violation of the active guard can have degree three in $Y$. There is no claim that a false reading passes a check of every original clause.

## A change of measure on two printed lists

Choose independent uniform coefficients in the field polynomials producing the initial latent vector $v$ and the shares and pads for the first $`2t`$ flips. Leave all remaining step polynomials zero. These remaining steps all toggle index zero an even number of times. Retain the full comparator, with full limits, and the full printed layout. Its selector can be fixed. At a single address the first flips are two independent lists of uniform indices $`I_1,\ldots,I_t`$ and $`J_1,\ldots,J_t`$. This is before any conditioning. The final latent vector is $w$.

For $`0\le s\le t`$ let $`E_s`$ require distinct indices within the first $s$ of each list and $`I_i=J_i`$ for all $`i\gt s`$. No disjointness between the two initial segments is imposed. Then

```math
 p_s=\Pr(E_s)=d^{-(t-s)}\left(\frac{(d)_s}{d^s}\right)^2,
 \qquad (d)_s=d(d-1)\cdots(d-s+1).
```

Write $`Q=\max(1,4h)`$, $`u=Qt/d`$, $`\rho=64u^2`$ and put

```math
    w_s=\frac{\rho^{t-s}}{\sum_{j=0}^t\rho^j},\qquad
    W=\sum_{s=0}^t w_s\,\frac{\mathbf 1_{E_s}}{p_s}.              \qquad (4)
```

The events can overlap. These weights are for **scoring**, with no change of the algorithm's input or public exposure. In expectation they give the mixture choosing $s$ with weight $`w_s`$ and conditioning on that event. Conditional on it the effective change is the symmetric difference of two independent uniform $s$-subsets. The remaining positions are paired and cancel. They are still on the print.

The falling-factorial ratio in $`p_s`$ is at least one half by the collision union bound, since $`s\le k`$. Thus

```math
  0\le W\le M=4(t+1)\max\{1,(64Q^2)^t\}=m^{O_h(1)}.
```

Indeed $`\rho d\le64Q^2`$. Even a rare requirement of many exact equalities is fully paid. The probability of an illegal pair under the mixture, and our threshold, are

```math
 R_t=\sum_{s=0}^t\frac{w_s}{\binom ds},\qquad
 \pi_t=R_t+(1-R_t)2^{1-d},\qquad
 \beta_t=\frac{\pi_t}{2(1-\pi_t)}.                              \qquad (5)
```

The first term accounts for equal subsets. Otherwise, of the uniform translates of a nonzero change, exactly two make either word zero. For $`0\le j\le t`$,
```math
 \frac{\binom dt}{\binom d{t-j}}\le\frac{d^j}{(t)_j}\le(ed/t)^j.
```
The last inequality follows by taking the largest $j$ factors in $`t!`$ and using $`t!\ge(t/e)^t`$. Hence

```math
 \frac1{\binom dt}\le R_t\le\frac1{\binom dt}\frac{1}{1-64eQ^2t/d}
```

for sufficiently large $k$. This proves the asymptotic form (1) for $`\beta_t`$.

## A shorter pair pays for every local observation

Here is the sign calculation at one address for a fixed cut description. It works before selecting the cut. The next section pays for selection **after** the print is exposed.

Let $U$ include the vertices touched by observed local gates and by **all** observed varying cells. Include endpoints of each cell, and at most four endpoints of any pair control. Its size $q$ is at most $Q$. Values of observed earlier source and chain positions at this address are fixed for this calculation. The dense parity on common names cancels. Freeze the entire polynomials supplying any inspected intermediate field values and those supplying $`v_U`$. A product share or one of its intermediate gates uses at most two marked rows in the [protected multiplication](how-to-hide-one-walk-step-on-the-actual-public-positions.md#one-unseen-row). There is an unobserved share row for large $k$. Conditionally the step indices are still independent uniform and all initial bits outside $U$ are independent fair bits.

We need the single-address bijection in that reference in the following precise form. If two index lists have the same pattern of hits to $U$ with the same values on hits, changing the shares of the unused row realizes the change of indices. At each multiplication adjust only the free incident pads so that all other rows and their observed intermediate sums stay fixed. At an inspected vertex the final equality result stays fixed, so its remaining output share and the partial XORs are fixed as well. This is a bijection between the fibers of any two such lists. It also fixes the observed field intermediates since no frozen row or pad is changed. The [stateless multiplication and its original simulation](https://web.cs.ucla.edu/~sahai/work/circ-rerevised.pdf) supply the underlying share method. The extra decoder and ordered prefix checks use the cited local bijection.

Conditioning on $`E_s`$ just selects some of these fibers. Conditional on the observed values and the hit pattern, the first $s$ positions in the two lists therefore give **independent** ordered samples without replacement off $U$ for the misses. The equal pairs beyond $s$ can be integrated out. Their own miss values may be coupled, but they have no net effect. Conditioning on the observed correction does not expose an outside initial bit, since we put every varying endpoint in $U$. This last step uses that the nonlinear positions are individual cells or common names. A position computing a parity of many varying cells is outside the hypothesis.

For $`a=v_U`$, pull the ordinary parity back to a sign function $`f_a`$ on the $`d-q`$ outside bits of $v$, using the array word. Define
```math
      A_P(a)=\widehat f_a(P)^2,\qquad \sum_P A_P(a)=1
```
with normalized Fourier coefficients on the outside cube. At frequency $P$ let $`X_s`$ be the absolute expected character of a uniform $s$-subset of the outside vertices. Equivalently it is the absolute normalized Krawtchouk value at $`|P|`$. In particular $`X_0=1`$.

Consider the number of hits in one initial segment of length $s$. Its probabilities and their elementary bounds are
```math
 p_{s,i}=\frac{\binom qi\binom{d-q}{s-i}}{\binom ds},\qquad
 p_{s,0}\ge1-u,\qquad p_{s,i}\le u^i\quad(i\ge1).
```
For the last bound choose $i$ specified vertices in $U$ and use the chance they all occur. Conditional on $`i,j`$ hits, write $z$ for their net change on $U$. The outside frequencies are multiplied by the signed eigenvalues for the two samples of sizes $`s-i,s-j`$. This follows directly by taking the expectation of each character under independently sampled translations. The two corrected signs have additional factors independent of the outside initial vector and of these miss values, conditional on the observations.

If $`i=j=0`$, both corrections agree and the contribution at $P$ is exactly $`A_P(a)X_s^2`$. For other counts it is bounded below by
```math
      -\frac{A_P(a)+A_P(a+z)}{2}\,X_{s-i}X_{s-j}.
```
This uses twice the absolute product bound on the two Fourier coefficients. The bound no longer depends on any observed intermediate values. Average it over hits and then over uniform $a$. Translation by $z$ preserves the average of the energy. Thus for fixed $P$ the lower bound is the average energy times
```math
 D_s^2-2D_s H_s-H_s^2,\qquad
 D_s=p_{s,0}X_s,\qquad H_s=\sum_{i=1}^s p_{s,i}X_{s-i}.
```

Write $`B_0=0`$ and $`B_{s+1}=u(X_s+B_s)`$. Then $`0\le H_s\le B_s`$, while $`D_s\ge X_s/2`$ for large $k$. Let $`L_s`$ be the last displayed lower bound without the energy, and let $`G_s=\sum_{i=0}^s\rho^{s-i}L_i`$. The following inequalities establish positivity.
```math
 \begin{aligned}
 L_s&\ge D_s^2/2-3H_s^2\ge X_s^2/8-3B_s^2,\\[0pt]
 G_s&\ge (X_s+B_s)^2/16.
 \end{aligned}
```
Indeed the second inequality holds for zero. At a later step the inherited term $`\rho G_{s-1}`$ is at least $`4 B_s^2`$ by (4) and the recurrence. Add this to the first inequality. Consequently the entire normalized mixture has nonnegative mean sign after these two averages.

## Uniformity after the clauses have been read

Fix the source, early rows and a set of $`N=2^b`$ different addresses for the comparison. For each address fix the proposed values of the early common positions independently of the late coefficients. This includes (3) with an arbitrary target and a fixed private setting, or replacing designated early outputs during scoring. The following argument uses no conditioning on the address selected by the chooser.

There are $`2^{O_h(k^4)}`$ effective cut descriptions on the print. A dense parity uses only the $`d(d+1)/2`$ array coefficients in the sign product, the $h$ positions have $`O_h(k)`$ bits of description, and the table has constant size. This count includes any possible output after inspecting the whole print and using any tape. It does not bound the computation used to make that choice.

For a fixed description let the random score at each address be $W$ times the product of the two cut signs. After the indicated freezing, the scores depend on the remaining polynomials only through their final letters there. They are independent on every set of at most $K$ addresses, by polynomial interpolation. Center each by its own conditional mean. Bound that mean below by the sum of the no-hit and hit estimates above, **before** averaging $`a=v_U`$. This lower bound depends only on $a$, has absolute value at most one by the energy sums, and no longer depends on any frozen intermediate values. It is therefore itself independent through $K$ addresses over the unconditioned initial-vector polynomials. Its mean is nonnegative by the geometric estimate. The two applications of concentration are essential. A frozen polynomial can be evaluated at many places, so treating every intermediate as independently sampled would be invalid.

In either comparison take the even moment $`j=2k^4\le K`$. For variables bounded by $M$ in absolute value, the [pairing calculation](getting-square-root-advantage-from-unsatisfied-dummy-prefixes.md#uniform-synthetic-comparison) gives probability at most
```math
          \left(\frac{4M\sqrt j}{\tau\sqrt N}\right)^j
```
for the absolute centered average to exceed $`\tau`$. For the first use apply it conditionally, then integrate. The second use needs only a bound of one. Also apply the estimate to $W$ and to $W$ times the legality indicator. Taking $`\tau=k^3 M/\sqrt N`$ pays for the entire menu with exception probability $`\exp(-\Omega(k^4\log k))`$ for large $k$. The three consequences on the resulting **same** print are

```math
 \begin{aligned}
 \overline{W(-1)^{C(X)+C(Y)}}&\ge -2\tau\quad\text{for all cuts},\\[0pt]
 |\overline W-1|&\le\tau,\\[0pt]
 |\overline{W\mathbf 1_{\mathrm{legal}}}-(1-\pi_t)|&\le\tau .
 \end{aligned}
```

For the simultaneous claim take $`b=d`$, all addresses, the formal settings above and one fixed old word. Then $`\tau=o((t/d)/\binom dt)`$, since $`\log M=O_h(k)`$ and $`\log\binom dt=O(k\log k)`$. The real address is legal with probability bounded away from zero. Both lists have distinct entries internally with probability at least one quarter. Given this, they agree as sets with probability $`1/\binom dt`$, and a distinct pair of sets loses only $`2^{1-d}`$ to the nonzero requirement. Hence choose a single good print with a legal real pair. All the formal readings tested here survive the indicated restrictions. On the legal pairs, use the mass proportional to $W$. The score in probability units on these pairs is at most
```math
              \frac{1+3\tau}{2(1-\pi_t-\tau)} .
```
Indeed removing illegal pairs cannot increase total unnormalized separation. This is an upper bound on the weighted mean of every distribution over cuts as well. A worst pair has at most that success. This proves (1).

## The cost on an actual two-word input

Assume (2) with an explicit parity and correction, or use [the bounded evaluator conversion](two-public-words-with-a-local-correction-to-the-cut.md#the-operation-that-would-suffice). Cap all calls, including the ones outside the promise. Replace a malformed output by a fixed cut. Fix a unique source and put $`b=\lceil Ck\rceil`$. Here $C$ is a constant chosen after $h$ and $c$, large enough that $`\tau=o(m^{-c})`$. In (3) use independent uniform affine rows on the old source for the first $b$ bits, with independent rows in **each** of the $`\log_2 d+2`$ summands, and zero old rows in the remaining bits. Include the single marker in the first summand of each bit. This fits for all sufficiently large $k$. There is no exception for rank. At the true source all markers vanish and the suffix of the address is zero.

For any good core $F$ the weighted **actual** sign, in expectation over the rows, late coefficients and reader tape, is bounded above by
```math
     \pi_t-(1-\pi_t)(2\beta_t+2m^{-c})=-2(1-\pi_t)m^{-c}.
```
Indeed the print with a legal pair meets the promise of (2). Its other source extension is impossible because of $F$. On an illegal draw we charge the full positive sign even if the reader fails. The change of measure (4) has mean one independently of the chosen address.

For comparison use the [one-row procedure](when-two-local-bits-can-use-a-printed-parity-of-the-whole-block.md#acquiring-the-private-word-from-the-gap), with the following details for the weights and the guard.

* For each fixed set of at most $h$ selected correction positions reserve, in each low address bit, one raw chain whose private positions and copies are outside that set. There are enough summands. Replace its answer by a fresh fair bit **only for scoring**, propagating through the address sum, its partial XORs and all subsequent gates. Recompute $W$ and the two array readings there. The printed input and the chosen cut stay the same.
* At the end of the substitutions the synthetic address is uniform on the $`N=2^b`$ words with zero suffix. For a fixed set, fixing this address together with the early rows and genuine source fixes every substituted bit and early gate value, independently of the late coefficients. The simultaneous estimates therefore apply with the particular reservation for **each** description. They hold for the selected one even if that choice uses all the coefficients. The synthetic mean is at least $`-2\tau-M\exp(-\Omega(k^4\log k))`$.
* Partition the difference by the exact selected set, counting a mismatch as zero **without conditioning**. Divide scores by $M$ and telescope in the $b$ substitutions for each set. The number of sets is polynomial in $m$ for fixed $h$. Some set and step have absolute gap at least an inverse polynomial $`\gamma`$. After a possible sign reversal the gap is positive. Freeze all other rows, late coefficients and earlier substitute coins. Since each normalized difference is bounded by two, at least a $`\gamma/4`$ fraction of freezes preserve gap at least $`\gamma/2`$.
* For this comparison guess the $b$ address bits with the challenge contribution removed, and at most $h$ selected early values with that same contribution removed. The high suffix is known. The challenged row $`R_*`$ varies over coefficients on the old names and one constant. Its marker term is zero. No private prefix or copy of this chain is selected. A partial sum in the address XOR may include this row. Its value is then the guessed offset XOR the answer, and its copies change accordingly. Thus the correct guesses are fixed for **all** $`R_*`$. Physical signs may be applied afterwards. There are at most $`2^{b+h}`$ guesses, with no guess of the private core, full source or high field bits.
* Recompile on each query. Score the same returned cut at both challenge answers, using the guessed address, the recomputed late circuit and the selected early values. The dense early parity cancels. Let $`S_0,S_1`$ denote the two normalized weighted products, zero on a set mismatch. Then $`(S_0-S_1)/2`$ has correlation with $`(-1)^{R_*\cdot(1,x)}`$ equal to the normalized difference between the true answer and a fair replacement. This identity allows different weights at the two addresses. Their values and the normalizer have polynomial bit lengths. Convert to a sign by dyadic rounding with additive error below $`\gamma/8`$ in the mean.

Use [Goldreich and Levin, Lemmas 1 and 4](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=4). More explicitly, use independent uniform shift vectors and all their nonempty subset sums, at least $`64(m+1)/\gamma^2`$ sums and at most twice that many plus one. Guess the target signs on the generating shifts. At each unit vector multiply the shifted answers by the corresponding guessed subset signs, with both global orientations tried. At the correct guesses on a good freeze the votes from different subset sums are pairwise independent with fresh reader coins and have bias at least $`\gamma/4`$ towards the desired sign. Variance and a union bound give the whole word with probability at least three quarters. Try every set, step and guess, repeat the independent freezes $`O(1/\gamma)`$ times with a large enough multiplier, and check every proposed word. The entire cost is polynomial even off promise.

One can draw the contradictory core **once before all these trials**. Use 24 independent partitions into triples and independent signs as in the cited core argument. Sorting by independent random keys of $`4\lceil\log_2 m\rceil`$ bits in each partition and declining on a tie costs $`o(1)`$ probability. Conditional on no tie the partitions are uniform. With probability $`1-o(1)`$ the core is good. The entire gap proof was for **every fixed good core**, so this failure probability is charged once to verified search and need not be smaller than the inverse polynomial gap. Apply [Valiant and Vazirani isolation](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=4) before padding the old source, preserving each selected word by deterministic gate extensions. Check candidates on the original input. Polynomial repetition and direct search at finitely many small lengths establish (2)'s implication. Under that hypothesis search can also be run on both marked arms of the original signed task. No equality between classical and quantum complexity classes is assumed in the reduction.

## Verification and limits

* [Two lists on the signed positions](../experiments/shorter_walks_for_the_signed_diagonal_comparison.py), `ec5b7d193`, checks all **271,904** ordered raw lists at $`(d,t)=(4,1),(4,2),(4,3),(6,2),(8,2),(8,3)`$. The test checks every endpoint multiplicity, including the complement restriction $`s+|z|/2\le d`$. The histogram uses an independent trial weight. The estimate uses (4) separately on seven parameter choices. At $`d=4096,t=5,Q=q=1`$, fourteen frequencies give a negative final-length estimate before mixing. All are nonnegative afterwards and the return factor over $`1/\binom dt`$ is about $`1.087`$. The leading asymptotic need not yet be useful at small sizes. For example $`d=256,t=8,Q=4`$ gives $`\rho=1`$.
* The same code checks the six [physical corrected cuts](../experiments/using_one_visible_change_to_correct_the_diagonal.py) on all sixteen addresses at the reduced four-index layout of 50,436 names. Every unweighted product has mean $`-1/4`$. Weighting the coincident indices by the extra term in (4) gives mean $`(\rho-1/4)/(1+\rho)`$. Nonnegativity in this test starts at exactly one quarter.
* [One common guard](../experiments/a_single_guard_behind_the_entire_public_address.py), `9d9c6e1d5`, uses 64 source names, **52,476** total positions and **220,319** signed clauses. The small six-name core uses the twenty triples once each and covers all 64 private words. Its degree-three violation coefficients are the identity, so no nonzero combination has degree two to continue multiplication at this cap. Across sixteen addresses and both readings, all 7,050,208 clause images were scored on the entire private cube. Each reading had exactly the twenty indicated nonzero images, all names affine, twelve addresses active and four dormant. Both real words passed every clause. Five of six cuts separated the real words. This is a reduced degree-three check. The growing proof uses expansion.
* [The recurrence](../lean/TwoShorterPublicWalks.lean), `0a14541d8`, checks `TwoShorterPublicWalks.positive` in Lean 4.19 at trust zero with `propext`, `Classical.choice` and `Quot.sound`. Its hypotheses are the scalar no-hit, hit and recurrence bounds. The privacy, moment and search arguments above remain mathematical proofs. The programs and the Lean declaration replayed from signed archives.

```sh
python3 -B experiments/shorter_walks_for_the_signed_diagonal_comparison.py
python3 -B experiments/a_single_guard_behind_the_entire_public_address.py
R=$(pwd)
cd ../math
lake env lean --trust=0 -DwarningAsError=true "$R/lean/TwoShorterPublicWalks.lean"
```

These bounds concern this specific public layout and fixed correction size. The BIAS question still asks for an actual polynomial-time chooser on all promised inputs. The results here neither construct it nor rule it out. No priority claim is made.
