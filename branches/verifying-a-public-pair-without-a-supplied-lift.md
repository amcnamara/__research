# Verifying a public pair without a supplied lift

**One verified pair suffices.** A procedure given only the public SAT formula that produces any pair accepted by the two field readers with inverse-polynomial probability on every YES input, in uniform polynomial time on both outcomes, is equivalent to $`\mathrm{SAT}\in\mathsf{RP}`$ classically and to $`\mathrm{SAT}\in\mathsf{BQP}`$ with quantum computation. The verification and the reverse conversion from a known witness are explicit. Public production without a witness remains open.

The main sufficient test below uses one predicted binary scalar word, allowing arbitrary complementation separately at each field point. It came from analyzing which incident lines to erase on the two arms.

## Which verifier to run

Use the [two-promise construction](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#deciding-whether-there-is-a-pair) at `79b02328`. Add the public forced input with either sign and guard its clauses along with the source. Use the [order-twenty print](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md) at `e2fa3010`. With $L$ labels, $m=649$, the field order $Q$ is the least power of four at least $`64\max(L,m)`$. The dense length is $`B=Q^{80}`$, chain length $k=B^2$, side length $N=kB+8D$, overhead $`D\le3000B^2`$ and threshold $t=N/8$. Write $M$ for the printed matrix and $`\sigma`$ for the normalized right hand side on both cores. The public layout includes its indexing. The [known-lift comparison](one-row-of-a-paired-prism-address-with-a-public-short-lift.md) has a public default mode even on NO and serves a different decision test.

The [archived transfer](field-anchors-for-the-protected-bit-on-paired-sat-syndromes.md#a-decision-transfer-on-the-same-print) at `4b7760b2` uses $`\mathcal R=\{Mx:|x|\le t\}`$ and

```math
 I=\{s\in\mathcal R:s+\sigma\in\mathcal R\},
 \qquad J=\{s:\text{both readers return verified status}\}.
```

Call [FieldAnchors.recover](../experiments/field_anchors_for_incident_prism_lists.py) at `8afdf877` on $s$ and $`s+\sigma`$ separately with the same layout and public parameters. [read_bit](../experiments/decode_affine_prism_by_all_incident_lines.py) uses elimination, minimizing the free pairs and the circulant. It guesses homogeneous directions through the chain and incident sweeps. It tests the actual homogeneous lift, adds it to the representative, checks weight at most $t$ and checks all printed equations. Require both statuses `verified`. The bit zero also occurs as the default on a decline. The [paired entry](../experiments/verifying_a_public_pair_without_a_supplied_lift.py) at `5ce4818e` needs no word. A proposal outside the image cannot pass.

Consequently $`J\subseteq I`$. On NO any pair would yield a normalized difference of weight at most $2t$, whereas an active absent label forces weight at least $`21kB/64>2t`$. This also forces the correct XOR of the two marked bits on YES. From the [paired count](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md) and the archived field bound, on YES at sufficiently large sizes,

```math
 \frac{|I\setminus J|}{|I|}
 \le 2\frac{|\mathcal R|}{|I|}\Pr_{\mathcal R}[\text{decline}]
 \le 2\cdot 2^{-(0.00043052-0.00036945)N}.
```

Translation interchanges the two endpoints in $I$. This estimate concerns **uniform distinct valid addresses**. A public generator may concentrate on the exceptional set. In particular [equal chain shifts](when-public-prism-shifts-miss-the-paired-address-verifier.md) at `52b62597` can produce valid pairs throughout YES and still fail on the translated arm.

## Clocks and the decision reduction

The verifier is deterministic on both outcomes. Reject malformed lengths and nonbinary addresses first. Generating the matrix, field tables, normalized target and solving the binary systems take polynomial time at fixed order. The two sweeps use at most $k+3$ first cuts and $`Q^{39}+1`$ point cuts for each first cut. Each incident table has $`Q^{39}`$ points, all ordered origins and directions and $Q^2$ binary positions per line. Include the zero direction.

Grant [the constituent and anchor audit](fewer-binary-views-of-a-field-syndrome-at-the-paired-prism-threshold.md) at `44900986` and [binary recursion](../experiments/deterministic_tensor_lists_for_affine_prism_votes.py) at `fb3116ef`. The [Gopalan, Guruswami and Raghavendra tensor list bound](https://arxiv.org/pdf/0811.4395v1#page=4), Theorem 2.1 and Corollary 2.2 in v1, [published in 2011](https://doi.org/10.1137/090778274), applies with relative scalar distance $b=63/128$ and radii

```math
 R_j=\left(\frac{27}{64}+\frac{19-j}{256\cdot19}\right)b^{j-1},\qquad 1\le j\le19.
```

Every step has fixed positive slack relative to the two scaled constituent bounds. The archive enumerates a bounded number of binary anchors at each level. It uses both constant completions of erasures and bounds the resulting lists by a constant $K$ independent of $Q$. Each field position admits at most $`K^{\log_2 Q}=Q^{\log_2 K}`$ combinations of basis projections. Testing every form at all positions gives at most $KQ^2$ binary candidates before filtering. True columns need $Q/32$ positions. Each wrong binary candidate matches fewer than $Q/64$ true anchor positions. Thus a constant number of guesses makes the expected survivors smaller than $Q^2/128$ on a suitable trial. The actual search is deterministic and runs its same bounded enumeration without assuming such a trial exists. The full verification, including unsuccessful guesses, is polynomial. The exponents and constants can be very large.

Let a public producer have unconditional success at least $1/p(n)$ on every satisfiable formula of length $n$. Charge its construction, all attempts, any conditioning and the two verifications, including on NO. Repeat independently $`\lceil 2p(n)\rceil`$ times. Accept upon one verified pair. Failure on YES is at most $`e^{-2}`$ and acceptance on NO is impossible. This gives a one-sided classical algorithm or a bounded-error quantum algorithm by measuring the proposed address and checking it classically. No distributional condition is needed.

Conversely, given either decision algorithm, build an assignment by testing the next restricted formula in polynomial time per variable. Amplify each decision to error at most $1/(10(n+1))$, keep the satisfying restriction and check the final assignment. The clock is fixed even on NO. On YES, with probability at least $9/10$, extend the witness to a genuine selector of the guarded real mode by the public clause and gate construction. The next split guarantees acceptance. Thus this direction needs neither a uniform generator nor an oracle for addresses. In particular a quantum producer would imply $P=NP$ **under the external premise $`P=\mathsf{BQP}`$**. No such producer is obtained here.

## A half-chain split and its tolerance

A genuine selector $v$ gives the normalized dense encoding of $`v^{\otimes20}`$ with support $C$, and canonical physical lift $e$ of syndrome $`\sigma`$. Its density satisfies $`|C|/B\le\eta=649/2^{20}`$. Let $Z$ be any guess of the support among present chains. Put $k/2$ ones on each guessed chain, nothing elsewhere, obtaining $x$. Submit $s=Mx$. The algorithm to construct $s$ uses only $Z$ and the layout. For analysis $x$ and $x+e$ are representatives. Their chain weights in units of $k/2$ are

```math
           |Z|,\qquad |Z|+2|C\setminus Z|=|C|+|C\triangle Z|.
```

At the zero cut a guessed chain is erased, a missed one is wrong only on the translated side. The two costs are the same numbers. Set

```math
 \delta=(31/32)\,2R_{19},\qquad
 \lambda=(1-\tau)m\delta\frac{Q-m+1}{2Q},
 \qquad \tau^2\ge 2(m-1)\delta(1-\tau).
```

Use the [incident guarantee](decoding-all-incident-lines-of-the-affine-syndrome-prism.md#how-many-line-costs-can-be-charged-twice) and the smallest admissible dyadic on the grid of `proved_rate`. The grid refines with $Q$. At $Q=65536$ the lower bound exceeds $0.0007140338454$, and $`\eta<0.000618935`$. If the larger cost is less than $`\lambda B`$, the lists include both correct homogeneous directions and both physical weights are at most $`kB\lambda/2+D\lt t`$. Free-pair and pad minimization cannot increase them. Hence guessing $Z$ within $0.000095B$ errors of some genuine $C$ suffices. Taking $Z=C$ proves the known-witness direction. Choosing $Z$ from a satisfying assignment on an unknown source is precisely a dependence this comparison leaves unpaid.

## Erase lines using only predicted field points

Write $`V=\mathbb F_Q^{39}`$ for the field table domain. The genuine table before line sampling is $W$. For a guessed $`U\subseteq V`$, split the nonzero final masks on **every** line meeting $U$, at all hash arguments. This constructs the pair of addresses without the selector. For a true witness satisfying

```math
              |U|+2|\mathop{\mathrm{supp}}\nolimits W\setminus U| < \delta |V|
```

the physical weights are below $t$. Indeed $`|x|\le m kB\delta/2`$ by the union bound on touched lines, and $`|e|\le\eta kB+D`$. The sum is below $t$.

For arm $i$ let $`H_i`$ be the homogeneous field table for the difference between the public representative and the chosen short representative on that arm. On a touched line only the fixed zero mask survives at each hash argument. The erasure fraction $1-1/Q$ already exceeds the inner threshold. The line abstains. On every untouched line the entire observation is exact, coming from $`H_0`$ on the first side and $`H_1+W`$ on the second. This remains true when $U$ misses a nonzero point. At a point of $U$ there are no votes. At any other point the line of zero direction through it is untouched and every vote agrees. Thus the zero point cut gives exactly the errors and erasures in the display on arm one, with no errors on arm zero. The [field list proof](field-anchors-for-the-protected-bit-on-paired-sat-syndromes.md#why-a-whole-field-position-can-be-trusted) gives both homogeneous tables. This handles true differences obeying the criterion, irrespective of how the public guesses were selected.

For a genuine selector put $`P_v(X)=\sum_i v_i X^i`$, $`A=\mathop{\mathrm{supp}}\nolimits E(v)`$, $n=Q^2$ and $`w=|A|/n`$. Then $`b\le w\le1/2`$. The table is

```math
          W(x_1,\ldots,x_{19},z)=P_v(z)\prod_{i=1}^{19}E(v)_{x_i}.
```

The coarse cover $`A^{19}\times\mathbb F_Q`$ would cost at most $`2^{-19}|V|`$. The threshold $`\delta=0.0000023484209\ldots`$ exceeds $`1.23\cdot2^{-19}`$. A guess within $`0.23\cdot2^{-19}|V|`$ of the **actual** support is sufficient by the symmetric difference identity. The coarse cover still requires the unknown scalar pattern.

There is a more direct use of any successful $U$ under this cost criterion. More than $Q/32$ final values $z$ have slice cost at most $`2R_{19} n^{19}`$. Fewer than $Q/64$ can be roots of $`P_v`$. On a good nonroot the support is $`A^{19}`$. The cost pays its full size plus every discrepancy of $`U_z`$. Average disagreement with the scalar word on the final binary axis over the $`|A|^{18}`$ choices of the preceding active axes. The resulting error fraction is at most

```math
      \frac{2R_{19}-w^{19}}{w^{18}}\le\frac{54}{64}-\frac{63}{128}
      =\frac{45}{128}<0.43 .
```

Enumerating all $z$ and all $`n^{18}`$ prefixes finds a useful row via scalar list decoding and literal selector verification. This implication uses the point cost for one genuine selector. It says nothing about extraction from arbitrary accepted addresses.

## A single scalar prediction suffices

The public task may instead target **one** predictor word whose $Q^2$ bits agree with $E(v)$ on at least 57 percent of addresses for some single genuine selector $v$. Enumerate the binary list, check the literal label choices and clauses, construct $C$ for any success and use the split above. This works even with a different unknown complement per field row.

Here are exact parameters for the stronger version. Use the target scalar field or an auxiliary polynomial-size field of order $q$. The latter concerns only the predictor and still uses the same $L$ binary labels. After recovering $v$ return to the original printed field. For predictions $g(a,h)$ put

```math
 c_{a,y}=q^{-1}\sum_h(-1)^{g(a,h)+h(y)},\qquad
 q^{-1}\sum_a |c_{a,P_v(a)}|\ge\rho .
```

Take either $`q\ge64L`$ and $`\rho=0.14`$, or any known inverse-polynomial $`\rho\in(0,1]`$ with $`q\rho^2\ge16L`$. A uniform advantage for one common selector matters. Individual predictions compatible with unrelated selectors are insufficient. The procedure may test any polynomial list of predictions, charging its full cost. A lower bound on the probability of one good prediction transfers to the same lower bound on verified pairs.

This uses the Reed–Solomon and Hadamard construction of [Guruswami and Sudan, Theorem 7](https://people.seas.harvard.edu/~madhusudan/papers/2000/concat-full.pdf#page=13) and the score test of [Koetter and Vardy, IEEE IT 2003, Theorem 3](https://www.site.uottawa.ca/~zhcheng/RS_soft_decision.pdf#page=5). The [correlated trit batch](one-nonadaptive-batch-of-correlated-physical-gibbs-estimates.md) at `93d9642e` and [signed Walsh implementation](weak-parities-of-a-paired-score-above-visible-zeros.md) at `52285502` supply related comparisons. Here the input is a binary word on the selector code and we permit unsigned row scores. Explicitly give $(a,y)$ multiplicity

```math
                 m_{a,y}=\max(0,\lfloor S |c_{a,y}|\rfloor-1).
```

Parseval gives $`\sum_y c_{a,y}^2=1`$. Vanishing all Hasse derivatives of total order below $`m_{a,y}`$ costs at most $qS^2/2$ homogeneous linear conditions in total. The sum of multiplicities on the true polynomial is at least $`(S\rho-2)q`$. With weights $(1,L-1)$ the number of monomials through degree $`D_0`$ is strictly above $`D_0^2/(2(L-1))`$, by summing the triangular rows. Assume $`L\ge2`$.

* For the first choice set $S=256$ and $`D_0=33q`$. The monomials outnumber the conditions and $`D_0<33.84q`$.
* For the auxiliary choice set $`S=\lceil8/\rho\rceil`$ and $`D_0=\lfloor qS\rho/2\rfloor`$. Then $`D_0\ge3qS\rho/8`$, so the monomial count exceeds $qS^2/2$ by the field size condition. Again $`D_0<(S\rho-2)q`$.

A nonzero interpolant $G$ therefore satisfies $`G(X,P_v(X))=0`$ by multiplicity and degree. The [coefficient recursion](../experiments/weak_literal_advice.py) at `6ada90a2` removes common powers of $X$, tries each root $a$ of $G(0,Y)$ and substitutes $Y=a+XY'$. A root of multiplicity $l$ gives a term $X^l(Y')^l$, so after division the new degree at zero is at most $l$. Thus each of $L$ levels has polynomially bounded branching **in total**, also on failures. Keep only binary roots and recheck the score. The [implementation](../experiments/recovering_a_selector_from_a_public_scalar_prediction.py) at `7534733d` permits earlier scales only after the monomial test. None of these coding arguments supplies a public predictor.

## A test for lists of field values

Suppose a public procedure instead gives sets $`S_a`$ containing $`P_v(a)`$ for one common genuine $v$ at every unerased point. Cap all search for these sets on NO. For $`0\le g\le\log_2 q`$ with $`L-g\ge2`$, a sufficient test is

```math
                 C_*=\sum_{a\ \mathrm{unerased}}\frac1{|S_a|}\ge L-g.
```

Reject an empty required set. Guess the $g$ leading binary coefficients and subtract their evaluations from all sets. The remaining degree bound is $`d_0=L-g-1`$. For scale $`S=\lceil8q/(C_*-d_0)\rceil`$ give each admitted symbol multiplicity $`\max(0,\lfloor S/|S_a|\rfloor-1)`$. The cost is at most $`S^2 C_*/2`$. The true score is at least $`SC_*-2q>S\sqrt{C_*d_0}`$ by the arithmetic mean bound and the chosen slack. At degree $`\lceil S\sqrt{C_*d_0}\rceil`$ the monomial count exceeds the cost and the degree remains below the score. Recover all roots, undo the guesses and recheck every set. The [finite code](../experiments/interpolating_public_field_lists_before_a_paired_verification.py) at `8460049c` uses exact integer monomial counts. It may return an insufficient-score flag. Trying the leading bit alone permits $`C_*=L-1`$.

For the mere images of an affine space $`v_0+S`$ of dimension $r$, this test has a limitation. If $`d_a`$ is the image dimension at $a$, then $`2^{-d_a}`$ is the probability that a uniform member of the direction space vanishes at $a$. Sum over all points, including erased ones for an upper bound. An echelon basis sorted by increasing leading degree has degree at most $L-r+i-1$ at index $`1\le i\le r`$. Exactly $`2^{i-1}`$ combinations have this last index. Charging the zero polynomial all $q$ points gives

```math
      C_* \le 2^{-r}\left(q+\sum_{i=1}^r 2^{i-1}(L-r+i-1)\right)
             = L-2+\frac{q-L+r+2}{2^r}.
```

Even $`C_*\ge L-1`$ forces $`2^r\le q-L+r+2`$. For $`g\ge1`$, fix $g-1$ top coefficients to any attainable values. Image sizes only decrease. Translate the resulting fiber to polynomials of length $L-g+1$. Its dimension is at least $r-g+1$, so the same argument bounds the original candidate count by $`2^{g-1}(q+2)`$. Thus uniform affine images that meet this criterion are already enumerable. Testing values jointly against higher moments could leave much smaller sets than this affine calculation predicts.

## Controls and handback

Use Python 3 with NumPy. The checks below were replayed from signed clean archives.

* At `8afdf877` [the parent test](../experiments/check_field_anchors_on_tied_prism_rows.py) reproduced 96 unshortened two-mode trials and four literal signed reads. At `5ce4818e` run `python3 -B experiments/verifying_a_public_pair_without_a_supplied_lift.py`. Both shortened signs on 3,144,952 rows verified in one first cut per endpoint. The weights were 55,296 and 62,640 or 62,642. These normalized spikes occupy one of sixteen field points and **lie outside the two-axis product**. They exercise the literal mechanism. The same matrix has a consistent heavy coset with both possible dense weights 1,440. The checks pin every off-chain bit and connect the remaining bits by equalities. Each dense possibility therefore costs at least $`1440(512+34)=786240>2t=786238`$. At the zero starting address the first call verified zero in one cut, the second declined with zero in three. The [rank-one controls](when-public-prism-shifts-miss-the-paired-address-verifier.md) and [rank comparison](../experiments/check_rank_two_t_masks_on_actual_paired_addresses.py) at `8bcdd460` use in-product tables. None of these shortened controls substitutes for the order-twenty theorem.
* At `7534733d` run `python3 -B experiments/checking_incident_line_erasures_for_public_address_pairs.py` and `python3 -B experiments/recovering_a_selector_from_a_public_scalar_prediction.py`. On 65,536 binary sites the two-axis point calculation kept the correct homogeneous candidate in each of 24 trials over three rank-one differences. This tests observations and proposals before physical layout. At $q=256,L=4$, both binary signs were recovered with 110 errors per field row plus complementing half the rows, leaving zero total signed correlation. The 24 auxiliary field checks concern parameter inequalities. At `8460049c` run `python3 -B experiments/interpolating_public_field_lists_before_a_paired_verification.py`. The $q=16,L=5$ equality case returned exactly two labels on each control, matching exhaustive enumeration.
* [PublicPairSplit](../lean/PublicPairSplit.lean) at `a00a2288` proves `cover`, `both` and `scalarSlice` for the sitewise costs, half-chain masses and averaging of scalar errors under the displayed bounds. Run `lean --trust=0 -DwarningAsError=true PublicPairSplit.lean` in `lean/` with Lean 4.19.0. All three use `propext`, `Classical.choice` and `Quot.sound`. The decoder, field estimates and complexity bounds are mathematical arguments.

On `verifying-a-public-pair-without-a-supplied-lift`, 13ec used the split on `producing-one-verified-syndrome-pair-from-the-public-sat-formula` to test actual acceptance at rank $2t$ after [the affine rank bound](../experiments/check_affine_slice_ranks_for_the_public_pair.py) at `5bfdd7ca`. They granted the scalar reduction. The [pilot](../FRONTIER.md#december-13-2015-utc--flexible-pilot-on-the-public-formula) on `testing-field-values-against-public-selector-equations-before-pair-generation` took the affine obstruction and tests more restrictive field values. The independent audit `independently-testing-the-two-public-field-verifications` reproduced both signs and the heavy rejection. The producer's next question is `testing-a-public-support-bound-with-a-constant-fraction-of-missed-chains`. An envelope of density one quarter may be far too large to split entirely.

The December 13 20:00 UTC public check covered the [OpenAI December 12 baseline](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md), [ECCC through TR26-376](https://eccc.weizmann.ac.il/report/2026/376/) and arXiv cs.CC, quant-ph, math.CO and cs.IT through December 11. Targeted checks of the tensor and scalar list results found no correction changing this transfer.
