# One random pair for each proposed address

December 17, 2026. BIAS, family 947, r1878.

There is a uniform way to use a regional singleton comparison without the witnesses in the other regions. Give each possible nonzero error in the genuine address an independent pair of tags. A response on the two tags may use many values of the unknown common word. Use one vector of unknown values for a whole batch and maximize a linear objective over it. This can overcome the elementary failure of testing an output on the all-zero dummy word. The fit on a uniform substitute can be bounded even when every response is chosen after reading the random pairs.

On this auxiliary problem an advantage of $1/m$ on actual pairs suffices under the size conditions below. **No such response procedure is established.** The known small advantage on the [original signed prints](one-public-parity-law-with-equal-gain-at-every-legal-address.md) concerns different pairs. The address used to test the auxiliary procedure is an actual measurement of those prints.

## Which assumption changed

[Ben Daniel, October 2026 revision, Section 1 and Theorem 1.4](https://eccc.weizmann.ac.il/report/2026/246/download/#page=3) uses regions of a common tag space. The theorem on one or two witnesses assumes pruning success above $3/5$ and gives a nonuniform conclusion. The [earlier arbitrary two-word comparison](how-well-can-an-arbitrary-filter-separate-two-witnesses.md#a-direct-pair-argument) can price a random pair by averaging over all tags, but evaluating the two words in its regional test can use advice. The [training argument](training-a-uniform-sampler-from-an-advantage-on-two-witnesses.md) has examples from a supplied distribution. A particular old instance need not be typical.

Here the unknown input to the regions is a **single common** word. We need no guarantee at one witness. Unlike a test of a [parity on two hidden tags](a-single-parity-separating-two-hidden-public-words.md), an answer can involve growing adaptive queries of the measured label, arbitrary tag functions, and dependence on unknown common data that does not cancel. We pay for the length of a description of those functions and a shared linear representation. A table lookup that violates this cost can succeed perfectly while the two address scores coincide.

## The experiment on the measured word

Use the [actual source](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) with $c=1$, $`m=2^k`$, a fixed old formula with unique word $x$, $`X=(1,x)`$, and the $t=26k$ aggregate rows $Q$ of the root and measured suffix. Write $`w=QX`$ and $`T=2^t`$. All unused old positions take their known padding. Keep the original generator law. A proposed address $Z$ is either $w$ or an independent uniform string. This is a [score in the reduction](../metrics/2026-12-17-rp-gap.md#the-exact-comparison), so the generator data are available. Only the analysis knows $x$.

Use $r$ tags, a power of two. For a public center $U$ and a table $`\pi`$ with one independent uniform ordered pair of tags at each $t$-bit label, build the following auxiliary proper ternaries.

* Keep the old formula and compute the aggregate measurement by deterministic gates.
* For each nonzero $e$ compute a common bit indicating that the measured word equals $`U+e`$ over the binary field. If that bit is one, require the tag to be one of the two entries of $`\pi(e)`$. For equal coordinates fix that bit of the tag. On the other coordinates prescribe its XOR with the first differing coordinate. A gated binary clause takes three literals. Use full sign padding on distinct spare names for short clauses.
* No other tag-dependent wires are needed. The tag is represented by its binary coordinates. A common input fixes all the measurement and index gates. Thus if $`e=w+U\ne0`$ and the two endpoints are distinct, exactly two words pass, differing only in the tag. A loop gives one. If $U=w$, all tags pass.

This construction uses $`O(T(t+\log r))`$ positions and constraints beyond the old computation. It is a separate experiment that can be built within polynomial time. It does not purport to give a new chart for the odd-power print.

At the proposed $Z$ take $B$ independent uniform error labels $`e_i`$, allowing zero. Set $`U_i=Z+e_i`$, and draw independent tables $`\pi_i`$. Run a response procedure on each auxiliary instance, including the old formula, $Q$, its center and table. The selection of the response does **not** get $Z$ or $`e_i`$. It may use public coordinates, the whole printed formula and fresh coins. For the fit, retain access to the selected responses. In particular the fitting algorithm knows the proposed $Z$.

## Pricing the response

Write $`a,b`$ for tags. A description for trial $i$ lets us compute rational affine functions

```math
             R_i(z,a,b;q),\qquad q\in[-1,1]^d.
```

The $z$ argument is a candidate value of the common measurement. The entries of $q$ represent unknown common data and can include products or other functions. They are shared across trials. Require the following.

* Given the old public data and the centers, the whole family of response functions has at most $`2^{SB}`$ possible descriptions as the tables and selection coins vary. For example use $S$ bits per trial. Any retained dependence on the random tables counts, including lookups by the evaluator. The description specifies responses at **all** $z$ before testing a candidate. Evaluation, coefficient bit lengths and generation must have fixed polynomial bounds, also on bad inputs.
* At $z=w$ there is one value of $q$ for the batch at which every table of responses on $`a,b`$ takes values in $[0,1]$ and has mean at most $1/2$ on independent uniform tags. On each actual two-word trial the value at the actual pair is the separation indicator, or a lower bound with the same required mean. For a Boolean coloring on all tags the mean condition follows because $j$ positive tags give $`2j(r-j)\le r^2/2`$ ordered separations. On the one-word and all-tag trials only the bounds and the mean are required.

This second condition is a semantic requirement on generated instances. The estimator never checks it at the true word. One sufficient implementation is a total coloring on tags for every old setting and measured register. Its disagreement on a pair at the common setting must have the indicated affine representation. The cut may be nonlinear in the tag and use a different rule at each tag.

**Public score.** At $Z$ use the rational linear program with variables $q$, box constraints, and for every trial the bounds $`0\le R_i(Z,a,b;q)\le1`$ at all ordered pairs, plus the mean bound $1/2$. Maximize

```math
              \frac1B\sum_i R_i(Z,\pi_i(e_i);q),              \qquad (1)
```

where an ordered pair supplies both tag arguments. On infeasibility return zero. The value $g$ is in $[0,1]$. The rational linear program, including explicit enumeration of the $`r^2`$ pairs in each trial, has polynomial size. Cap all calls, decline malformed descriptions and use polynomial-time rational optimization. The score may be rounded with inverse-polynomial absolute error for a fixed coin budget.

Suppose on every sufficiently large unique old input the mean separation available at the common vector in a random two-word trial is at least $`1/2+\gamma`$. This is the average over a uniform trial index including all coins, conditioned on that trial having exactly two words, at $Z=w$. Feasibility and nonnegativity give

```math
       \mathbb E g(w)\ge (1-1/T)(1-1/r)(1/2+\gamma).                         \qquad (2)
```

The use of zero and loops makes both the sampling and the charge explicit.

## Why the same optimization cannot fit all substitutions

For the uniform substitute,

```math
 \begin{aligned}
       \mathbb E g(Z) &\le
       \frac12+\sqrt{\frac{S\ln 2}{2T}+\frac{d\ln P}{2B}},\\[0pt]
            P&=2d+B(2r^2+1).
 \end{aligned}                                               \qquad (3)
```

Condition on the original public data and all centers. The candidate $Z$ remains uniform and independent of the tables and response selection. For each fixed trial $i$, $`z\mapsto z+U_i`$ is a permutation of the error labels. Consequently, as $z$ ranges over all candidates, (1) uses every table cell exactly once. If the selector saw the actual error to inspect, its choice of description could depend on the candidate, breaking the independence used here.

For each possible family of descriptions, at each candidate $z$ the constraints of the linear program are fixed before looking at the cell selected in (1). There are at most $P$ inequalities. A nonempty feasible polytope is bounded, and an optimizer can be taken at one of at most $`P^d`$ vertices by choosing independent tight inequalities. For the empty polytope use just the constant zero response. Across all candidates there are at most

```math
        \exp(L),\qquad L=SB\ln 2 + Td\ln P
```

choices of the descriptions together with one vertex per candidate. This list is for the proof only. In particular it need not be recovered by the algorithm.

For each fixed choice take the average of the $BT$ selected responses across candidates and trials, minus $1/2$. It averages independent terms in an interval of length one, each of mean at most zero, by the mean constraint on **all** pairs. Its exponential moment at $`\lambda\ge0`$ is at most $`\exp(\lambda^2/(8BT))`$. Indeed the log moment of a single centered term has derivative at zero at most zero and second derivative equal to a tilted variance, at most $1/4$. Integrate twice and use independence.

The expected exponential of the adaptively chosen average is at most the sum of these bounds. For expected excess $`\delta\gt0`$, Jensen at $`\lambda=4BT\delta`$ gives $`2BT\delta^2\le L`$. This proves (3). In particular adapting the returned functions to the old formula, all the random pairs and even the other centers does not escape the cost. Giving a new independent vector $q$ to every trial instead of sharing one would multiply the dimension charge.

## Consequence and permitted dependence

For instance let $`r=m^2`$, $`S\le m^{23}`$, $`d\le m^a`$ with fixed positive integer $a$ and $`B=m^{a+4}`$. Then (3) is at most $`1/2+O(m^{-3/2})`$, and the two losses in (2) sum to at most $`2m^{-2}`$. Thus $`\gamma=1/m`$ suffices. All these choices, including the complete random tables, have a fixed polynomial clock. The [real versus substituted score argument](recovering-the-old-word-from-shifted-address-pairs.md) or the [one-row conditioning identity](../metrics/2026-12-17-rp-gap.md#the-exact-comparison) now gives verified randomized search. For the latter, use all $t$-bit characters with a fair output at zero. The loss $T$ is polynomial. The reduction isolates, checks every original candidate, and runs bounded trials on arbitrary inputs. Hence a uniform procedure meeting these hypotheses would give $`\mathrm{NP}=\mathrm{RP}`$. In reverse, verified randomized search can find the unique old word with high probability and store just one chosen endpoint per genuine trial, using a constant fallback on failure. This meets the stated size bounds after padding.

As an example of the response interface, allow each tag its own decision tree of depth $`18k`$ on measured bits. At each leaf permit an arbitrary Boolean function of a fixed number $h$ of unknown old bits, chosen separately at every leaf. The description over all tags costs $`O_h(r2^{18k}\log m)`$ bits. At a candidate $z$, a pair discrepancy then depends on at most $2h$ old bits. Expand it in products of at most $2h$ bits and use one vector of all these products for the entire batch. The degree and dimension costs depend on $h$, while the adaptive measured depth grows. A polynomially bounded common dictionary of other functions works just as well when the responses expand in it. A general polynomial circuit on the common hidden register need not have such an expansion. Reading the table arbitrarily when evaluating a tag also need not satisfy the description bound.

## Finite tests on both actual measurements

The [signed test](../experiments/one_random_pair_at_each_proposed_power_address.py) at 8dd30864e and 8215ad113 uses the old pins and actual measurement rows of the [two physical cases](the-cost-of-selecting-a-restriction-on-the-actual-pair.md#checks-on-the-signed-formula) at 9a9e5a73d. The genuine addresses are 25 and 24. Each has 32 signed auxiliary cases on 142 names, with 824 or 814 clauses. Direct evaluation after deterministic completion of every old input and tag gives respectively 5 and 6 singleton cases, 26 and 25 pairs, and one all-tag case each.

Compare two rules, each active if the first common old bit is one. One rule uses the visible forced bits in the formula to compute the address. The other reads the measured register on the input word. Each colors just the first tag of the indexed pair. Both separate all 51 pairs. Evaluating either on all-zero old bits gives no separation. Use one relaxation variable in $[0,1]$ for the common bit. In the 4,096-intervention replay both actual addresses give the same values.

| Choice of index | Score on actual address | Mean on uniform substitute | Difference |
|---|---:|---:|---:|
| Public pins | $3559/4096$ | $31083/131072$ | $82805/131072$ |
| Full lookup | $3559/4096$ | $3559/4096$ | $0$ |

The lookup sees the proposed $Z$ when applied to the candidate register, so its index is always exactly $`Z+U_i=e_i`$. Its gap vanishes even with fresh random tables. It can need the full table in the response description. The positive example already yields to the pin reader and provides no algorithm on arbitrary old formulas.

**Two controls on the cost.** On four tags mix the two coordinate cuts by one unknown number. For independent uniform endpoints, the two disagreements are independent fair bits. Optimizing separately for each trial gives mean $3/4$, while one shared number gives the maximum of the two empirical means. The checker enumerates all ordered trials through $B=4$, then sums the two binomials. At $B=256$ the shared mean is about $0.517622$. Finally use the eight [calibrated diagonal changes](one-public-parity-law-with-equal-gain-at-every-legal-address.md) of the reduced print as eight tag signatures. The exact law separates each from zero with probability $10134233/16777216$. On independent uniform signatures it separates with probability $54895083/134217728$, below $1/2$. Separating a star of pairs alone does not give (2).

[Lean 4.19 at trust zero](../lean/OneLabelForEachSharedIntervention.lean) checks the cut capacity, injectivity of the shift, and the adaptive excess inequality given the cardinality and fixed-choice exponential moment bounds, with standard axioms. The linear program, exponential moment and transfer are handwritten. The outstanding task is to obtain a compact response that actually favors the genuine pair. The calculation does not exclude direct search.
