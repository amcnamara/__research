# Recovering a selector from a quarter of the public chains with misses

**A quarter of the positions can suffice even with a fixed positive fraction of omitted active positions.** Use the public [two-promise SAT print](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#deciding-whether-there-is-a-pair), at order 20. Suppose a proposed set of at most $B/4$ dense positions contains all but at most $B/250000$ of the nonzero positions of the encoding of **one genuine selector**. A uniform deterministic polynomial procedure then finds a satisfying assignment and a pair accepted by both field readers. The set can include arbitrary false positives. It need not identify any of the covered ones.

The algorithm only uses the number of proposed positions on each line. It can tolerate **any** public counts with the aggregate one-sided error below. It also runs in polynomial time and cannot return a false verified pair on NO. An assignment or a successful proposal is never used in constructing the reader. The result leaves the production of these counts open.

## Input and notation

Use the generated indexing of [the affine print](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md) at `e2fa3010`. Write $Q$ for the least power of four at least $`64\max(L,649)`$ for $L$ labels. The scalar binary code $E$ has length $n=Q^2$. It evaluates a binary coefficient polynomial of degree below $L$ and applies every binary form at each point. Put $b=63/128$. The field table $W$ before the last line sampling has domain $`V=\mathbb F_Q^{39}`$ and each point has nineteen scalar addresses plus a final evaluation argument.

Every ordered origin and direction gives a line with $m=649$ slots $`P_i=u+c_i v`$ at distinct parameters. Include zero directions and count repeated incidences. On each line $`\ell`$ compute the field polynomial

```math
      Y_\ell(X)=\sum_{i=0}^{m-1}W(P_i)X^i .
```

The binary positions on the line are $`h(Y_\ell(\xi))`$ for all $`\xi`$ and all binary forms $h$. There are $`B=|V|^2 Q^2`$ positions. Omitted zero forms count as zero. Let $`d_\ell`$ be the density of ones on this line, and $`a_\ell`$ the **proposed** count divided by $Q^2$. With expectations uniform on ordered lines, the hypotheses used in the local calculation are

```math
  0\le a_\ell\le1,\qquad
  \mathbb E a_\ell\le 1/4,\qquad
  \mathbb E Z_\ell\le\epsilon=1/250000,\qquad
  Z_\ell=\max(0,d_\ell-a_\ell).
```

Each line's deficit in counts is bounded by its number of missed ones divided by $Q^2$. The table and deficits are for the proof. The program gets the counts.

## Why local lists can fail completely

With a supplied set of actual positions one can try separate lists on each hash block $`(\ell,\xi)`$. Admit a symbol $y$ if at most $Q/64$ forms outside the set give one at $y$. The true symbol is lost on at most a $`64\epsilon`$ fraction of blocks under the positional miss promise. For rank $r$ of the admitted symbols, the union of the supports of all symbols in their binary span has density $`1-2^{-r}`$. Already $r$ independent symbols give this union by their common annihilator. If $`r\le4`$ the proposed positions have density at least $`1-2^{-r}-r/64`$, at least $57/64$ times the union density. At higher rank charge the first five independent symbols for $`1-2^{-5}-5/64=57/64`$. The enlarged union therefore costs at most $16/57$ of the full print.

Yet this need not preserve the true symbol in every block. On a line with sufficient restrictions, ordinary [multiplicity list recovery](verifying-a-public-pair-without-a-supplied-lift.md#a-test-for-lists-of-field-values) applies in its field-coefficient version. For example, if a line has $s$ singleton positions and at most $e$ wrong singletons, $`s-2e\ge m`$ determines its polynomial by errors-and-erasures decoding. A quarter budget gives no such guarantee on a specific line. Choose any set $U$ of points and cover every nonzero form on every line touching $U$. This costs at most $`m|U|/|V|`$ and admits **every** possible field polynomial on each touched line. A table supported on $U$ gives only zeros outside. This includes the genuine support since its density is at most $`2^{-19}`$. A local interpolation that requires restricted lines incident to an active point can therefore have no usable line there.

The [finite check](../experiments/charging_missed_public_chains_to_incident_points.py) at `2919b1bb` gives two such points on the one-dimensional 64-element field with eight slots. All 954 lines touching them among 4,096 are obscured, yet the incidence test below finds exactly those points. In a separate test of a hash block at density $57/64$, seven admitted symbols have rank six at orders 64, 256 and 1,024. This compares the full span with its generators.

## Extract a small set of points by averaging

Let $f(P)$ be the mean of $`a_\ell`$ over all incident slots at $P$, and set

```math
        T=\{P:f(P)>2/5\}.
```

Each point has exactly $`m|V|`$ incident slots. For $`\mu=\mathbb E a_\ell`$,

```math
 \mathbb E\left[(a_\ell-\mu)\sum_i(f(P_i)-\mu)\right]
    =m\,\mathop{\mathrm{Var}}\nolimits f .
```

This follows by conditioning on a uniform slot's point. Any two distinct slots are independent uniform points because their two parameters determine an invertible map on $(u,v)$. The sum on the left thus has variance $`m\mathop{\mathrm{Var}}\nolimits f`$. Cauchy–Schwarz gives $`m\mathop{\mathrm{Var}}\nolimits f\le\mathop{\mathrm{Var}}\nolimits a\le3/16`$. In particular

```math
       |T|/|V|\le \frac{3}{16m(2/5-1/4)^2}<0.013 .
```

Every line incident to a point with $`W(P)\ne0`$ has a nonzero polynomial. Root counting and the final forms give $`d_\ell\ge (Q-m+1)/(2Q)>99/200`$. For any such point outside $T$, the incident mean of $Z$ is at least $99/200-2/5=0.095$.

Let $p$ be the fraction of **all** points with $`W(P)\ne0`$ outside $T$. Let $X$ count their slots on a random line. Using the [incident charge](decoding-all-incident-lines-of-the-affine-syndrome-prism.md#how-many-line-costs-can-be-charged-twice) at `17004269`,

```math
 \begin{aligned}
  0.095\,mp &\le \mathbb E[XZ]\\[0pt]
            &\le \epsilon+\sqrt{\epsilon\,m(m-1)}\,p .
 \end{aligned}
```

Indeed $`X\le1+(X-1)_+`$, $`Z^2\le Z`$ and $`\mathbb E(X-1)_+^2\le\mathbb E X(X-1)=m(m-1)p^2`$. Hence

```math
           p\le \frac{\epsilon}{0.093m}<6.628\cdot10^{-8}.
```

The same calculation for mean density at most $`a_0\le1/2`$, cut $`c>a_0`$ and nonzero line floor $`D_*`$ gives point density at most $`a_0(1-a_0)/(m(c-a_0)^2)`$ and missed mass at most $`\epsilon/(m(D_*-c-\sqrt\epsilon))`$ whenever the denominator is positive. These local estimates work for **every** field table, even when all its active points have been hidden from local lists.

## A genuine selector forces one correlated fiber

Here use the genuine selector premise. For a label vector $v$, put $`A=\mathop{\mathrm{supp}}\nolimits E(v)`$ and $`w=|A|/n`$. We have $`b\le w\le1/2`$. The support of $W$ is $`A^{19}`$ times all nonroots of the label polynomial. The latter omit fewer than $Q/64$ points. Let $`a_i`$ be the probability of $T$ when the first $i$ scalar addresses are independent uniform on $A$, and all remaining coordinates, including the final point, are independent uniform on their full domains. Then

```math
        a_0<0.013,\qquad
        a_{19}\ge63/64-p/b^{19}>0.9375097>15/16 .
```

The active set is unknown. Enumerate all one-axis scalar fibers of the public indicator of $T$, fixing every other address in every possible way. A fiber $F$ is a Boolean vector of length $n$ with mean $s$. One nonconstant fiber must have

```math
       \mathbb E_x\big[(s-F(x))(-1)^{E(v)_x}\big]
       \ \ge\ \rho\sqrt{s(1-s)},\qquad \rho=63/500 .
```

In fact the left side equals $`2w(\mathbb E[F\mid A]-s)`$. If no such fiber exists, changing the next axis to uniform on $A$ increases its mean by at most $`(\rho/(2b))\sqrt{s(1-s)}`$. This bound also holds for constant fibers. Average over the other coordinates in the current law, and use Cauchy–Schwarz on $`\sqrt{s}\sqrt{1-s}`$. Thus

```math
        a_{i+1}\le a_i+\frac{16}{125}\sqrt{a_i(1-a_i)} .
```

Starting at $0.013$, nineteen such updates give an upper bound $0.929933$. For a precise integer certificate, use units of one millionth, start at $u=13000$, and round each increment up to $h$ with $`125^2 h^2\ge16^2 u(10^6-u)`$. Each step also satisfies $`2\cdot125^2 h\ge16^2 u`$. For an actual input $u-z$ below the bound, its variance numerator is at most $u(10^6-u+z)$. The two checks ensure that the possible increment fits $h+z$. This proves the upper bound without needing monotonicity of the variance. It contradicts the lower bound.

[QuarterEnvelope.nineteen](../lean/QuarterEnvelope.lean) at `017bcfb5` proves this recurrence comparison for arbitrary rational masses scaled to a common denominator. `propagate` checks the one-step implication. Lean does not supply the incidence hypotheses, conditioning argument or interpolation.

## List decode the centered observation

The original raw error test at 43 percent does not give this step for a sparse fiber. Use [the scalar transfer](verifying-a-public-pair-without-a-supplied-lift.md#a-single-scalar-prediction-suffices) at `3743784e`, with centered weights in the [Koetter–Vardy multiplicity criterion, Theorem 3](https://www.site.uottawa.ca/~zhcheng/RS_soft_decision.pdf#page=5). The inner and outer codes are those in the [Guruswami–Sudan Reed–Solomon and Hadamard decoder, Theorem 7](https://people.seas.harvard.edu/~madhusudan/papers/2000/concat-full.pdf#page=13). The cited decoding results give a way to use a correlated prediction. They do not imply the quarter-envelope correlation.

Write $`\sigma_F=\sqrt{s(1-s)}`$ and

```math
      c(a,y)=Q^{-1}\sum_h(s-F(a,h))(-1)^{h(y)} .
```

Parseval gives $`\sum_{a,y} c(a,y)^2=Q\sigma_F^2`$. For the unknown true coefficient polynomial $`P_v`$, the correlation gives $`\sum_a c(a,P_v(a))\ge Q\rho\sigma_F`$. Set $S=4096Q$. Assign multiplicities $`\max(0,\lfloor S c(a,y)\rfloor-1)`$. They impose at most $`S^2Q\sigma_F^2/2`$ Hasse derivative conditions in total and the true score is at least $`Q(S\rho\sigma_F-2)`$.

Use weights $(1,L-1)$ and degree $`D=\lceil QS\sigma_F/8\rceil`$. There are more than $D^2/(2(L-1))$ monomials through this degree, by summing triangular rows. Since $`L\le Q/64`$, this exceeds the number of conditions. For any nonconstant indicator $`\sigma_F\ge 1/(\sqrt2Q)`$, so $`(\rho-1/8)S\sigma_F>2+1/Q`$. The score therefore exceeds $D$. A nonzero interpolant exists, and substituting $`P_v`$ makes a polynomial with more zeros counted with multiplicity than its degree. Enumerate polynomial roots by [coefficient lifting](one-nonadaptive-batch-of-correlated-physical-gibbs-estimates.md) at `93d9642e`. The total number of children per level is bounded by the degree in the symbol variable, by summing root multiplicities. Recheck the binary coefficients and score. Every step has a polynomial bound on failures too.

[The exact decoder](../experiments/finding_a_selector_in_centered_point_fibers.py) at `6b67c85a` uses integer Walsh sums and squared comparisons. With integer mass $`k_0=ns`$, its score at each symbol is $`Qn\,c(a,y)`$. It tries smaller scales with the same monomial check. Its first shortcut is also certified. Give each globally maximal score position multiplicity one. If monomials through degree $D'$ suffice and even $D'$ maximal scores plus the second largest score elsewhere fall short of the required correlation, every eligible polynomial must pass through more than $D'$ maximal positions.

The finite test uses $Q=256,L=2$ and seven independent masks with output one at each nonroot. At a root use a fixed nonzero substitute for constructing the test. An initial attempt put six masks on the opposite halfspace and gave no eligible target. The corrected test gives one recovered label on each sign, agreeing with enumeration of all four possibilities despite 30,976 or 30,862 raw errors in 65,536 entries. The interpolation budget checks cover powers of four through $`2^{34}`$. They use $`\sigma_F^2=k_0(n-k_0)/n^2`$.

## Producing and verifying one address

[The reader](../experiments/reading_a_public_pair_from_counts_on_incident_lines.py) at `bd927613` exposes `point_set`, `fibers` and `first_pair`. Use the public constructor and a proposed count for every line in the original order. The enumeration has $`19|V|/Q^2`$ scalar fibers, with $`|V|=Q^{39}`$. On every returned polynomial check one label per record block and the literal incompatibilities. A valid selector gives a satisfying assignment in the real mode since the other mode is impossible. Its field table and dense word follow by evaluation.

Take half of each active chain, form the syndrome and call [both physical readers](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) at `5ce4818e`. Both statuses must verify. The genuine support has density at most $`649/2^{20}`$, inside the split guarantee. The reduction stops at any hit. On NO a fabricated count list cannot cause acceptance. All proposal construction, attempted lists, interpolation and calls must be charged on both sides. A public polynomial-size list with one such count vector on every YES would suffice for deterministic SAT decision. A randomized or quantum generator with unconditional inverse-polynomial success transfers by the [public pair decision proof](verifying-a-public-pair-without-a-supplied-lift.md#clocks-and-the-decision-reduction). The implication to $P=NP$ in the quantum case requires the external premise $`P=\mathsf{BQP}`$.

Run with Python 3 and NumPy from a clean `bd927613` archive.

```sh
python3 -B experiments/charging_missed_public_chains_to_incident_points.py
python3 -B experiments/finding_a_selector_in_centered_point_fibers.py
python3 -B experiments/reading_a_public_pair_from_counts_on_incident_lines.py
cd lean
lean --trust=0 -DwarningAsError=true QuarterEnvelope.lean
```

The last Python test checks the point set and scalar strides on two one-slot, four-symbol tables and a higher-dimensional indexing control. The literal endpoint tests are the ones at `5ce4818e` and the [independent audit](what-one-more-incorrect-chain-costs-the-public-pair.md). There is no end-to-end execution of the enormous order-20 matrix. The pinned Lean 4.19.0 build reports only `propext` and `Quot.sound` for each of the two declarations.

## Transfer

Synthesis `testing-one-sided-line-lists-for-a-public-pair-with-missed-chains` follows 13ec from the [vanishing-error rank test](derandomizing-affine-slices-at-a-public-syndrome-pair.md) at `9b49ce28` to `testing-a-public-support-bound-with-a-constant-fraction-of-missed-chains`. The receiver accepted the incidence estimates and centered extraction. Their separate test asks for recovery from an arbitrary nonzero legal tensor near the proposed support, using low-rank contractions before the scalar step. That stronger statement needs its own proof. The [obstruction for a missing binary form](when-public-prism-shifts-miss-the-paired-address-verifier.md) at `52b62597` concerns a different way of proposing an address directly. The count procedure first verifies a complete selector.

The December 13 20:00 UTC [source cutoff](verifying-a-public-pair-without-a-supplied-lift.md#controls-and-handback) carries forward. Targeted searches included one-sided list recovery, erasures on tensor products, incidence sampling and algebraic soft-decision decoding. The used external criterion is the score versus interpolation cost. No new public supply of the required counts was found.
