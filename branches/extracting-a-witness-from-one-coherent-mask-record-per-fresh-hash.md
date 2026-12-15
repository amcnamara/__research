# Extracting a witness from one coherent mask record per fresh hash

**One-use guarantee.** On the [public signed body](one-witness-from-the-average-over-forced-histories.md#one-activated-input), a fresh classical hash and polarity with one coherent mask and answer can suffice. No inverse, chosen mask, repeated bucket or test for being forced is needed. A positive inverse-polynomial aggregate correlation suffices for **deterministic answer tables with common work on their forced entries**, including arbitrary mixtures of these tables. Work on flexible entries may even contain the whole mask.

There is an important qualification for stochastic answers. For a single clean pair of nonnegative square-root amplitudes per mask, the sharp limiting correlation threshold of this **direct Hadamard and tag decoder** is

```math
 \beta=2a^2+3a-2=0.1078127177\ldots,\qquad a(a+1)(a+2)=2,\quad a\in(1/2,1).
```

An inverse-polynomial margin above this threshold suffices. A growing signed family approaches it with zero direct yield on **every** hash. The same measured distribution, realized instead by a mixture of deterministic tables, works. This is an access condition. No efficient preparation on arbitrary SAT inputs or lower bound for other receivers follows.

## Closest comparisons

* Grant the [aggregate force calculation, affine tag hull and odd-sum decoder](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced) at `7e4f1f797`. Its chosen-query procedure and its coherent compute–phase–uncompute procedure require more access. [Adcock and Cleve, version one, Theorem 2](https://arxiv.org/pdf/quant-ph/0108095v1#page=6) likewise use an inverse in their quantum Goldreich–Levin procedure.
* [Caro, Hinsche, Ioannou, Nietner and Sweke, full version two, Definition 8 and Theorem 5](https://arxiv.org/pdf/2306.04843v2#page=26) already give one-copy Fourier sampling for a mixture of superpositions built from independent table entries. Their equation (34) gives the squared coefficient plus a uniform term conditional on the last Hadamard bit. Grant this case. The comparison motivated using the **same conditional probabilities** in the pure-amplitude obstruction. We allow correlated entries, unobserved work and control of alignment only on forced masks.
* [Earlier coherent mask readout](reading-a-measured-gibbs-number-with-a-coherent-mask.md#which-mask-information-can-remain-in-a-work-register) treated one isolated word and a particular noise law. Here the hash can have many witnesses. Even the unique-word hashes may consistently receive wrong answers.

## The record and its price

Use the original $n$ source bits, field degree $d$, width parameter $q$, tag depth $t$ and mask length $D=1+td$. A seed $s$ includes the width bits, all affine hash rows and the independent uniform polarity $z$. Write $A$ for the affine hull of the nonempty bucket's tags, $F$ for its forced masks and $`p_s`$ for their fraction. If the bucket is empty take $F$ empty and $`p_s=0`$. Otherwise with $`a_0`$ any tag in the bucket,

```math
 A=a_0+V,\quad F=V^\perp,\quad p_s=1/|A|,
 \qquad \chi_h=(-1)^{z+h\cdot a_0}\quad(h\in F).
```

The seed is sampled **before** filtering. On a satisfiable input $`p=\mathbb E_s p_s\ge3/(32q)`$. Call a nonempty seed small when $`\dim V\lt t`$. Every member of its hull decodes in polynomial time to a list containing a source solution. The unconditional forced mass on other seeds is at most $`2^{-t}`$.

For a single record condition also on any private classical randomness of its supplier, drawn before the mask. Include this in $s$ for analysis only. In a purification of the successful preparation branch write the joint vector as

```math
 2^{-D/2}\sum_{h\in\mathbb F_2^D} |h\rangle\,|\psi_h\rangle ,
 \qquad \|\psi_h\|\le1 .
```

The latter vector includes an answer bit and all residual systems, even inaccessible ones. A supplied normalized uniform mask has unit column norms. A heralded version can have smaller norms from a coherent flag on a uniform input. All rejected mass is lost. With $Z$ the ordinary answer sign, put

```math
 g_h=\langle\psi_h,Z\psi_h\rangle,\qquad
 \delta=p^{-1}\mathbb E_s\, 2^{-D}\sum_{h\in F}\chi_h g_h .
```

This is the conditional signed correlation counting preparation failures as zero, twice the advantage if failures instead give fair replies. The polarity is included exactly once. The extractor keeps no postselected performance guarantee.

## Direct read and a sufficient test on forced masks

Apply Hadamards to the mask alone, measure it, run the full tag decoder on the resulting label, and test each decoded word against the original source. Tracing out the answer or measuring and ignoring it has no effect. For a small seed the true verified probability $`b_s`$ obeys

```math
 \begin{aligned}
 U_y&=2^{-D}\sum_h(-1)^{y\cdot h}\psi_h,\qquad
 b_s\ge\sum_{y\in A}\|U_y\|^2,\\[0pt]
 v_s&=2^{-D}\sum_{h\in F}\chi_h\psi_h
     =\frac{(-1)^z}{|A|}\sum_{y\in A}U_y,\qquad
 \|v_s\|^2\le p_s b_s .
 \end{aligned}
```

The hull average kills all flexible entries as vectors. In particular **no alignment across distinct seeds** is needed.

For each small seed allow a comparison vector $`w_s`$ in the full answer and residual space. It need never be supplied, prepared or computed. Suppose on small forced entries the average absolute calibration error between $`g_h`$ and $`\Re\langle w_s,\psi_h\rangle`$, weighted by their original probabilities and divided by $p$, is at most $`\eta`$. Put

```math
 R=p^{-1}\mathbb E_s {\bf1}_{\rm small}\, p_s\|w_s\|^2,
 \qquad \tau=2^{-t}/p .
```

For $`R\gt0`$, the unconditional success obeys

```math
 \Pr[\text{verified word}]\ge
 \frac{p}{R}\max(0,\delta-\eta-\tau)^2 .
 \qquad (1)
```

Indeed the mean of $`\Re\langle w_s,v_s\rangle`$ over small seeds, zero elsewhere, is at least $`p(\delta-\eta-\tau)`$. Its square is bounded by $`pR\,\mathbb E b_s`$ by Cauchy when the lower bound is positive. If $R=0$ this positive case is impossible.

For a deterministic table, on forced masks it suffices that

```math
 \psi_h=|b(h)\rangle u_{b(h)},\qquad
 w_s=|0\rangle u_0-|1\rangle u_1
```

with fixed unit vectors for the two answers. This gives $`R\le2`$ and $`\eta=0`$. A classical mixture may pick a different table and vectors for every record. If the supplier keeps an orthogonal label for one of $L$ groups on forced masks, each with its own fixed answer vectors, add the corresponding references in those orthogonal subspaces. Then $`R\le2L`$. Copying the entire mask on flexible entries still costs nothing here.

For the single-group rule, if a fraction $`\epsilon`$ of forced columns have arbitrary normalized deterministic-bit garbage instead, each contributes at most two units of calibration error, so $`\eta\le2\epsilon`$. A common ray with varying **relative phases** can consume this budget. If only the inaccessible work is dephased between the two answers with fixed states conditional on the bit, the reference above still works. A bound on the measured probabilities alone controls none of these relative phases.

## A single stochastic pair behaves differently

Assume successful unit columns on the small forced set of the form

```math
 \psi_h=\sqrt{P_h(0)}\,|0\rangle u_0+
        \sqrt{P_h(1)}\,|1\rangle u_1 .
```

Again the two unit vectors are fixed within the forced set of one seed. No independence or restriction on the two probabilities is assumed beyond summing to one. In the correct, wrong order let $r$ be the first square root minus the second and $s'$ their sum. Then

```math
 r=\chi_h\Re\langle w_s,\psi_h\rangle,\qquad
 \chi_h g_h=rs',\qquad r^2+(s')^2=2,\qquad s'\ge1 .
```

The answer statistic involves squared amplitudes. For all these pairs,

```math
 rs'\le\beta+(1+\beta)r .
 \qquad (2)
```

For $`r\le0`$ use $`rs'\le r`$ and $`r\ge-1`$. For $`r\ge0`$ the right side is nonnegative and its square minus $`(rs')^2`$ factors using the cubic for $a$ as

```math
 (r-a)^2\left(r^2+2ar+(1-a-a^2)^2\right).
```

Equality holds at $-1$ and at $a$, where $`s'=a^2+2a`$. Thus $`\beta`$ is the largest average probability difference compatible with zero mean square-root difference. Average (2) on the retained forced entries and use the same vector bound to get

```math
 \Pr[\text{verified word}]\ge
 \frac{p}{2(1+\beta)^2}\max(0,\delta-\beta-\tau)^2 .
 \qquad (3)
```

If whole preparations sometimes fail, a zero column on a rejected seed also satisfies (2) with zero signed score and difference. A mask-dependent attenuation is covered directly by (1) with its own calibration charge. It need not obey the normalized-column identity.

## A growing family misses every decodable tag

On the first three bits activate all proper clauses except those excluding the three one-hot words. Force each remaining bit to zero by all four signs of two other fixed names alongside its negative literal. Thus the source words are exactly $1,2,4$, zero-padded. All buckets are computable by testing these three on the supplied hash. This family has a cheap direct classical solution.

For a nonempty bucket choose a surviving word $x$, put $`u=E(x)`$, and answer relative to $`z+h\cdot u`$, correct for every forced mask. Use the $d$ mask bits $l$ on the **last field coordinate** of the tag. Conditional on the forced subspace, $l$ is still uniform. The tag differences from the chosen word have linearly independent restrictions to the first field coordinate, since the three one-hot words are affinely independent. Thus there are equally many completions of every last block.

Take $`w=K/2^d`$ approaching $`a/(1+a)`$ from below with positive integer $K$, and put

```math
 r_+=w/(1-w),\qquad s_+=\sqrt{2-r_+^2}.
```

For the first $K$ values of $l$ use amplitudes $(0,1)$ in correct, wrong order. Else use $`((s_++r_+)/2,(s_+-r_+)/2)`$. No work is retained. The mean signed correlation **on each nonempty forced set** is $`w(s_+-1)`$, tending to $`\beta`$. The mean square-root difference vanishes exactly. The computation uses only the actual hash, mask and polarity and the three easily enumerated possibilities.

In the ordinary answer basis, the sum of the two amplitudes depends only on $l$, so its spectrum has zero first tag bit. Their difference is the character at $u$ times a zero-mean function of $l$, up to polarity. Hence its spectrum is at labels $u+v$ where $v$ is a **nonzero** shift supported on the last field coordinate. None has a valid tag decomposition. Indeed any alternative odd set of at most $t$ field words would differ from the singleton by an even support of size at most $`t+1\le 2t-2`$. Its first $t-1$ odd sums vanish. By squaring, so do all sums of degrees one through $2t-2$. On the nonzero support the first consecutive sums through its size have invertible Vandermonde matrix times an invertible diagonal. Hence that support is empty. Even cardinality rules out a remaining zero. This contradicts the nonzero shift.

On dead seeds use a constant answer with no retained work. The direct receiver therefore returns no word at all in exact arithmetic. A polynomially specified rotation implements the construction to any inverse-exponential error with polynomial overhead. The conclusion concerns this decoder. Trying to restore a deleted high coordinate, for example, is an additional operation. In this construction even the first field coordinate of a shifted label can expose $x$.

## Costs and signed checks

Let $B$ denote a known inverse-polynomial lower bound from (1) or (3). The extractor pays the entire record preparation cost on each attempt, plus $D$ Hadamards, one polynomial tag decode and at most $t$ source checks. A per-attempt trace distance at most $B/2$ from the specified state including its failure flag preserves probability $B/2$. Independent attempts costing $`O(B^{-1}\log(1/\xi))`$ records give error at most $`\xi`$. No favorable seed is sampled on demand. For fixed polynomial thresholds the discarded $`\tau`$ is negligible at large sizes, with finite exhaustive fallback. NO instances cannot produce an accepted word. Preparation and cutoff must have polynomial cost on both cases to infer a uniform polynomial algorithm. The fixed signed layout and its pin preparation are [charged at full length](one-witness-from-the-average-over-forced-histories.md#construction-cost).

The [signed checks](../experiments/extracting_a_witness_from_one_coherent_mask_record_per_fresh_hash.py) use the original three-word file and the file with all eight clauses active. There were 256 complete signed trials, with both polarities and both trial bits. All 1,024 proposed tag labels went through the original decoder. Among 64 labels with an odd decomposition, 49 contain a valid source word. None verifies on the negative source.

* A clean answer at the triple character $767$ reads it with probability $1/2$. Adding the phase character at $2$ preserves all measured responses but shifts the two outcomes to $2$ and $765$, both rejected. Copying every mask to inaccessible work instead makes the output uniform, giving $49/1024$ success. For the [old full seed distribution](one-witness-from-the-average-over-forced-histories.md#checks-on-actual-public-positions) with wrong singleton answers, triple parity and constants otherwise, the deterministic clean yield is $5530249/16777216$. Reversing a singleton reply preserves its Fourier probability at the tag. The checks also leak every flexible mask and vary phase errors only on forced entries.
* In 72 comparisons over all nonempty subsets, representatives, polarities and three thresholds, integer amplitude components with one square root give **exactly zero** at every decodable label. With the same per-mask probabilities independently sampled into a deterministic table, the selected label alone has positive probability. For $K=3$ out of eight, the correlation is about $0.105234$ and this probability is about $0.005662$. The check contracts the answer Gram directly against the tag character. Through five source bits, all 831 nonzero last-coordinate shifts on the three labels failed the decoder.
* [The padding check](../experiments/check_spare_names_in_the_coherent_mask_body.py) compares all 51,139 ordered signed rows of sizes zero through three on three through thirteen sites. The prior constructor spent over a minute scanning for spare names at nine source bits. Each literal occupies at most one of the first three names, so [the shorter scan](../experiments/forced_public_choices_in_two_activation_halves.py) preserves the exact order. The nine-bit source now builds in about $0.21$ seconds on the test host. Its 241 mask bits, 17,799 body names and 69,604 active clauses were checked on both signed trials at both polarities. The checks use the signed sparse activation rows. The full expansion is the parent theorem.
* [Lean](../lean/ForcedAnswerAmplitudes.lean) checks the supporting line, its contact, cancellation and the per-seed tangent bound for averaging. The quantum access and decoding arguments above are mathematical.

If an efficient supplier meets the positive hypotheses on every satisfiable input with the required clock, the result puts SAT in $`\mathrm{BQP}`$ and hence gives $P=NP$ under the external premise $`P=\mathrm{BQP}`$. The cheap three-word source supplies no such general construction.
