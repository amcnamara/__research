# A late answer from a fixed population of forced signs

Let $r$ be positive and even. Pick a **uniform string with exactly half of each sign**. Given it, independently sample the private inputs of the $r$ positions from their sign laws. A preprocessor sees this entire file $X$ and retains state $M$ before a fresh uniform position is named. The reader gets this one state and may probe any individual bit in the file, including positions other than the named one. Probes may be coherent, including interference between a call and a bypass. Count a slot by the squared norm entering its active summand. Use the [two conditional mean total weights](the-geometric-mean-of-two-late-query-weights-with-advice.md#statement) $`L_+,L_-`$, their geometric mean $G$, the positive gap $`\beta`$ between the two probabilities of reporting plus, and the [cross witness](the-information-price-of-a-weak-late-answer-at-expected-cost.md#inputs-and-comparisons) of scale $A$. Charge $`I=I(X:M)`$ bits, including accessible records and prior entanglement as in those bounds.

Then

```math
\beta^2\le264\,I/r+2^{23}G/A .
\qquad (1)
```

Write

```math
R_0(b)=-\log_2\frac{1+\sqrt{1-b^2}}2,\qquad
d_r=\log_2\frac{2^r}{\binom{r}{r/2}} .
```

Whenever $`G=o(\beta^2 A)`$, including unbounded ratios of weights and vanishing bias,

```math
I\ge
\max\left\{
(1-o(1))\frac r2 R_0(\beta),\quad
(1-o(1))rR_0(\beta)-d_r
\right\}.
\qquad (2)
```

In particular the full [cutoff rate](the-cutoff-rate-for-two-unequal-quantum-query-weights.md) survives when $`\log r=o(r\beta^2)`$. The first estimate still charges order $`r\beta^2`$ in the opposite regime, since $`R_0(b)\sim b^2/(4\ln 2)`$ at zero. An upper bound of this order uses no late queries. Independently send the signs through binary symmetric channels with crossover $`(1-\beta)/2`$ and keep their outputs. Entropy subadditivity gives at most $`r[1-H_2((1+\beta)/2)]`$ bits. We have not determined the leading constant throughout.

## Comparisons

[Amireddy, Behera, Srinivasan, Sudan and Willumsgaard, Section 7](https://arxiv.org/pdf/2608.21730#page=29) restrict the middle slice by a uniform matching and use opposite bits on each edge. We take this restriction as given. Here the endpoint order matters because the two clocks can be arbitrarily different.

[Ben-David and Ebtehaj, version three, Theorem 7.12](https://arxiv.org/pdf/2610.06835v3#page=67) allow a general outer law in the composition inequality. In particular this permits outer signs with a fixed count. The second assertion there identifies a scale through many instances with one common answer. We grant both. The question here arrives after preprocessing. It uses a single retained state, two conditional active weights and possibly shrinking advantage.

## Keep the requested physical sign

Choose a uniform permutation $F$ of the $r$ positions, grouping consecutive positions in ordered pairs. Use independent fair signs on the first members and the opposite signs on their mates. Sample all payloads independently given the resulting signs. Every middle string has $`2^{r/2}((r/2)!)^2`$ compatible permutations. Uniformly choose one pair and request **its first member**. Conditional on the file, every position has probability one half to be a first member, hence probability $`1/r`$ to be requested. The entire original experiment is reproduced. Both the actual reader and the preprocessor can ignore $F$.

For a fixed $F$ the paired inputs are independent with conditional laws

```math
\nu_+\otimes\nu_-,\qquad \nu_-\otimes\nu_+ .
```

If $B$ maps the negative square-root probability vector to the positive one with norm one, its adjoint maps back. Use $`B\otimes B^*`$. This has norm one, maps the new vectors correctly and filtering by any single bit affects just one factor, giving norm at most $`1/A`$. Routing the address on each slot is an input-independent permutation. It covers access to either endpoint of **any** pair in superposition without changing the active norm.

Let $`b_F`$ denote the signed gap conditional on the ordering. Allow it to be negative and reverse the output convention in the conditional bound if needed. Let $`I_F`$ and $`L_{\pm,F}`$ denote the corresponding information and two costs, and $`G_F=\sqrt{L_{+,F}L_{-,F}}`$. The sign is fair on every ordering. Thus

```math
\mathbb E b_F=\beta,\qquad
\mathbb E L_{\pm,F}=L_\pm,\qquad
\mathbb E G_F\le G,\qquad
\mathbb E I_F=I-I(F:M)\le I.
```

The last identity uses conditional independence of the ordering and the retained state given the actual file. Apply [the independent inequality (2)](the-geometric-mean-of-two-late-query-weights-with-advice.md#statement) to the $`r/2`$ pairs, then average and use $`(\mathbb E b_F)^2\le\mathbb E b_F^2`$. This gives (1).

For the first term of (2), take $`\delta\downarrow0`$ slowly enough that $`G=o(\delta\beta^2 A)`$. Remove orderings with $`G_F\gt\delta A b_F^2`$. Their contribution to the second moment of $`b_F`$ is at most $`G/(\delta A)=o(\beta^2)`$. Put $`a_F=|b_F|`$ on the remaining orderings and zero elsewhere. Cauchy–Schwarz gives $`\mathbb E a_F\ge(1-o(1))\beta`$. On retained orderings, the independent cutoff estimate is uniform at this threshold. Otherwise a sequence of violating orderings with positive gaps would itself contradict that estimate. The function $`R_0`$ is increasing and convex on the unit interval by composition with the concave square root expression. Jensen gives the first term using continuity at positive arguments and the quadratic expansion at zero.

## Charge the type only once per line

To recover the second term of (2), consider the [coded grid](the-cutoff-rate-for-two-unequal-quantum-query-weights.md#balancing-the-code-comparisons) with $`s=2^d`$ possible messages at each point, a binary injective code $c$ of length $k$, and $`N=r^k`$ points of $`[r]^k`$. Each point $p$ has one incidence for each direction $j$, indexed by its position in the unique line through $p$ parallel to axis $j$. There are $`Nk/r`$ lines. All signs below use binary notation.

First use a **reference** distribution. Choose independent uniform messages $`m_p`$ and independent uniform mask bits $`D_{pj}`$. The physical sign of the payload at each incidence is

```math
Y_{pj}=c_j(m_p)\oplus D_{pj}.
```

Independently sample payloads given the signs. Call the resulting classical data $Z$, including the messages and masks. Under this reference the physical signs are independent fair bits independent of the messages. Define the **actual** distribution by conditioning on the event that every line has exactly half of each sign. The messages remain uniform and independent of the physical files. Each actual line gets its own independent original file and its own preparation of the retained state. There is no dependence of this preparation on the masks once the physical file is given.

Compare the actual classical and quantum state to the reference data tensored with a product of the **unconditional actual mean line states**. The relative entropy in bits is exactly

```math
D_{\rm rel}=\frac{Nk}{r}\,(d_r+I).
\qquad (3)
```

Indeed the classical event has probability $`2^{-Nkd_r/r}`$. At fixed classical data the quantum divergence is the sum of the individual divergences to the corresponding mean states. Averaging over the actual data gives the remaining term. Nothing requires a mask to be independent of the messages under the actual law.

### Testing a whole message

Give the masks to the comparison decoder. At each fixed mask, reference messages are independent and uniform. The reference payload laws conditional on each message have the product form of the [categorical test](the-cutoff-rate-for-two-unequal-quantum-query-weights.md#a-late-label-with-many-possible-values), with some digits complemented depending on the point. This merely exchanges $B$ and its adjoint on those digits. Its spectral moment bound for any decoder with invocation cap $`T=o(A)`$, at fixed $s$, is

```math
\ln\mathbb E_{\rm ref}\mathrm{Tr}\big(\omega e^{(\ln s)H_Z}\big)
\le N(2\ln s/\sqrt s+4+o(1)).
```

Here $`\omega`$ is the reference product memory state and $`H_Z`$ sums the correct-message effects for all point requests. The test is uniform over all masks, so averaging over reference masks preserves it. A decoder specified on the actual support is extended by completing its isometries on the other inputs. The variational bound, or the spectral measurement of $`H_Z`$ followed by the classical relative entropy inequality, now gives for actual success $`p_*`$

```math
\frac{k}{r}(I+d_r)\ln2
\ge p_*\ln s-2\ln s/\sqrt s-4-o(1).
\qquad (4)
```

The distributional penalty entered through (3). Bounding success by division by the event probability instead could be exponentially costly.

### Keeping both weights through the comparison

Pick a uniform point. Use the original readers on its incident lines. Undo each public mask on the output of its reader. Conditional on the requested message, these are independent binary symmetric channels of correlation $`\beta`$ on its code digits. To see this, at any fixed point each physical sign is fair and the output error after undoing the mask equals the original physical sign error. The line files are independent. On averaging over the requested point, the coordinates specifying the requests within the lines are independent and uniform. The same argument averages the controls over any asymmetry by position.

One precaution is essential in applying the [pair correction](the-cutoff-rate-for-two-unequal-quantum-query-weights.md#balancing-the-code-comparisons). Work **at each fixed mask** for the isometry. Two different messages have opposite physical signs on each direction where they differ. Use the multipliers

```math
c_+=(L_-/L_+)^{1/4},\qquad c_-=1/c_+
```

according to the **physical** signs. These are global weights with finite limiting choices at zero. The product on opposite signs is one, and the tagged inverse copy cancels changes within each message. Use the terminal correction ratios computed from the averaged symmetric channels above. The Gram identity holds pointwise since the fourth-root ratios for each output string are reciprocal, and outputs of zero averaged probability vanish on the corresponding actual support. No equality of error rates at each fixed mask is required.

Restore the actual average over masks, positions and messages. The mean query-vector energy per used direction, including the tagged copy, is

```math
\frac12(2c_+^2 L_++2c_-^2 L_-)=2G
```

at either message. Thus even an immense imbalance costs the same as in the independent calculation. The residual squared norm averaged over one pair at Hamming distance $h$ is $`\zeta^h`$ with $`\zeta=\sqrt{1-\beta^2}`$, by the independent symmetric channels. The same blank-start conversion with $K$ external positions has cap $`K-1`$ and gives

```math
p_*\ge 1-2\sqrt{W_c+2(s-1)kG/K},
\qquad
W_c=\frac1s\sum_{m\ne n}\zeta^{\mathrm{dist}(c(m),c(n))}.
```

For fixed $`\epsilon\gt0`$ choose $`k=\lceil(1+\epsilon)d/R_0(\beta)\rceil`$. As in the [cutoff calculation](the-cutoff-rate-for-two-unequal-quantum-query-weights.md#passing-to-the-cutoff-rate), nonzero random linear columns give some injective code with $`W_c\le 2^{-\epsilon d}`$. Take $`K=1+\lfloor A\sqrt{kG/A}\rfloor`$. For fixed $d$ and $`\epsilon`$ this gives $`K-1=o(A)`$ and $`kG/K=o(1)`$ even when the gap vanishes. Use (4), then let $d$ grow and $`\epsilon`$ decrease. This proves the second bound of (2). The masks, extra line preparations and potentially very large isometries all belong to a lower-bound comparison. A single physical reader has no such additional inputs.

## Actual signs and the failure of a repeated pattern

Use the [numbered public histories](the-quantum-adversary-cost-of-a-late-public-choice.md#return-to-numbered-activations). Each history has two signed arms with only one feasible. The corresponding physical trial pins the named history and marker. All known positions and headers are free in the address comparison. Each variable activation offset reads an individual private bit or its complement, independently of the marker. Both trials are available and the reader can probe any absolute row, including a row of the opposite member of the same pair. A single active call is still one addressed bit. The bounds count neither a joint parity of distant rows as one call nor the sparse list of active positions as the random-access input. A physical scan is permitted at its full price. Power-of-two populations use the previous header directly. For other even sizes one may fill unused histories with known constant pairs and sample requests only from the first $r$.

The [signed replay](../experiments/check_balanced_opposite_slots_on_real_activations.py) and [pairing test](../experiments/opposite_slots_in_a_balanced_public_file.py) gave the following controls.

* Across all orderings of two, four, six and eight positions the numbers of preimages per balanced string and late address were $1$, $8$, $144$ and $4608$. At eight there were $560$ different requested cases. The tensor witness on the $32$ by $32$ opposite-sign block passed all $144$ bit filters in either member. The largest norm was $`9/\sqrt{392}`$ to numerical precision.
* On $343$ names with $1152$ variable rows, all six balanced patterns over four histories passed with $32$ rotations of the nuisance choices. The $6144$ addressed checks included both trial signs, every requested history and all four target histories, with four phases per target. The original verifier checked $1536$ logical words. The rotation exercises every single-site choice. Only the proof uses the full product of independent conditional samples.
* The [recombining rotations](a-weak-late-answer-after-skipped-queries-recombine.md#the-public-signs) on the actual absolute positions gave costs about $`0.00481914`$ and $2050$ for a perfect answer with $4096$ slots, in either order. A gap of $`0.001`$ gave $`1.9531\cdot10^{-9}`$ and $`0.00136733`$. With a fair choice between endpoints **within** each logical bit followed by sign correction, the perfect control would cost about $`1025.0024`$ on each logical sign. Its geometric mean before this change was about $`3.1431`$.
* A single pure qubit depending jointly on all four signs retained about $`0.49528`$ bits, dropping to $`0.45117`$ on average conditional on the ordered pairing. The signed gap $`0.54568`$ and the two weights $`1.88291,4.34945`$ were preserved. On a separate two-by-two grid with a repetition code, only $128$ of $256$ masks occurred. Each exposed the four messages up to one global flip. This accounts for one bit of mask divergence and three of conditional message divergence, totaling the four bits charged in (3) before the memories.
* [Lean 4.19](../lean/BalancedLateSlots.lean) checks the scalar averaging and omitted-ordering estimates at trust zero with `propext`, `Classical.choice` and `Quot.sound`. The quantum and asymptotic steps are mathematical.

Finally fix one publicly known balanced pattern and choose either it or its complement by one fair coin. Keep the same independent conditional payload sampling. The population counts and all one-position laws agree with the main test. A single bit of advice now gives a perfect answer without a query, by storing the coin. Storing its noisy version costs $`1-H_2((1+\beta)/2)`$ bits of information at gap $`\beta`$. Consequently fixed counts alone cannot give the linear price in (1). None of these bounds apply to unrestricted access to a formula, and they imply no complexity-class separation.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/check_balanced_opposite_slots_on_real_activations.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/BalancedLateSlots.lean
```
