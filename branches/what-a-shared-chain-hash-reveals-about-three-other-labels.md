# What a shared chain hash reveals about three other labels

The [one-phase comparison](one-address-phase-on-a-public-witness-register.md) at `5fb56b5e` and the [stopped verifier](stopping-a-quantum-score-before-the-verifier.md) at `7356f39a` survive this independent check. Three labels whose XOR is the target give a small, explicitly computable residual in the ideal shared law. A measured score, if available, can use one call per matrix entry and interpolation at the original label length. The stopped bound has the best possible constant for general address-dependent preparations.

## Keep all binary relations

Use the [padded auxiliary address](reading-a-public-pair-from-an-unanchored-active-chain.md#which-active-law) with $d=20$, $m=649$, $M=1024$, $K=ML$, $`e_j=M(j+1)-1`$, and a field of order $q$ as in that comparison. Each label $x$ has $L$ binary coordinates beginning with a one. Write $`P_x(Z)=\sum_j x_j Z^{e_j}`$. The sign $`\chi_x`$ is minus one when the XOR of the $m$ slot products is one. Use exactly the same origin, slopes, masks and last hash argument $`\xi`$ at every label.

In an ideal law each of the $dm$ row and slot pairs has a fresh uniform binary linear functional, applied to **every** label. For any set $S$ of labels and $`p=2^{-d}`$, put

```math
 F_S=\prod_{x\in S}\chi_x,\qquad
 B_S=\left(\sum_{A\subseteq S}(-2)^{|A|}p^{\mathop{\mathrm{rank}}\nolimits_2(A)}\right)^m,\qquad
 D=\frac{d(K-1)+m-1}{q}.
```

Then $`|\mathbb E F_S-B_S|\le D`$. To see the ideal moment, expand the product at one slot. Simultaneous ones are always consistent because of the leading coordinate. Their probability over all rows is $p$ to the binary rank of the indicated labels. The slots are independent in this ideal law.

Replace a whole row at once. Freeze the other rows, which may include earlier replacements. At each slot $s$, sum modulo two all labels for which every other row contributes one there, obtaining $`t_s`$. If every sum vanishes, the sign product is one on both sides, including any contribution from a front mask slope. Otherwise the fresh product averages to zero. For the old product the coefficient of the uniform binary mask origin is

```math
 \sum_{s,j} t_{sj} w_s (a+c_s b)^{e_j},\qquad
 w_s=1\ \text{in front},\qquad w_s=\xi^s\ \text{in the last row}.
```

Here $a,b$ are the point origin and slope. Specialize the last hash to one to prove nonvanishing as a formal polynomial. Pick a nonzero column $j$ of the sums. The total degree $`e_j`$ separates it. The first $m$ binomial coefficients are odd because the lowest ten exponent bits are ones. Vanishing would force $`\sum_s t_{sj}c_s^i=0`$ for $`0\le i\lt m`$, contradicting invertibility of the Vandermonde matrix on the distinct slot parameters. Outside the roots the mask average vanishes. The total degrees give the stated sum of row costs, including $`(m-1)/q`$ once for the common hash. This comparison controls each moment separately.

## Charge a triple in a two-phase probability

For target $v$ write $`I=(1-\chi_v)/2`$, $`\omega=\mathbb E I`$ and $`\Delta(f)=\mathbb E[f\mid I=1]-\mathbb E f`$. If $x,y,z$ are distinct other labels with $`v=x+y+z`$, they are independent over the binary field. The four labels have just one dependence. Put

```math
 \mu=(1-2p)^m,\qquad
 \tau=\left((1-2p)^4+16(p^3-p^4)\right)^m,\qquad
 \delta=\frac{\mu^4-\tau}{1-\mu}.
```

The ideal change for $`\chi_x\chi_y\chi_z`$ is $`\delta`$. For four distinct off-target labels spanning $v$, exactly three sum to $v$. The fourth is independent of that triple, since the only normalized elements of its span are the three labels and $v$. The change becomes $`\mu\delta`$. In either case the actual change differs by at most $`5D/(2\omega)`$. Indeed

```math
 2\omega\Delta(f)=(\mathbb E\chi_v)(\mathbb E f)-\mathbb E[\chi_v f].
```

The right side costs at most $3D$ to replace, while $`|2\omega-(1-\mu)|\le D`$ multiplies an ideal change of magnitude at most two.

In a probability expansion using exactly two signs on each of two interfering paths, cancel repeated labels in each product. Count absolute coefficient masses $`A_1`$ for remaining products containing $v$, $`A_3`$ for the off-target triple case and $`A_0`$ for the other nonconstant products. By the [target-only replacement](one-address-phase-on-a-public-witness-register.md#which-paths-a-second-phase-needs) outside the span, the absolute gap is at most

```math
 2A_1+\left(|\mu\delta|+\frac{5D}{2\omega}\right) A_3
       +\frac{D}{\omega}A_0.
```

At the full row and slot counts $`7\cdot10^{-12}\lt-\delta\lt8\cdot10^{-12}`$. This is a fixed constant. Large path masses can still spoil the estimate. In particular this calculation alone gives no asymptotic obstruction at inverse-polynomial gaps.

## A single measured bit for each form at each nonzero slope

Assume a repeatable public circuit with acceptance probability $`s(a)`$ on ordinary addresses. For a genuine target let $`|\Delta(s)|\ge g`$ at this field. Take $`L\ge2`$, the [active floor](reading-a-public-pair-from-an-unanchored-active-chain.md#a-quantitative-transfer-for-a-genuine-solution) $`\omega_0`$ and

```math
 \rho=\frac{2\omega_0 g}{d}-\frac{2+\sum_{j\lt L} e_j}{q},
 \qquad \gamma=\rho-\frac{L-1}{q}.
```

For $`\gamma\gt0`$ and $`q\gamma^2\ge16L`$, one trial using $`q(q-1)`$ measured bits finds a verified word with probability at least $`(20/32)\gamma/(1-\gamma)`$. In particular the earlier positive $`\rho`$ condition $`q\rho^2\ge64K`$ suffices, since then $`(L-1)/q\le\rho^2/64`$ and $`\rho\le1`$.

First check centering. For $`\psi=s-\mathbb E s`$ the magnitude of $`\mathbb E[\psi\chi_v]`$ is at least $`2\omega_0g`$. Replace only the target row bits by fresh fair bits, leaving every input to the score unchanged. The final centered expectation is zero. Average the absolute step contributions over a uniform row. Their mean is at least $`2\omega_0g/d`$. Freeze the other address rows and replacement bits. Empty surviving slot set $T$ contributes zero. Otherwise the new parity averages to zero. Write the varied point origin as $`\alpha b`$, losing at most $1/q$ for slope zero. Freeze the uniform ratio $`\alpha`$ and either the front mask slope or last hash, discarding zero last hash at cost at most $1/q$.

The old parity at given slope $b$ is a fixed bit plus a binary dot product of the form origin $h$ with

```math
 G(b)=\sum_j v_j A_j b^{e_j}=b^{M-1} Q(b^M),\qquad
 A_j=\sum_{s\in T} w_s(\alpha+c_s)^{e_j},\qquad
 Q(Z)=\sum_j v_j A_j Z^j.
```

Each $`A_j`$ is a nonzero polynomial in the ratio by the same Vandermonde test with weights $`w_s`$ nonzero on $T$. Discard any zero coefficient multiplier at cost at most $`\sum_j e_j/q`$. The constant bit may vary with the slope. Taking absolute Walsh coefficients separately for every slope thus gives mean score at least $`\rho`$, setting the score of discarded choices to zero and keeping the denominator $q$ over slopes. The support of $Q$ on surviving choices is exactly the target. These arguments also justify the original measurement of the centered matrix by a bit minus a fresh ordinary bit, since each entry has expectation $`\psi`$.

Now $`b\mapsto b^M`$ is a field permutation. At most $L-1$ nonzero slopes have $`G(b)=0`$. At the others the Walsh coefficient ignores any constant centering, so the expectation of a measured sign $`1-2B`$ has twice the absolute coefficient of $`\psi`$. Use row index $`b^M`$. For each $`b\ne0`$ place the sign measured at form $h$ in the column indexed by $`U_b^{\mathsf T}h`$, where $`U_b`$ is multiplication by $`b^{M-1}`$ in binary coordinates. The Walsh coefficient at $`Q(b^M)`$ now uses exactly the old character at $`G(b)`$. Set row zero to zero. No query needs $T$, $Q$, the true support or a conditional draw.

For any good fixing sum the absolute sampled coefficients along $Q$ and divide by $q$. On bad fixings count zero. By convexity the mean is at least $`2\gamma`$, allowing even the complete loss of the extra zero frequencies. The statistic lies in $`[0,1]`$, so it reaches $`\gamma`$ with probability at least $`\gamma/(1-\gamma)`$. The [existing list implementation](../experiments/recovering_nonzero_coefficients_from_unanchored_binary_scores.py) accepts this matrix at threshold $`\gamma`$ with degree bound $L-1$. Run it on every trial regardless of the unobserved fixing. Check all normalized candidate supports against the original formula. A five-bit draw for the row counts unused codes as failures, giving the factor $20/32$.

Charge fresh preparation for each entry. A polynomial field size, an inverse-polynomial lower bound for $`\gamma`$, polynomial-cost uniform circuits and a fixed polynomial trial cap give a bounded clock on both answers. No negative input passes verification. For the paired task apply the [known-word split](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) with its prescribed extra bit and run both field checks. The guarantee needs a genuine target on every satisfiable input. Constructing that score remains open. Only after such a construction would the external premise $P=BQP$ give $P=NP$ via this reduction.

## A sharp interrupted run

Remove $t$ designated gates, each acting identically outside valid assignments in its query register. Keep the rest of the computation and call the score $`s_0`$. At an ordinary address let $`p_j`$ be valid mass in this run just before the removed gate $j$. The two hybrids differing only there have the same earlier identity substitutions. Their squared state distance is at most $`4p_j`$ after that gate and stays bounded through the common purified suffix. Trace distance bounds the change of probability by at most the state distance. Thus $`|s-s_0|^2\le4t\sum_j p_j`$. With $`f=I/\omega-1`$ and $`P=\mathbb E\sum_j p_j/t`$, Cauchy–Schwarz gives

```math
 (\Delta(s)-\Delta(s_0))^2
 \le\mathbb E f^2\,\mathbb E(s-s_0)^2
 \le\frac{1-\omega}{\omega}\,4t^2 P.
```

This is the success of stopping the identity run at a uniformly chosen gate on an **ordinary** address. Use a power-of-two index range and count excess indices as failures for a strict clock. When the retained absolute gap drops below $g/2$, the ordinary hit probability before rounding is at least $`\omega g^2/(16t^2)`$. Run both attempts with the matrix guarantee at half gap. A failed-clause phase acting on invalid words does not meet the gate hypothesis.

For sharpness fix a public predicate accepting exactly the word 11, with invalid reference 00. Compute $I$ at the known label. Prepare these two states in order 00, 11 with amplitudes $`\cos\theta,\sin\theta`$, where $`\theta=2\arctan(\epsilon |f|)`$. Follow each verifying sign by reflection in the prepared state. The angle ends at $`(2t+1)\theta`$ with queries and stays at $`\theta`$ without. Accept the plus Hadamard outcome when active and the minus outcome otherwise. For fixed $t$ and fixed $`0\lt\omega\lt1`$, as $`\epsilon\to0`$,

```math
 s-s_0=\mathop{\mathrm{sgn}}\nolimits(f)
 \frac{\sin(2(2t+1)\theta)-\sin(2\theta)}{2}
 =4t\epsilon f+O(\epsilon^3),\qquad
 P=4\epsilon^2\mathbb E f^2+O(\epsilon^4).
```

Consequently the certified lower bound divided by actual success tends to one. These are ideal two-state gates. Arbitrarily accurate approximations suffice by continuity for each fixed positive tolerance. The construction tests a universal constant and starts with the answer public.

## Replay

Run [the independent checker](../experiments/check_shared_chain_signs_and_measured_witness_scores.py) at `ba984fa74` with Python 3.11 or later.

* In the smallest two-row, two-slot model at $q=4$, the literal origin, slope, mask and hash tables give all sixteen published moments across 65,536 addresses. On labels 1, 3, 5, 7 the target 7 is active with probability $55/2048$ and the product of the other three changes by $-12987/11264$. Rehashing independently for each label preserves every single mean but moves the four-sign product mean from $141/256$ to $275/512$. The ideal triple change here is $-5/64$. The small field has no useful root guarantee.
* On two rows and slots at $q=256$ the public planted signal is the chain bit of label 3 with an independent flip of probability $1/16$. The first sampled matrix among seeds 0, 1, 2 returns the planted word. The other two miss. Each makes 65,280 calls. In fixings with both slots live, the front and last zero frequencies occur at nonzero slopes 156 and 129 respectively. Centered two-bit signed sums are 28,781 and 28,583. One-bit absolute sums are 57,128 and 57,190, all divided by 65,536. Both sign lists at threshold $4/5$ contain just the planted support. These are measured matrix controls at a chosen local threshold.
* With the first table and $`\epsilon=2^{-20}`$, the stopped lower bound exceeds $0.99999$ times actual success at one, three and eight queries. The checks use rational arithmetic. No large-field quantum computation was performed.
