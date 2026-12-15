# Pricing a late cubic answer by receiver information under rare advice

[Counting attempted replies](charging-the-attempt-when-a-cubic-answer-can-abort.md) includes local rejection after the fresh question. It prices the actual receiver trajectory and the operation available to the output verifier.

**Result.** The [wire entropy test](charging-wire-entropy-with-rare-joint-quantum-advice.md) extends to the smaller receiver charge at the same scale of advice. Under the assumptions below,

```math
 \boxed{\displaystyle
 \sum_{\rm cuts} C_j\ge
   \left(\frac{3\sqrt3}{8192}-o(1)\right)\beta^2 h^2
 \quad\text{if}\quad
 \log_2(1/(p\beta))=o(h),\qquad \chi=o(\beta h).}
```

Here $`\beta`$ is the retained bias, $p$ the success probability before the question, $h$ the binary rank, $`\chi`$ the joint Holevo information already available, and $`C_j`$ the half-normalized information received across a cut. The [earlier block argument](what-average-quantum-information-buys-before-a-late-cubic-parity.md#the-retained-information-tradeoff) gives the better constant $`1/64`$ when $`\chi=o(\beta^2h)`$. A prior classical erasure flag that reveals a uniform label of $h$ bits with probability $`\beta`$ costs $`\beta h`$ bits of joint information and permits silence after the mask. On revelation answer the parity exactly, otherwise output a fair sign. Thus the dependence on bias in the allowance for advice matters.

## Which input is charged

Use the [original information model](information-received-after-a-late-cubic-parity-challenge.md#which-information-is-charged). A string of $m$ fair independent flags has product law $`\pi_0`$. Keep word $w$ with arbitrary probability $`f(w)`$, of mean $`p\gt0`$, before the question. The retained law is $`\mu=\pi_0 f/p`$. The affine label $`x=x_0+\sum_i v_i w_i`$ belongs to $`\mathbb F_{2^b}`$, with binary column rank $h$. Every inherited input-dependent register belongs to the distributed quantum memory $E$. Use

```math
 \rho=\sum_w\mu(w)|w\rangle\langle w|\otimes\rho_w,\qquad
 \sigma=\rho_E,\quad \tau=\rho_W\otimes\sigma,\quad
 \chi=D(\rho\Vert\tau).
```

The classical flags are $W$. Extra shared entanglement independent of the input is free. One may tensor in advance the independent resources for all masks. A fresh uniform binary linear functional $a$ is public. The sites' reply signs have product with $`S_a(w)=(-1)^{a(x^3)}`$ of mean $`\beta\gt0`$, counting all outcomes after the question. All spaces and schedules are finite. For each mask the schedule is fixed, including any private routing and timing communication. Keep environments of local isometries. Include the cost of generating or conveying answer bits if needed.

At a cut, group the sites on each side. With $R$ purifying the entire true input, charge

```math
 C_{j,a}=\frac12\sum_{\rm sends}I(M:R\mid B),\qquad
 C_j=\mathbb E_a C_{j,a}
```

in bits on the actual trajectory. Here $B$ denotes the receiving side's whole state before each delivery of $M$, in either direction. This uses [Touchette, Definition 8](https://arxiv.org/pdf/1404.3733v1#page=15). Charge long sends at every cut crossed. The price per initial draw is at least $p$ times the conditional price, with equality for this phase if rejection is silent. Independent restarts waste $`(1-p)/p`$ draws on average. Preparation and selection remain separate costs.

## A finite price with two different input tests

Choose $h$ independent columns in site order. Use the cut after the $j$-th of these columns for $`1\le j\lt h`$, and put $`l=\min(j,h-j)`$. Let $`L\ge4`$ be in natural units and $`0\lt y\lt1/2`$. Take $`A_{L,y},B_L`$ from [the joint two-direction lemma, equation (1)](approximating-an-interactive-protocol-by-rotating-the-two-directions.md#statement), and set

```math
 m_L=4(\ln 2)A_{L,y}^2\frac{\tan(\pi y)}{\pi},
 \qquad \epsilon=\frac{B_L^4}{p}2^{-(l-1)/2}.
```

A larger upper bound for $`\epsilon`$ works as well. For any $`0\lt\gamma\lt\beta`$, if $`z=\gamma-\sqrt{\epsilon}\gt0`$ and

```math
 z\big(\log_2(1/\epsilon)-\log_2(e/z)\big)\gt\chi,
 \qquad\text{then}\qquad
 C_j\ge\frac{(\beta-\gamma)^2}{4m_L}.
 \qquad (1)
```

**True expectation.** Apply the two-direction lemma separately at this cut to every actual mask protocol $`W_a`$ on a purification of $`\rho`$. For each $a$ obtain one contraction $`T_a`$, with both oriented factorization norms at most $`B_L`$, and squared vector error at most $`m_L C_{j,a}`$. Write $`O_a`$ for the product observable of reply signs. On $E$ form the local flag compression

```math
 P_a(w)=(\langle w|\otimes I)T_a^*O_aT_a(|w\rangle\otimes I),\qquad
 Y=\sum_w |w\rangle\langle w|\otimes\mathbb E_a S_a(w)P_a(w).
```

The spectral norm of this Hermitian $Y$ is at most one. The true input is diagonal in the flags. Multiplying its flag blocks by target signs is equivalent in the overlap to inserting on the reference the diagonal sign of its orthogonal flag copy. Such a copy is available in a purification even when the advice is noncommuting. Expanding the difference of the two expectations, then applying Cauchy to the mask average, gives

```math
 \mathrm{Tr}(\rho Y)\ge\beta-2\sqrt{m_L C_j}.
 \qquad (2)
```

This estimate uses no change of input to choose the rotations or the approximation. It counts failed replies at their original weights.

**Comparison second moment.** In $`\mathrm{Tr}(\tau Y^2)`$ the memory is independent of the flags. Positivity of each averaged square first permits replacing $`\mu`$ by $`\pi_0`$ at factor $`1/p`$. Only then expand in ordered masks $`a,a'`$. For this pair of masks take decompositions in the left row and right column orientation for $`T_a^*,T_a,T_{a'}^*,T_{a'}`$. The two adjoints use the opposite orientation of the underlying maps. Fix these decompositions **before** inserting flags. The product $`P_a(w)P_{a'}(w)`$ has a representation

```math
 \sum_s U_s(w_{\rm L})\otimes V_s(w_{\rm R}),\qquad
 \left(\max_{w_{\rm L}}\left\|\sum_s U_sU_s^*\right\|\right)^{1/2}
 \left(\max_{w_{\rm R}}\left\|\sum_s V_s^* V_s\right\|\right)^{1/2}
 \le B_L^4
```

up to arbitrarily small slack. Indeed the two local bras, kets, projections back onto the inserted flags, and local reply contractions all have norm at most one in the corresponding products. All index sets can be fixed for the pair of masks, including on originally rejected words. The [Lean file](../lean/ModularFactorComposition.lean) checks the matrix composition steps `ModularFactorComposition.rows` and `cols`. They bound the products of squared norms before taking infima.

For clarity, purify $`\sigma`$, stack the left adjoints applied to that vector and stack the direct right factors applied to the same vector. The maximum norms of these stacks have product at most the displayed bound. Condition on all flags outside the independent columns. The mixed part of the phase $`S_aS_{a'}`$ has binary rank $r$ on the two selected subspaces for the form

```math
 (u,v)\longmapsto(a+a')\big(uv(u+v)\big).
```

Purely local signs can be absorbed in the two stacks. Normalizing the sign matrix by the square root of its number of entries gives spectral norm $`2^{-r/2}`$, since its row inner products distinguish precisely the cosets of the left kernel. Cauchy on the two stacks bounds the absolute ordered comparison by $`B_L^4\,2^{-r/2}`$, without requiring that an ordered product be Hermitian.

Orient the shorter space as the row space. For nonzero $u$ there the map $`v\mapsto uv(u+v)`$ is injective on the opposite space because the spans are disjoint. Since $`a+a'`$ is uniform, the expected left-kernel size is $`1+(2^l-1)2^{-(h-l)}\le2`$. Thus $`\mathbb E 2^{-r/2}\le2^{-(l-1)/2}`$, as in the [ordered-mask comparison](pricing-the-joint-quantum-memory-of-a-selective-cubic-filter.md#ordered-pairs-of-questions). We have proved

```math
 \mathrm{Tr}(\tau Y^2)\le\epsilon .
 \qquad (3)
```

Apply the [spectral measurement inequality (3)](when-a-public-question-forces-traffic-across-the-entire-line.md#a-sharp-scalar-inference) to this same $Y$. The hypothesis of (1) rules out $`\mathrm{Tr}(\rho Y)\ge\gamma`$, so (2) proves the price. Using inconsistent approximations on the two faces would invalidate the positive square at the start of the comparison.

## Summing cuts

Take $`D=o(h)`$ growing faster than $`1+\log_2(1/(p\beta))+\chi/\beta`$. On cuts with the following value at least $`\sqrt h`$, take

```math
 L=\frac{\ln 2}{4}\left(\frac{l-1}{2}-\log_2(1/p)-D\right),
 \qquad y=\frac1{\sqrt3 L}.
```

For large $h$, $`B_L\le e^L`$ gives $`\epsilon\le2^{-D}`$. Every fixed positive fraction $`\gamma/\beta\lt1`$ therefore works eventually. The included cuts have $`\sum L=(\ln2/32+o(1))h^2`$ since $`\sum l=\lfloor h^2/4\rfloor`$ on all selected cuts. Also $`Lm_L\to64\ln2/(3\sqrt3)`$. Summing (1) and then letting the fixed fraction decrease to zero proves the leading term. The operator approximations at distinct cuts need not agree with one another.

## Checks against the true trajectories

The [numerical replay](../experiments/rotating_the_two_directions_of_a_quantum_receiver.py) first uses two sends and a noncommuting singular density with sender marginal of rank three on four dimensions. At mixing weight $`10^{-9}`$ the finite difference for the normal derivative divided by $`2\ln2`$ is $`1.03947373177`$, versus actual price $`1.03947373149`$. At $`10^{-5}`$, each shifted face has its indicated squared factor identities to within $`3\cdot10^{-15}`$ in Frobenius norm. Testing the opposite orientation on those same factors misses by over $`1.65`$. Real and separately shifted contour quadratures at $`L=4,8,12`$ give matrices within $`9\cdot10^{-13}`$.

On the [eight-mask memory](charging-wire-entropy-with-rare-joint-quantum-advice.md#controls-on-both-laws), the code uses a purification retaining an untouched reference and evaluates the receiver conditional mutual information directly at all sixteen deliveries. At the first cut the average half-normalized sum is $`0.9320441955`$ bits, versus $`1.8038290771`$ bits of marginal wire entropy. With regularization $`2^{-24}`$ and $`L=8`$ the two shifted expressions for each full operator agree with the real contour within $`9\cdot10^{-14}`$. The bias changes from $`0.4502262537`$ to $`0.4400380353`$. The numerical mean squared error is $`0.0042796183`$. The independent-memory second moment $`0.1073887274`$ agrees with the sum over all $`64`$ ordered mask pairs, even though individual imaginary parts reach $`0.0878`$. These are finite numerical controls. The proof uses the limiting contraction.

**Order of limits.** Purify the fair mixture of $`000,111`$ by an orthogonal reference bit. Alternate transmission of the middle copy with no gates for $k$ round trips. Both sides always retain a copy, so $`C=0`$ although every message has entropy one. With regularization $`\delta`$, on the original support each send multiplies by $`e^{itd_\delta}`$ at its own directional argument $t$, where $`d_\delta=-2\ln(1-\delta/2)`$. Thus the smoothed amplitude is $`\widehat K_L(kd_\delta)^2`$. For $`g(t)=t\coth t`$, $`g(0)=1`$, the transform at frequency $s$ is

```math
 \widehat K_L(s)=
 \frac{(g(L+s/2)+g(L-s/2))/2-g(s/2)}{g(L)-1},
```

by the cosine product identity and the kernel normalization. At $`k=2^{20}`$, $`L=8`$, the replay gives squared loss above $`0.99`$ for $`\delta=2^{-10}`$ and below $`5\cdot10^{-28}`$ for $`\delta=2^{-40}`$. The mixing parameter goes to zero for **each fixed protocol** in the joint lemma. Keeping it fixed would not give the round-independent assertion.

## A receiver price where the block bound gives zero

Use the [rare pure memory control](charging-wire-entropy-with-rare-joint-quantum-advice.md#controls-on-both-laws) at $`h=4097`$. Retain twelve outer equalities at $`p=2^{-12}`$, leave the vacuum and cube superposition of rare weight $`h^{-2}`$ at the first site and ask for $`\beta=2h/(1+h^2)`$. As checked there, $`0.000121\lt\chi\lt0.000245`$. The block receiver inequality cannot certify a positive charge. For (1) use $`\gamma=\beta/16`$, $`D=80`$. We have $`z\ge\beta/32`$, $`\log_2(e/z)\lt18`$, and $`62\beta/32\gt\chi`$.

Choose $`L=(\ln2)(l-185)/8`$ on cuts with $`l\ge305`$. These have $`L\ge10`$ and $`\epsilon\le2^{-80}`$. Use $`y=1/(2L)`$. Here $`L\coth L-1\ge0.9L`$, $`\sin(\pi/L)\ge(\pi/L)(1-1/60)`$, so $`A_{L,y}\lt3`$. Using $`\cos(\pi/(2L))\ge1-10/800`$ gives $`m_L\le19(\ln2)/L`$. The rational part of the replay yields

```math
 \sum C_j\ge\frac{(15\beta/16)^2}{608}\sum_{l\ge305}(l-185)
 =\frac{32653042192107}{27408638917088768}
 \gt0.0011913 .
```

This gives over $`2.9085\cdot10^{-7}`$ bits per attempted input with silent rejection. The [coherent return](what-average-quantum-information-buys-before-a-late-cubic-parity.md#a-rare-pure-component) leaves this advice alone and costs below $`0.502983`$ retained receiver bits. Its same bound $`O(\beta^2 h^2)`$ holds on the growing family with this bias.

## Prior and scope

[Braverman and coauthors, Theorem 5.7](https://arxiv.org/pdf/1505.03110#page=29) already lower-bound prior-free quantum information complexity by generalized discrepancy at sufficiently small constant error. The [strip interpolation framework of Sutter, Berta and Tomamichel, Theorem 3.1 and Lemma D.1](https://arxiv.org/pdf/1604.03023#page=6) and the [modular approximation](approximating-an-interactive-protocol-by-rotating-the-two-directions.md) provide the analytic comparison here. The changed inference is on one actual correlated input, with vanishing bias allowed and the same contraction for both orientations of a test on another input. This supplies neither a way to implement the approximation with low communication nor a witness procedure or complexity-class implication.
