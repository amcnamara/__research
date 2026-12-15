# Preparing a signed witness from the failure pattern alone

**Result.** The four-cycle and a shared group of five two-literal controls in the [previous comparison](coupling-dependent-reveal-sets-to-a-verified-signed-output.md) still attain certainty using phases of the reported failures alone. On another connected family, giving the first operation the raw controls raises the optimal probability from $`(1/2+\sqrt{509\cdot515}/1024)^m`$ to one, where $m$ counts added groups of nine sites. This holds against joint retained work of any dimension. Complex scalar phases attain the smaller probability. The signed classical solver already returns the word.

## Which operation sees the controls

Start in the uniform positive superposition on the actual sites. The input is a shuffled list of proper signed triples, the query name and optionally a pin checked at the end. Parse target sites $L$ publicly, with the other sites $R$. The first operation preserves the word $x$ and leaves a unit work vector $`f(Y(x))`$, including any phase, for the full ordered vector $Y$ of individual failed clauses. Equal reports must give identical vectors. The earlier model allowed $`f(Y(x),x_R)`$. Preprocessing can depend on the public formula in both cases. In particular one can compute the forced word. No computational path may be removed for free.

The final unitary can act arbitrarily within each simultaneous Pauli $X$ eigenspace of $L$, including on $R$ and all the work. Check the measured word against the original clauses and pin. Let $S$ denote the subset of minus labels on $L$ and $`p_S`$ their probabilities before this unitary. On a unique solution $w$, the optimal success for this fixed first operation is

```math
 2^{-|L|}\left(\sum_S\sqrt{p_S}\right)^2.
```

Indeed each projection onto the desired target word multiplies the norm of a sector by $`2^{-|L|/2}`$. Apply the triangle inequality including work. Conversely, within every nonempty sector send the normalized remaining vector to the same work state and $`w_R`$ with phase $`(-1)^{S\cdot w_L}`$. This attains the bound. Efficient realization needs a separate argument. The [state conversion formulation of Lee et al., Theorem 4.1](https://arxiv.org/pdf/1011.3020v2#page=5) motivates retaining the whole Gram matrix. Our restriction on the mixer and on the inputs to the first operation is additional.

## When phases still suffice

Grant [Hogg, section 4.2, equations 13 and 14](https://arxiv.org/pdf/1105.5459#page=10) and the [structured conflict calculation in section 3.1](https://arxiv.org/pdf/quant-ph/9812049#page=7). Whenever a report gives the target Hamming distance $d$ modulo four, the phase $`i^d`$ and the tensor product of $`(I-iX)/\sqrt2`$ prepare the target with certainty by single-bit multiplication. This includes saturated unary tests. The checker tries all sixteen four-bit answers. On each signed print below, two words differing at one target with all other targets correct have the very same full report. The distance rule alone cannot distinguish them.

**Half-probability triggers.** On the four-cycle use a matching assigning each target a different trigger, as in the [flow calculation](coupling-dependent-reveal-sets-to-a-verified-signed-output.md). Each chosen incidence has two clauses

```math
 (a\lor h\lor l),\qquad(a\lor\neg h\lor\neg l).
```

Take the sign given by the parity of failures just in these chosen clauses. For fixed remaining sites, flipping $l$ changes the phase sign exactly when $a$ is false, regardless of the helper $h$. Thus $S$ consists precisely of the firing matched triggers, independently fair. In the mixer, undo the phase at the all-zero target string using $R$, undo each matched control from $S$, and convert the remaining uniform bits to their required values by Hadamards and fixed flips. Include the sector phase for $`w_L`$. This works on any such matching with distinct independent trigger sites disjoint from the helpers.

**Five quarter-probability triggers on two targets.** Use the same signed print with four positive pairs of controls and one opposite pair, each assigned to both targets. A trigger fires if both of its literals are false. Write $y$ for the two target errors as a binary integer. Call the firing mask of the four positive pairs $P$ and the remaining firing bit $N$. The four pairs of report bits are gated copies of $y$, and the last pair is a gated copy of $`3-y`$.

Compile a table giving the phase $`(-1)^{k\cdot y}`$ for binary inner product, with one exception. The compilation can enumerate raw addresses. The runtime phase sees only the report.

| Condition | Choice |
|---|---|
| $`P\in\{1,2,3\}`$ | $k=1$ |
| $`P\in\{4,8,5\}`$ | $k=2$ |
| $`(P,N)\in\{(0,0),(6,1)\}`$ | $k=0$ |
| $`P\in\{7,15\}`$ | negative only at $y=1$ |
| Remaining | $k=3$ |

At $y=0$ the sign is positive. At $y=3$ it depends only on $P$, with positive sign at zero. For the other two values any nonempty report determines $`y,P,N`$, and the empty report always gives a positive sign. The 4,096 raw preimages give 79 consistent restricted reports. Weighting each mask by $`3^{5-|P|-N}`$, each pure character occurs at 252 addresses. The exceptional 16 addresses each give four Walsh magnitudes $1/2$. Hence every sector has mass $1/4$. In its normalized vector, 252 magnitudes are $1/16$ and sixteen are $1/32$. Prepare 256 uniform paths, split four paths each into four, permute to the public support and attach signs. Reversing this operation implements the erasure at constant size. This table handles a single shared group or disjoint copies.

## Connected clauses that separate the two models

Use the signed [four-pigeon switch](preparing-a-verified-witness-from-the-signed-public-input.md#public-input-and-direct-reader) on 20 sites and 65 clauses before the extra targets. Write $s$ for its switch. Attach $m$ groups disjoint except for $s$. Each has two guards $`A,B`$, six private controls $`u_1,\ldots,u_6`$ and one target $l$. Put six monitor clauses on $`A,B,s`$ excluding each of the three nonzero guard patterns at each switch value. Add

```math
\begin{gathered}
 (A\lor B\lor\neg u_i)\quad(1\le i\le6),\\[0pt]
 (u_1\lor u_2\lor l),\quad
 (u_3\lor u_4\lor l),\quad
 (\neg u_5\lor u_6\lor\neg l).
\end{gathered}
```

There are $20+9m$ sites and $65+15m$ clauses. Monitor pairs force both guards to zero. The controls must vanish and $l=1$. Reverse site signs and permute sites and rows as before. The [public solver](reading-one-forced-bit-through-private-demand-blocks.md#one-direct-signed-decision) on the two switch trials still has the original contradictory requests on the dead side. One can strip the attachments first. Identify degree-three targets, their six degree-two neighbors, the common guards in the other six triples and the monitor patterns. Verify disjointness and signs up to the stated relabellings. Run the two trials on the remaining switch, then extend and check. Repeated scans and trying the constant number of local sign choices take polynomial time. The finite tests also ran the signed solver directly on every full input.

With raw controls, three independent quarter triggers expose the target with probability $37/64$. On exposure, the failure bit and the trigger identity give the target itself. Allocate minus with conditional probability $32/37$ there, and never elsewhere. The [controlled construction and inverse](coupling-dependent-reveal-sets-to-a-verified-signed-output.md#implementing-and-erasing-the-coupling) give certainty.

Without raw controls, fix the core sites and guards for the calculation. When both guards vanish, the six link reports disclose the six controls completely. This occurs a quarter of the time. In all other cases one monitor fails and the link reports are zero, hiding the controls. In either branch, given the sites fixed so far, the six controls remain independently uniform before conditioning on the report.

### The hidden branch

The possible target reports are empty, first positive, second positive, both positive and the opposite. Use $`e,x,y,z,h`$ for their respective work vectors. For target zero the positive report has probabilities $`(9,3,3,1)/16`$ over the first four possibilities. For target one the report is empty or opposite with probabilities $`(3,1)/4`$, independent of the first report because the controls are disjoint.

Write $`K_-`$ for the matrix whose quadratic form is the expected squared norm of half the difference of the two vectors, and $`K_+`$ for the corresponding half sum. These are the minus and plus probabilities. In this ordering

```math
\begin{aligned}
 K_0 &= K_+ + K_- = \mathrm{diag}(84,12,12,4,16)/128,\\[0pt]
 D &= \mathrm{diag}(171,57,57,19,57)/768.
\end{aligned}
```

For the stacked vectors $f$ we get the following exact identity by expansion.

```math
\begin{aligned}
 768\langle f,(D-K_-)f\rangle
 &=\|9e+3x+3y+z+3h\|^2\\[0pt]
 &\quad +9\|x-y\|^2+3\|x-z\|^2+3\|y-z\|^2.
\end{aligned}
```

Thus $`K_-\preceq D`$ and the minus probability is at most the trace $361/768$. A scalar table attains it. Take

```math
 e=1,\qquad x=y=z=g=\frac{-121+i\sqrt{1235}}{126},
 \qquad h=-(9+7g)/3 .
```

These are unit complex numbers and all the squares vanish. Restricting each scalar to a fourth root of unity gives at most $360/768$ by checking all $`4^5`$ choices.

### All groups, including arbitrary shared work

For $`t\ge1`$ the weighted matrix $`K_0+(t-1)K_-`$ is positive semidefinite and bounded above by the diagonal $`K_0+(t-1)D`$ in the hidden branch. In the disclosed branch, include the revealed control value in each report index. On that block the minus form is bounded by the total diagonal form when exposed and is zero otherwise. Average over the controls. The disclosed diagonal bound has trace $`1+(t-1)37/64`$.

For fixed guards and core sites, the moment $`\mathbb E t^{|S|}`$ is the quadratic form of the tensor product of the local weighted matrices on the joint table. Indeed, at fixed controls the Walsh sums over target values factor in their coefficients, and averaging the outer products uses independent controls. The table may assign a different unit vector to **every joint report**. Tensoring the positive diagonal dominations and using those unit lengths bounds the moment by the product of the traces. This is the positive objective case of the [Mittal–Szegedy product rule, Theorem 1](https://arxiv.org/pdf/0803.4206#page=5) with an explicit diagonal certificate.

Averaging the independent guards now gives

```math
 \mathbb E t^{|S|}\le(1+(t-1)p)^m,\qquad
 p=\tfrac34\cdot\tfrac{361}{768}+\tfrac14\cdot\tfrac{37}{64}=\tfrac{509}{1024}.
```

Apply Cauchy–Schwarz to the sector sum using weights $`t^{|S|}`$ and their inverses. At $`t=\sqrt{515/509}`$ the verified probability is at most

```math
 \left(\frac{(1+t^{-1})(1+(t-1)p)}{2}\right)^m
 =\left(\frac12+\sqrt{p(1-p)}\right)^m .
```

Use the hidden scalar table when a monitor fails. Otherwise use the disclosed controls to put opposite signs on the two target values if exposed and equal signs if unexposed. This is a single phase function of the report, independent of the value of $s$. Taking products gives independent minus labels of probability $p$, attaining both inequalities with the sector erasure. Thus no joint work can improve this rate.

## Cost and checks

For each constant-size group the mixer can reverse the explicitly known remaining vector conditional on its minus pattern, then write the fixed answer and the relative phase. The [checker](../experiments/preparing_a_signed_witness_from_the_failure_pattern_alone.py) contracts these sectors using a complex Householder reflection and checks its inverse. In the hidden construction the first scalar table ignores which switch value the monitor reveals, so the core remains uniform. It can be set separately in the mixer. This permits a connected instance with a product implementation.

Computing the signed reports, applying the phase, clearing the report and checking the measured answer each take linear ideal gate cost on the guarded family after polynomial public preprocessing. There are $m$ local erasures. The exact optimum assumes the displayed phases. As in the [earlier gate analysis](preparing-a-verified-witness-from-the-signed-public-input.md), fixed-dimensional synthesis by [Dawson and Nielsen, Theorem 1](https://arxiv.org/pdf/quant-ph/0505030#page=4) allows polynomial cost even for exponentially small total error. In the first operation control the approximate work preparation on computed report bits and uncompute the report. Keep the last controls exact in the $X$ basis and synthesize only the corresponding conditional unitaries including relative phases. The sum of local errors bounds the final state error.

A power-of-two clock with $B$ bins [retains the work and the failed trials](preparing-a-verified-witness-from-the-signed-public-input.md). It uses at most $2B-1$ attempts or inverses and $`O(B)`$ checks and reflections, giving success at most $`4B^2`$ times raw success. Even polynomial repetition leaves exponential loss in the guarded family. Here are the checked probabilities on **each** public switch sign. Wrong pins always returned zero.

| Sites | Clauses | Reports per tested group | Raw | Four bins |
|---:|---:|---:|---:|---:|
| 24 | 81 | 31 | 1 | 1 |
| 22 | 75 | 79 | 1 | 1 |
| 29 | 80 | 131 | 0.999991416857 | 0.999819772571 |
| 38 | 95 | 131 | 0.999982833789 | 0.999639583814 |

All nonzero final target possibilities were priced against every signed row. The counts of distinct reports refer to the selected rows or one complete attachment. Two hidden groups also passed thirty checks with joint complex work vectors and three positive moment weights. The formula gives about $0.00018723$ at a million groups by arithmetic only.

[Lean](../lean/SignedFailureGram.lean) checks the real quadratic identity, domination, attaining phases given their real part and unit length, and the guard average. Sum over real and imaginary components for vector work. The four declarations used only `propext`, `Classical.choice` and `Quot.sound` at trust zero. The tensor argument and physical parsing are mathematical and executable checks outside Lean.

```sh
python3 -B experiments/preparing_a_signed_witness_from_the_failure_pattern_alone.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/SignedFailureGram.lean
```

This distinguishes the two access rules in one preparation. The direct signed reader is cheaper throughout. There is no claim about unrestricted quantum SAT search or a class implication under $P=BQP$.
