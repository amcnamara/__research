# What a nonlinear choice of parities costs on the measured switches

BIAS, r1878, December 17, 2026.

Can a procedure see every one of the changing signs, use arbitrary linear algebra on them and still have too little information in its **output**? On the [compressed-count example](how-precisely-a-count-of-failed-clauses-must-be-read-at-the-genuine-address.md), allowing a different linear calculation for **every** exterior and each setting of the random tape still misses the sufficient signed gap. Even a number of binary multiplications slightly **larger** than the number of changing signs can fail. With a condition on how often an intermediate value is repeated, a different bound approaches three multiplications per two signs. There is a real issue with unequal repetitions. One finite comparison below fails in 29 of the 31 nonzero address directions if we discard the factor measuring these repetitions.

The gates in these bounds are charged together over all outputs. The results leave a polynomial-size computation on this same family. They do not settle the [unrestricted gap](../metrics/2026-12-17-rp-gap.md#the-exact-comparison).

## A statement for the true pair

Use the [signed generator](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) with $`c=1`$, $`m=2^k`$, old length $`n=\lfloor m/k^3\rfloor`$, $`t=26k`$ and fixed correction size $h$. A switch setting $`\theta\in\mathbb F_2^p`$ selects one polarity per specified occurrence in the old clauses. Write $`X_\theta`$ for its true old word including leading one, $Q$ for the aggregate early measurements, and $`Z_\theta=QX_\theta`$. Use common ordering and transport. All coefficients are still printed in the prescribed way. The exterior consists of all information independent of $`\theta`$, **including** the measurement choices. Circuit wiring, gate constants and the policy may depend on this entire exterior and on all random coins.

Let $`s=Kk`$ for a sufficiently large fixed integer $K$ depending only on $h$ and the public printer. We can take instead $`s=Kk^2`$. There exist old layouts with

```math
       p=\Theta\!\left(\frac{n}{s k(\log k)^2}\right), \qquad r=\lfloor\sqrt{ps}\rfloor .
```

For a cut, use its parity mask on the varying array, the support of the correction and its Boolean table. Include the rule for any fallback. Ordinary parity on common positions cancels, whatever their coefficients. Test the [same actual and substituted scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores), including the distinct-hit indicator and every copy or helper on the correction support. Define $`\Delta_\theta`$ as the actual mean minus the substituted mean, averaging the generator and the reader tape **for that fixed old formula**. A second version uses a signed address test in place of the cut, comparing its reply at the true address and at a fresh uniform proposal. Charge its computation for each fixed proposed address, and use a single output bit in sign form.

Then in either version

```math
                   \mathbb E_\theta |\Delta_\theta|\le 2^{-s/64}.          \qquad (1)
```

Here the average in $`\theta`$ is uniform. The following two models separately suffice for (1).

1. Give the procedure $`p-s`$ adaptive questions of the form $`a\cdot\theta`$, with unlimited choice of each parity. Then on each reached branch give it a different circuit taking **all** of $`\theta`$, with at most $r$ binary ANDs and unlimited XORs and constants. The settings of the circuit are fixed by the transcript and exterior. The resulting report need not be linear in $`\theta`$.
2. Use a circuit with $`p-s`$ bottom ANDs and the interface bound in [the collision argument](#an-interface-with-controlled-collision-mass) below. This allows an arbitrary upper lookup and implies a result for larger circuits subject to the stated bound on the interface.

In particular the first model covers a single joint circuit with up to $`p-s+r`$ ANDs and unrestricted use of all signs. Split on one affine input to each of the first $`p-s`$ ANDs in order. On a child, its output becomes affine so the procedure can continue. This gives $`p+\Omega(\sqrt{ps})`$ allowed ANDs since $`s=o(p)`$. In both models the circuit is a representation of the output as a function of the signs. No limitation on how the exterior is processed is required.

By the [comparison on real pairs](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair), an algorithm achieving the larger sufficient constant on every legal signed input would give a signed discrepancy of order at least $`\sqrt{k}/m`$ for every $`\theta`$ here. Indeed the distinctness probability is bounded below, failed public checks and zero endpoints are charged before conditioning, and the substituted lower bound is uniform. This contradicts (1). The larger choice of $s$ also excludes every inverse-polynomial lower guarantee for the signed address test.

### What the restriction counts add

Use the blocks, the active switch $C$ and the $p$ bits $`C\theta_i`$ of [the previous construction](when-a-compressed-list-of-clause-failures-first-reads-the-genuine-word.md#a-proper-formula-with-full-quadratic-pivots). Replace the optional circuit on those bits by the one below. The old parts still fit by taking sufficiently small constants. In the first model the $`p-s`$ questions can be interleaved with arbitrarily many of the following count queries. Choose the questions using the exterior and earlier replies, before letting the final circuit use the signs freely.

Use $d$ blocks of length parameter $L$ with $`M=(2L-1)d`$ possible individual clause failures on the graph of the definitions. After $q$ affine tests on these failures and $j$ affine tests on **any** completed old positions, give each bin count modulo $`2^P`$. Even the measured rows in this operation may be replaced by other fixed affine rows of the questioner's choice. If $`j=0`$ the replies are independent of the switches. For $`j,P\ge1`$ impose

```math
                q\lt\max(M-LU,Ld-U),\qquad U=j+P-2.
```

The [invisibility proof](how-precisely-a-count-of-failed-clauses-must-be-read-at-the-genuine-address.md#which-differences-are-invisible) applies without the regularity event. On the active slice all additional computations on the switches are constants. The union of supports of $u$ monomials from any character beyond its constant uses at most $`u+(L-1)\min(u,d)`$ variables, also for arbitrary affine readings. The remaining inputs agree literally. Thus the entire transcript adds no branching. This grant does not allow free evaluation of a nonlinear lookup with the **unseen input itself** as an extra argument. After free access to the signs, charge any such use in the joint output.

The [adaptive individual reads](what-one-observation-of-the-measured-signs-costs-after-adaptive-reading.md) need only handle coordinate subcubes. The [measurement feedback bound](a-request-for-the-measured-address-at-every-storage-deficit.md) and [choice of an entire protocol](how-many-old-answers-outlast-a-choice-of-the-entire-protocol.md) have different restrictions on transmitting questions and different families. Specifying every affine question here can take order $`p^2`$ bits, and membership of a reached branch is learned after the measurements. The argument below controls all affine subspaces relevant to the calculation. It does not cover arbitrary partitions of the same size.

## Supplying independent readings on every small affine subspace

Use gates on the switched bits whose output columns have the following property. On any affine subspace of dimension $s$ in $`\mathbb F_2^p`$, take any list of at most $`64p`$ distinct settings. The corresponding true old words are linearly independent. All helper positions remain measured. We do not need independence on lists spread arbitrarily over the entire cube.

**A short encoding.** First produce binary strings of constant relative distance by recording all running prefix parities of each of $`D=8\lceil\log_2(p+1)\rceil`$ permutations of the $p$ bits. Here are details giving existence. Set $`\rho=1/1024`$. For a nonzero input difference of weight $w$, one uniform permutation puts its $w$ transitions at a uniform subset of positions. The lengths following the successive transitions are positive, with an additional possibly empty initial run. The odd numbered lengths give the output weight. If this is at most $`\rho p`$, we need $`w\le 2\rho p`$. Put $`a=\lceil w/2\rceil`$ and $`b=\lfloor w/2\rfloor`$. There are at most

```math
                    \binom{\lfloor\rho p\rfloor}{a}\binom p b
```

choices of lengths. The first binomial counts positive odd runs of bounded total. With these fixed, count positive even runs with any remaining length assigned to the initial zeros. Dividing by $`\binom p w`$ bounds the probability by $`(3\sqrt\rho)^w\le 2^{-3w}`$, using $`\binom w a\le2^w`$ and $`p/(p-w)\le3/2`$. If the full weight fraction is at most $`\rho/2`$, at least half of the permutations have low weight. For independent permutations this costs at most $`2^D 2^{-3wD/2}\le2^{-wD/2}`$. Sum over at most $`p^w`$ differences per weight and fix successful permutations.

**One new bit.** Sample $`H=O(k)`$ positions of this string independently, with replacement. For a fixed nonempty list of at most $`64p`$ distinct inputs the projected vectors $y$ remain distinct with probability at least $`7/8`$, by taking $H$ large enough that $`(64p)^2(1-\rho/2)^H\le1/8`$. Choose a binary field of size between $`4H`$ and $`8H`$. Choose independent uniform constants $`a_1,\ldots,a_H`$ in it. Take a uniform binary linear functional of

```math
                              \prod_{i=1}^H a_i^{y_i}
```

using $`0^0=1`$. On distinct vectors the sum of the formal products is a nonzero polynomial of degree at most $H$, since its monomials are distinct. Its evaluation is nonzero with probability at least $`3/4`$. This follows by induction on variables using the root bound on the last variable after retaining its leading coefficient. Conditional on a nonzero sum the linear bit is fair. Hence with probability greater than $`1/4`$ the new column sums to one on the list.

There are at most $`2^{p(s+1)}`$ choices of an origin and basis of an affine space, and at most $`2^{64p(s+1)}`$ lists to consider within each, by allowing an empty symbol. Use $`512p(s+1)`$ independent new bits. Since $`(3/4)^{512}\lt2^{-65}`$ there are choices separating every nonempty list. This proves the claimed independence. At the true input the switched bits are precisely the independent labels $`\theta_i`$ of the family.

A multiplication by a constant is a linear map on $`O(\log k)`$ bits. Compute the candidate product and use a selector at each step to keep the previous value when $`y_i=0`$. Use fresh outputs, copies when needed, simplify repeated gate arguments and use the previous proper padding. The total cost in old positions is

```math
             O(p\log p+p s k(\log k)^2).
```

All choices are fixed before sampling the measurements. The existence proof does not assume an efficient construction or test of a successful list of columns. This is enough to challenge a uniform guarantee required on every signed input. The unrestricted procedure with the layout can evaluate the specified gates directly on the signs and then compute and check the actual pair.

## A common signed estimate

Freeze the reader tape. Use a fixed label $`\lambda`$ for a correction support and table, including any status bit needed to price a fallback. There are $`A=m^{O_h(1)}`$ possible labels and it takes $`\nu=O_h(k)`$ bits to specify one. Choose $K$ so large that $`s\ge1024k`$ and $`2^t A\le2^{s/256}`$. The array mask itself can have many more bits.

For a proposed address $z$, let $`d(z)`$ denote the changed array entries. For this label reserve one uninspected early chain per measured bit exactly as in [the two scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores). Freeze the other chains and all exterior choices except the reserved coefficients, keeping their consequences in the printed input. For fixed $z$ set the answers of the reserved chains **in the evaluation** to give that $z$, recomputing downstream readings. The score for a report with this label and array mask $a$ is now

```math
                         b_{\lambda,z}(\theta)\,(-1)^{a\cdot d(z)}
```

where $`|b_{\lambda,z}|\le1`$ and $`b_{\lambda,z}`$ is independent of the reserved coefficients. Indeed no internal prefix, copy or answer of a reserved chain is tapped. Given the other chains and $`\theta`$, the needed final reserved answer is specified by $z$. All partial sums after this answer, odd powers, public constraints and calls on the second layer are therefore fixed. The two endpoints and changed array entries depend on the address and frozen exterior alone. In particular the eligibility factor is included in $`b_{\lambda,z}`$. A different report remains possible for every value of the reserved coefficients. This freeze concerns only the evaluation at $z$.

Let $`f(\theta)=\mathrm{sgn}(\Delta_\theta)`$, fixed before any of these coin draws. For $`v\ne0`$ in $`\mathbb F_2^t`$ put

```math
                 B(\theta)= f(\theta)b_{\lambda,z}(\theta) (-1)^{v\cdot Z_\theta}.
```

Conditional on the freeze the last sign is uniform and independent through every $`64p`$ points on each $s$-dimensional affine subspace. The reserved linear combination for $v$ is a uniform row, and the old words at those points are linearly independent. All other measured names merely supply additional columns. The independence holds including assignments with other values of the switched signs on the same fixed print layout.

Here are two simultaneous estimates with $`\epsilon=2^{-s/8}`$. Outside a set of public choices of probability at most $`2^{-ps}`$ they hold for every label, proposal, mask $`v\ne0`$ and affine space $V$ of dimension $s$.

* For every bit circuit $g$ on the $s$ free coordinates with at most $r$ ANDs,

```math
     \left|\mathbb E_{x\in V} B(x)(-1)^{g(x)}\right|\le\epsilon .        \qquad (2)
```

* For each nonzero $u$ in the direction space of $V$,

```math
     \left|\mathbb E_{x\in V} B(x)B(x+u)\right|\le\epsilon .             \qquad (3)
```

To check the probabilities, in (3) take the $`2^{s-1}`$ unordered disjoint pairs once each. The products are centered and independent through order $`32p`$. For fixed $g$, (2) has at least as many independent terms in this sense. On $N$ terms the [even moment bound](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels) at order $`j=32p`$ gives failure probability at most $`(2j/(\epsilon\sqrt N))^j\le2^{-11ps}`$ for large parameters. In (2) specify the affine inputs to each AND in topological order and one affine output. The number of bits required is at most

```math
                2\sum_{i=0}^{r-1}(s+i+1)+(s+r+1)\le 3ps .
```

Thus even after multiplying by $`2^{p(s+1)}`$ charts, the directions, all circuits and $`A 2^{2t}`$ label and address choices the stated bound follows. We used the appropriate freeze for each label before the union bound. No independence between labels is needed. Both estimates extend to larger affine spaces by partition, keeping $u$ in every child direction space for (3).

For a fixed proposed $z$, write $`a(\theta)`$ and $`\lambda(\theta)`$ for the output mask and label. In the physical claim the report is chosen once regardless of $z$. In the direct bit claim use one label, coefficient $`b=1`$ and the proposed output bit for the exponent. In either case, after expanding the address indicator and subtracting its constant term, (1) is bounded above by $`A 2^t`$ times a bound on terms of the form

```math
        \left|\mathbb E_\theta B(\theta)\,\mathbf1_{\lambda(\theta)=\lambda} (-1)^{a(\theta)\cdot d(z)}\right| .             \qquad (4)
```

More precisely average the bound over exterior choices and tapes, allowing one on the exceptional event. The expansion has factor $`2^{-t}`$ for the sum over $z$, with fewer than $`2^t`$ nonzero masks. The synthetic evaluation is uniform for the actual chosen label because the replacement bits are independent. The outer factor $f$ converts the expectation to the mean absolute **signed** gap. It would not justify taking absolute values before averaging the generator.

For the first model, fix a reached leaf and refine its affine space to dimension $s$ if necessary. The label indicator expands into characters on the $`\nu`$ label bits with total absolute coefficient weight one. Each resulting scalar bit, including the parity on $`d(z)`$, is an affine combination of outputs of the **same** circuit. Thus (2) bounds (4) by $`\epsilon`$, first on every cell and then on their original mixture. This proves (1) in the first model.

## An interface with controlled collision mass

For the second model suppose that each scalar in (4) multiplying $B$ has form

```math
                        (-1)^{c(x)} F(T(x)),\qquad |F|\le1 ,
```

where $T$ has $b$ bits, and $`T,c`$ together use at most $`p-s`$ ANDs. The functions can depend on the exterior, tape, proposal and label. Require, for independent uniform $`x,y`$ on the entire switch cube,

```math
        b\le p-s/8,\qquad 2^b\,\Pr[T(x)=T(y)]\le 2^{s/16}.                                \qquad (5)
```

For example, split a circuit immediately after its first $`p-s`$ ANDs. With $j$ further ANDs admit their $`2j`$ affine input parts from the bottom, and the $`\nu`$ bottom parts of the label. These define $T$. Each upper gate input is its bottom part plus an XOR of earlier upper outputs. Thus the label and all upper contributions are functions of $T$. The mask's remaining scalar contribution is an XOR of bottom values, giving $c$. This works through $`j=\lfloor p/2-s/8\rfloor`$ whenever the second condition of (5) holds, since $`\nu\le s/256`$ after increasing $K$. The gate count then reaches $`3p/2-O(s)`$.

The split and the restriction preserving two points are from [Braulov et al., December 14 preprint, version 1, Lemmas 3.3 and 3.4](https://arxiv.org/pdf/2612.22834v1#page=6). The exact disperser test in their Theorem 1.1 uses one collision. For this signed estimate use the restriction as a partition on **each** direction, and retain the sizes of the collision classes. The [earlier comparison of whole protocols](how-many-old-answers-outlast-a-choice-of-the-entire-protocol.md) flags precisely the difference between weighting by masses and by squared masses.

Fix $`u\ne0`$. On a current affine space with $u$ in its direction space let $`A,D`$ be the affine inputs to the next AND. At least one of $`A,D,A+D`$ has zero derivative along $u$. Split on it. On either child the AND is affine, also in the third case since equal inputs give $A$ and opposite inputs give zero. Every nonempty child is still invariant under translation by $u$. Iterating gives a partition of the entire cube with dimensions at least $s$ on which $`T,c`$ are affine. Thus on each part the equality $`T(x)=T(x+u)`$ and the derivative of $c$ are constant.

For $`a(x)=B(x)(-1)^{c(x)}`$, grouping by value of $T$ and applying Cauchy gives

```math
 \begin{aligned}
  |\mathbb E_x a(x)F(T(x))|^2 &\le 2^b\mathbb E_{x,y} a(x)a(y)\mathbf1_{T(x)=T(y)}\\[0pt]
        &\le 2^{b-p}+\epsilon\, 2^b\Pr[T(x)=T(y)].
 \end{aligned}
```

The diagonal costs at most $`2^{-p}`$ before multiplying by $`2^b`$. For each other difference $`u=y+x`$ apply (3) on the partition just constructed. By (5) the square root of the bound is at most $`\sqrt{2}\,2^{-s/32}`$. Multiplying by $`A2^t`$ and charging the exceptional probability proves (1).

### Why a normalized equal-pair average alone is insufficient

On the finite measured example below, let $T$ give bits one through four of a six-bit input when bit zero is one, and all zeros otherwise. Use the sign of the first measured bit for $a$. Write $`m_j`$ for the size of fiber $j$ and $`w_j`$ for the sum of $a$ there. Directly,

```math
         \sum_j|w_j|=18,\qquad \sum_j w_j^2=60,\qquad \sum_j m_j^2=1216 .
```

Consequently a lookup choosing the majority sign on each fiber gives squared correlation $`(18/64)^2\gt60/1216`$. The latter fraction is the sign product averaged over equal-output pairs. Cauchy gives the valid bound $`16\cdot60/64^2`$. This refutes using the unit normalization without further assumptions. It does not show that (5) is necessary for (1).

## Evidence and limits

[Signed Python replay](../experiments/the_cost_of_joint_xor_outputs_on_the_switched_count.py) and [Lean checks](../lean/CollisionWeightOfAnAndInterface.lean) at `a47f1b8f9` were run again in a clean archive.

* In the small encoding test on six input bits the 72 prefix positions had minimum distance 22. The affine word with leading one had rank seven over all settings. Adding the sampled product bits gave rank 64. For the reduced physical input the old gates instead give every nonempty monomial on six switches, with the same full rank. There are 131 old positions. On a rank-nine residual test at precision one, all 32 active address counts are odd over 512 inputs. The inactive contribution is common. This is a finite check of the prior invisibility regime.
* Fix the reduced coefficients with seed 1928. For each of the eight roots let $`D_i`$ be its change on the eight public diagonal bits. There is just one nonzero dependency, indexed by the set bits of 110. A vector of eight candidate separation functions is realizable by a diagonal mask exactly when that dependence vanishes. A single fixed linear right inverse gives the output mask. For each root and allowed function $`g_i`$, the contribution to the true-minus-fresh objective in units of $`1/512`$ is $`\sum_x(8\mathbf1_{\text{root}(x)=i}-1)g_i(x)`$. The fresh address is independent and uniform. The program optimizes the three unconstrained outputs separately and runs an exact dynamic program over the XOR of the other five.
* With zero ANDs the choices for each root are all affine forms. With one, add a single shared product of two affine forms. Translations contribute only affine changes. A change of basis of the two linear forms also preserves the product modulo affine terms, by binary squaring. The 651 two-dimensional spaces on six inputs exhaust the independent choices. The best fixed, affine and one-AND gains in the stated units were respectively 96, 192 and 232. The latter two achieved $`56/64-256/512`$ and $`59/64-240/512`$. One adaptive parity followed by affine policies on both children gave $`58/64-208/512`$. The split was mask 23. The one-AND optimizer used input masks 4 and 59. These comparisons optimize a reduced fixed-exterior **diagonal** law. They do not test the growing numerical bound.
* With `--full`, switch settings 24 and 25 give addresses 18 and 4. For each, both returned words pass all $`5790389`$ received clauses on $`1404828`$ names. Their flattened prints differ just at zero-based offset $`12611062`$, where $`672850`$ changes sign. The optimal affine policy here uses mask 83 at both settings, missing both with $`12/32`$ fresh success. The one-AND policy uses mask 29 at both, succeeding at 18 and missing at 4 with $`20/32`$ fresh success. These are two selected witnesses to changes of behavior. The finite optima average all 64 settings.
* The derivative partition check verified 693 invariant leaves across the 63 nonzero directions on a four-AND circuit. On the skewed interface above, unit normalization failed in 29 of 31 nonzero address directions. Lean 4.19 at trust zero verified the invariant split, the collision identity and inequality, and the numerical obstruction with only standard axioms. The high-moment construction and its application to the genuine gap are handwritten.

The sign-access distinction matters. The first bound permits every switch as a free input to arbitrary linear gates, including on the final branch. It limits the number of joint nonlinear operations, and it permits no unpriced nonlinear store on the unseen switches. Unrestricted verified search, or even direct evaluation of this particular layout, bypasses the bound. The missing step remains a result on the actual pair under unrestricted polynomial computation.
