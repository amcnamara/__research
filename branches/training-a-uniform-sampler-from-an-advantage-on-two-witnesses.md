# Training a uniform sampler from an advantage on two witnesses

December 15, 2026. Working argument for `training-a-uniform-witness-search-from-a-pair-pruner`, family 947.

**Hypothesis.** One uniform classical randomized polynomial-time algorithm sees a Boolean circuit on ordered bits. On every circuit of sufficiently large description length $L$ with exactly two satisfying inputs it keeps just one with probability at least $`1/2+L^{-a}`$ for some fixed $`a\gt0`$. It may compute an arbitrary retention bit on a supplied word with its coins fixed. The same coins are used for both evaluations. There is no condition on the choices at any other population. The polynomial clock applies on all inputs.

**Consequence.** There is a single randomized algorithm taking an arbitrary Boolean sampling circuit $F$ on $n$ bits, a string $y$ and an accuracy parameter $`1/\epsilon`$ in unary. It runs in polynomial time in these input sizes and verifies each output, allowing failure. For uniform $`X\in\{0,1\}^n`$ and $`Y=F(X)`$ it achieves

```math
 d_{\rm TV}\big((Y,D(F,Y,\epsilon)),(Y,X)\big)\le\epsilon .
 \qquad (1)
```

The guarantee is for **every supplied circuit**, averaged over that circuit's own output and the algorithm's randomness. Its running time includes training. No advice, empty-instance sampler, witness count or precomputed examples are supplied. In particular the [Statistical Difference problem](https://web.cs.ucla.edu/~sahai/work/web/2003%20Publications/J.ACM2003.pdf#page=13) has a uniform randomized polynomial-time decision algorithm under the hypothesis, so $`\mathrm{SZK}=\mathrm{BPP}`$ in the corresponding promise convention.

The hypothesis is open. A particular satisfiable output could be extremely rare. Equation (1) gives no worst-case search on those outputs. The [two-word nonuniform consequence](how-well-can-an-arbitrary-filter-separate-two-witnesses.md) continues to hold, with its different guarantee.

## Why train on a miss?

[Ben Daniel v1, Section 2 and Proposition 3.11](https://arxiv.org/pdf/2609.29302v1#page=10) and the [uniform-pair comparison](how-well-can-an-arbitrary-filter-separate-two-witnesses.md#a-direct-pair-argument) use comparisons of regional scores. Applying finite minimax to a family of such comparisons can cost advice. Searches for universal extrapolation, distributional inversion, uniform pruning and the auxiliary-input version led to [Chakraborty, Hulett, Khurana and Tomer v1, Definition 4 and Theorem 5](https://arxiv.org/pdf/2602.17651v1#page=15), crediting Impagliazzo and Luby. Their formulation there allows nonuniform machines and infinitely many lengths. Use the joint distribution in that definition as the test here. We give the conversion directly, including the sampler as input.

A generated training record can include the true seed. If it lies alone in a hash bucket, guessing one fresh parity correctly leaves one witness and guessing incorrectly leaves none. But a caller who sees only $y$ generally cannot tell how many seeds map to it. A narrow bucket may be hard to hit and a wide one may contain many incompatible labels. We use **all** binary hash widths up to a polynomial limit. Each training record stops at a width where the current procedure failed. The probability that the bucket there is ambiguous is small in absolute terms. Whenever training is still needed it is also small relative to the mass of failures.

## A weak rule needing only examples

For now assume we can sample a law on pairs $`(C,x)`$ of a circuit and a designated satisfying word. The law can depend on progress so far. Except on a fraction $\tau$ of samples the designated word is the unique witness. All lengths and arities are padded. The prediction problem will supply a fresh $C$ from this law and withhold $x$.

Let $N$ be a common polynomial size parameter chosen below, $`d_0=\lceil\log_2 N\rceil^2`$. Use the $`d_0`$ tag coordinates and all pair sums over the binary field. Each form selects one of two source slots with one shared register for that pair. Pad the number of replacement steps to a power of two $S$ between the number of slots and twice that number. Every slot has the same source format. The entire circuit has fixed length bounded by a polynomial in $N$, so take a dyadic inverse polynomial $\gamma$ at most the guaranteed advantage. Use $N$ large enough that $`1/(2(2^{d_0}-1))\le\gamma/8`$. Set

```math
 \rho=\gamma/(2S),\qquad \tau\le\rho/64.
```

At any ordinary slot draw $`(C,x)`$ and an independent uniform binary mask $u$. Use the circuit

```math
 C(z)\ \wedge\ [u\cdot z=b].
```

The positive version uses $`b=u\cdot x`$, and the changed version uses the other bit. Keep the original layout, including gates in unused branches.

1. Initially every slot is positive. Fix the entire input, designated words and pruner coins. There is a designated full word per tag. The kept subset of these tags is fixed even if there are additional satisfying inputs. For a uniform distinct pair of tags, the chance of keeping exactly one of its designated words is at most $`1/2+\gamma/8`$ by the balanced cut calculation.
2. As in the [pair construction](how-well-can-an-arbitrary-filter-separate-two-witnesses.md#a-direct-pair-argument), pin every agreeing tag coordinate. Tie all differing coordinates to one differing pivot by pair sums. Change the forbidden slot for every such constraint. The two designated words remain satisfying throughout. Except with probability at most $`S\tau`$, all source draws were unique. In that case the end circuit has just those two satisfying words. Its expected regional score is at least $`1/2+\gamma-S\tau`$, averaging also over the exceptional event at score at least zero.
3. Pick a uniform step. Use a zero rule at a skipped slot. At an actual change, sample all the **other** slots, the pair and the pruner coins as above, using these same data for both trial values of the challenge. Let $`T_b(C,u)`$ be the indicator that the pruner keeps exactly one of the two designated full words. Neither word reads the changed slot. Their entire bit strings are computable from the other samples. Construct the challenge circuit using $C,u,b$ only. This calculation requires no knowledge of $x$.

Fix all rule coins after sampling. The resulting function $`B(C,u)=T_1(C,u)-T_0(C,u)`$ takes values in $`\{-1,0,1\}`$. For a true bit zero its signed value is the change from positive to changed, and for a true bit one negating it gives that change. Telescoping over steps gives

```math
 \mathbb E_{B,C,x}\mathbb E_u B(C,u)(-1)^{u\cdot x}
 \ge (\gamma-\gamma/8-S\tau)/S\ge\rho .
 \qquad (2)
```

It suffices to draw the two tags independently and abandon the rule if equal. Conditional on being distinct the first lower bound before division is at least $`(1-1/8-1/128)\gamma`$, so the resulting expectation is still at least $\rho$ for large $N$.

The coefficient is at least $`\rho/2`$ on a fraction at least $`\rho/2`$ of rules and fresh examples. Subtract at most $`\rho/64`$ for ambiguous examples. Use [Goldreich–Levin, Theorem 1 and the list procedure](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=4) with success at least half on a coefficient that large. Explicitly take a random binary matrix with $k$ columns and a row per seed bit. For each guess for the $k$ column parities, recover each seed bit from the sign of the average over nonzero column combinations of $B$ at the combination shifted by that bit's unit vector, multiplied by the guessed character. At the true guess the signed mean is the coefficient and the samples are pairwise independent. Taking $`2^k-1\ge 16n/\rho^2`$ suffices by the variance bound and a union bound. Use the least such $k$. Verify every candidate in $C$ and return the first valid one or failure.

The probability of returning the designated word on a **unique** fresh example, counted under the original law, is at least $`\rho/8`$. All of this rule's coins, including the decoding matrix, can be drawn at creation time. Its evaluation uses the saved data from the sampled records. In particular it does not rerun the process which generated those records.

## How to supply those examples uniformly

Take $`0\lt\epsilon\le1`$ and a dyadic $`\epsilon/32\le\eta\le\epsilon/16`$. Assume $`n\ge1`$ since a zero-input circuit is immediate. Each candidate algorithm $D$ is a list of deterministic rules. On a cell

```math
 C(z)=[F(z)=y]\land[Az=v]
```

it returns the first verified seed in the list, or failure. Width $j$ means $j$ independent uniform binary rows on $n$ seed bits. Row dependencies are retained. Use
```math
 d=\left\lceil\log_2\frac{256}{\eta\rho}\right\rceil,\qquad
 H=n+d,\qquad B_0=2^{2d+2}.
```

Use a fixed layout for all $`0\le j\le H`$, masking unused rows. These parameters can be chosen without circularity. Let $N$ dominate the input length, $`1/\epsilon`$ and a sufficiently large fixed constant. Size the rule's layout in advance for up to $`n+N`$ rows, with a polynomial-size fixed evaluator or direct gates for $F$. Choose $\gamma$ from that polynomial length bound, padding circuit descriptions to a common length at least $N$. Then $`d=O(\log N)\le N`$ for sufficiently large $N$. All constants depend only on the assumed algorithm, its guarantee and the encoding. Standard finite exceptions can be absorbed in the fixed minimum padding.

Fix $y$ in the support for the following analysis only, and write $`m=|F^{-1}(y)|`$. At width $j$ let

* $`s_j`$ be the ordinary chance that $D$ returns a seed, with independent uniform right side $v$,
* $`r_j`$ be the probability that it returns the **actual** planted $x$, for $x$ uniform among those $m$ seeds and $`v=Ax`$.

Counting one returned word per successful right side gives the exact identity

```math
 r_j=\frac{2^j}{m}s_j .
 \qquad (3)
```

This is the [planting identity](recovering-in-the-requested-one-hot-bucket.md) applied to this fixed decoder. In particular $`s_j\le m2^{-j}`$.

**One attempt.** Draw a uniform seed $x$ and put $`y=F(x)`$. With fresh independent matrices and right sides run $`B_0`$ ordinary trials at each positive width through $H$. Let $b$ be the highest width with a success, or zero if there is none. The calculation of $b$ depends on $y$ and independent coins only. From width $H$ down to $b$ inclusive, draw fresh matrices, using $`v=Ax`$. Return the first $`(C,x)`$ for which $D$ does not return $x$. This includes a wrong verified seed. If there is no such width, return no example.

Let $p$ be the overall probability of returning an example at the current list. We do not estimate $p$. For analysis use the safe width $`k=\lceil\log_2 m\rceil+d`$, at most $H$. At or above $k$ the probability of any ambiguity over the whole scan is at most

```math
 \sum_{j=k}^H(m-1)2^{-j}\le2^{1-d},
```

by pairwise collision probabilities. This remains valid if the scan is stopped early by pre-drawing every matrix. To return a miss below $k$ there must have been no successful ordinary probe at $k$ and a planted retrieval at $k$. Conditional on $y$ those experiments are independent. By (3) the joint probability is at most

```math
 r_k(1-s_k)^{B_0}
 \le 2^{d+1}s_k(1-s_k)^{B_0}
 \le 2^{d+1}/(B_0+1).
```

The last bound sums the first $`B_0+1`$ geometric terms. Thus the unconditional probability of emitting an ambiguous example is at most $`3\cdot2^{-d}`$ for each $y$. If $`p\ge\eta`$, conditioning on emission gives $`\tau\le3\cdot2^{-d}/\eta\le\rho/64`$, as required. No caller computes $m$ or $k$.

## Polynomial training time

The potential of a list is
```math
 V(D)=\mathbb E_Y\sum_{j=0}^H r_j .
```

Start empty. On each iteration generate an independent emitted background sample for every required source, capping the attempts per sample at $`\lceil4S/\eta\rceil`$. If a cap is exhausted, do nothing. Otherwise append one weak rule, freezing all its data and coins. When $`p\ge\eta`$, all samples are available with probability at least $`1-Se^{-4S}\ge1/2`$. Conditional on availability the samples are independent with the specified law. One may sample unused positions too so that availability does not bias the pair or step.

Every summand of the potential is monotone because existing answers have priority. Couple a fresh training attempt with the old and new lists, using the old list for selecting the example. On a selected **unique** example the old list returned no seed. If the new rule recovers the designated word it increases the retrieval indicator at that width by one. This event is a subset of the increase event for the pre-drawn planted trial at the same width. Summing over widths costs no factor of the number of widths. The fresh attempt is independent of the saved rule given the old list. In particular, with $`a_0=\rho/16`$,

```math
 \mathbb E[V(D_{\rm next})-V(D)\mid D]\ge
 a_0\,p\,{\bf1}_{p\ge\eta}\ge a_0(p-\eta).
```

Stop at a uniformly random number of iterations from $0$ to $`R-1`$, where $R$ is the next power of two at least $`(H+1)/(a_0\eta)`$. Since $`V\le H+1`$, summing the expected increments gives

```math
 \mathbb E_D p\le 2\eta .
 \qquad (4)
```

All training draws are from uniformly generated seeds. There is no oracle for sampling conditioned on an unknown output. Later iterations can evaluate the list in time linear in its length times a fixed polynomial. Earlier lists need not be embedded inside the pruner circuit or executed anew to reconstruct their own training sets.

## Sampling at deployment

For the supplied $y$ compute a fresh $b$ using the final list's ordinary probes. The probability of a planted miss at that width, averaged over the final list, $Y$ and these probes, is at most $`2\eta`$. Indeed its pre-drawn trial, if missed, ensures an example somewhere in the scan. This proves $`\mathbb E(1-r_b)\le2\eta`$ by (4).

Set $`Q=\lceil 2B_0/\eta\rceil`$. For every fixed list and supported $y$,

```math
 \Pr[2^b/m\gt Q]\le\sum_{2^j\gt Qm}B_0m2^{-j}
 \le2B_0/Q\le\eta .
```

The default zero is harmless. Outside this event and $`r_b\lt1/2`$, whose probability is at most $`4\eta`$, equation (3) gives $`s_b\ge1/(2Q)`$. Try up to $`\lceil 2Q/\eta\rceil`$ more independent ordinary cells at width $b$ and return the first verified seed. On the good event the timeout probability is at most $`e^{-1/\eta}\le\eta`$.

The ordinary output conditional on a hit has exactly the law of the planted seed conditional on its successful retrieval. For each particular seed $x$, both subprobability masses are proportional to $`\Pr_A[D(F,y,A,Ax)=x]`$, with constants $`2^{-b}`$ and $`1/m`$. Conditioning the first hit on beating the cap preserves that output law. Removing the retrieval condition changes the seed distribution by at most $`1-r_b`$. Charging the two exceptional events, timeout and this last distance gives at most $`8\eta\le\epsilon`$. This proves (1).

## Two other sufficient hypotheses

The learning step uses the pair only for (2). The same conclusion follows from either of the following uniform promises. They use the original input arity $w$ and description length $L$ of the circuit given to the pruner.

* **Unrestricted filter.** For any fixed positive rational $\alpha$ and fixed $`\delta\gt0`$, require singleton probability at least
$`(1+\delta)/(\alpha\ln L)`$
on every circuit with between one and $`L^\alpha`$ witnesses.
* **Explicit affine lists.** Require singleton probability at least $`\Omega(w^{-\theta})`$, fixed $`0\le\theta\lt1`$, on circuits with a nonempty affine set of witnesses. The retained subset is the intersection with an explicitly returned union of affine systems on the input bits.

For the first promise choose a large constant $r$ and take $`M=N^r`$. Reserve $`P=N^b`$ bits with an integer $b$ satisfying $`b\alpha\ge r`$ and $`b\alpha\lt(1+\delta/2)r`$. Such choices exist by rounding for large $r$. Use the [exposed deletion experiment](pruning-at-the-finite-harmonic-price-of-a-witness-set.md) at this capacity, with its tag dimension chosen so the initial graph has at most $M$ words. In particular every surviving population is within the promised upper bound. For clarity, here is a direct version.

Take a power of two $U$ with $`M/4\lt U\le M/2`$. Use $q$ the next power of two at least $`\lceil\log_2 N\rceil^4`$. Choose an integer $h$ within two of $`q\ln U`$ by approximating $`\ln 2`$ to error below $`1/(q\log_2 U)`$. In each of $h$ independent blocks a random affine map from the tag to $q$ addresses selects one source for a shared register. The layout has $`hq`$ slots and length polynomial in $N$ times a polylogarithm with exponent independent of $r$. Choose $b$ large enough to fit this then pad to $`P\le L\le2P`$. Choose a uniform depth $`j\in\{0,\ldots,h-1\}`$, and in each of the first $j$ blocks delete one independent uniform address. The associated region is the tags avoiding these addresses. Its words read only unmarked slots. Enumeration uses polynomial time at fixed $r$.

Conditional on all maps, for any fixed retained set the probability of seeing exactly one retained tag just before a deletion, divided by $q$, is at most the chance that this deletion empties a previously nonempty retained set. Summing gives the initial regional bound $`q/h`$. We also need the final graph to be nonempty with probability tending to one. Unconditionally the surviving population at depth $j$ has mean $`U(1-1/q)^j`$ and variance at most its mean by pairwise independence of the affine maps. Up to $`j\le q(\ln U-2\ln\ln U)`$ the mean tends to infinity uniformly. The discarded depths have vanishing relative mass. Thus, apart from source errors, the final expected fee exceeds the initial one by $`\Omega(1/\ln N)`$ by the strict choice of $b$. Even if the maps affect the filter, the extinction bound conditioned on the maps still holds. The repetitions and scalar choices can be rounded to polynomially many bits with error negligible for this margin.

For the second promise take $`d_0=N^r`$ tag coordinates with one pair of source slots per bit. Use the [uniform-prefix test](random-prefixes-remove-the-list-price-in-affine-witness-isolation.md#two-sharp-prefix-tests) with the final depth doubled. The initial fee is at most $`2/(d_0+2)`$. A prescribed prefix is imposed by changing the forbidden slots for those bits. On clean backgrounds the resulting witness graph is affine, as each register depends on just one bit. The arity is $`d_0(n+1)`$ using seed registers of $n$ bits. Choose $r$ with $`r\gt(r+1)\theta`$. This gives an inverse-polynomial gain. At every step the designated words in the region form a known affine graph even on ambiguous training backgrounds. Intersect each returned component by elimination and test whether the union has exactly one point. It suffices to find a positive-dimensional intersection or compare the point intersections. The graph in the tested prefix never needs the challenged slot's witness.

In both variants take $\gamma$ to be a dyadic inverse-polynomial lower bound on the clean gain, use the corresponding polynomial padded step count $S$, and keep the same $\rho$ and contamination allowance. Uniform draws from finite ranges can use bounded rejection with negligible abort probability. The constants allow a factor of two in converting the gain to (2).

## Statistical distance

Given circuits for laws $`P_0,P_1`$, sample a fair bit $B$ and feed a uniform seed to its chosen circuit. Pad the seed lengths equally. For the output $Y$ of this mixture put $`p_y=\Pr[B=1\mid Y=y]`$. Then
```math
 d_{\rm TV}(P_0,P_1)=\mathbb E_Y |2p_Y-1|.
```

Apply (1) to the mixture, reading the first seed bit and replacing failure by zero. Its conditional parameter $`\hat p_y`$ satisfies $`\mathbb E|p_Y-\hat p_Y|\le\epsilon`$ by projection. Estimate $`\hat p_y`$ by fresh runs, then average the absolute biases over independently sampled $y$. For additive precision $s$ take $`\epsilon=s/16`$ and at least $`64/s^2`$ inner repetitions. Replacing the true bias costs at most $`2\epsilon`$ in expectation, and sampling the estimated bias another $`1/\sqrt{64/s^2}`$ by variance. Polynomially many independent outer samples then give additive error below $s$ with probability at least $2/3$. Taking $`s\lt1/6`$ and using [Sahai and Vadhan, JACM 2003, Theorem 3.1](https://web.cs.ucla.edu/~sahai/work/web/2003%20Publications/J.ACM2003.pdf#page=13) proves the stated implication.

## Checks and boundaries

[The finite test](../experiments/training_on_the_first_failed_hash.py) enumerates random row kernels with multiplicity on four seed bits for widths zero through eight. At fibre sizes $1,3,4,8$ it records $2448$ seed and width checks across $17$ priority lists. At size eight with just one preferred seed, returning any available seed can give conditional distance $7/8$. The largest measured unconditional probability of an ambiguous miss in these tests is below $0.028$.

On a separate three-bit circuit with fibre sizes $1,2,5$, the $24192$ trial evaluations exercise both polarities, including $96$ negative and $224$ positive replacement steps on singleton cells. The tiny implementation uses enumeration to simulate a pruner and to extract the eight Fourier coefficients. Two sampled rule attempts recovered every singleton and increased the summed planted probability from zero to $`25959767/4194304`$. Over $1000$ deployment samples per output the largest observed distance was $0.059$. A two-circuit control gives distance $3/4$ with the posterior and one with a fixed representative. None of the enumerating controls supplies an efficient pruner.

[Lean checks](../lean/FirstMissedHash.lean) cover suppression of a planted success after the ordinary probes, the selected-event charge, summing training improvements and the posterior mixture estimate. They leave the algorithmic construction and the class implication as written arguments. No result here assumes that a single rare prescribed output is a typical sample. The uniform hypothesis is essential for constructing the tests without advice. No priority claim.
