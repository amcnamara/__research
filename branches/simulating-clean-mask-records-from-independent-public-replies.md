# Simulating clean mask records from independent public replies

The [one-record result](extracting-a-witness-from-one-coherent-mask-record-per-fresh-hash.md) left a question about **other receivers**. Its counterexample defeated just one decoder, and a partial tag could expose the word. Here the receiver may perform arbitrary joint quantum processing and see the entire signed public input. Each mask record is pure with real nonnegative amplitudes. The promise is universal over the tables specified below.

**Two consequences.**

1. For every inverse-polynomial correlation, polynomially many such records with fresh classical seeds admit a universal polynomial-time quantum SAT extractor if and only if the [ordinary independent measured examples](passive-parity-examples-with-the-verifier-in-view.md#what-the-receiver-gets) do, with the same public input. The nontrivial direction loses a constant factor in the promised correlation. The all-tables hypothesis is important here.
2. Write $`\beta=0.1078127177\ldots`$ for the [clean amplitude threshold](extracting-a-witness-from-one-coherent-mask-record-per-fresh-hash.md#a-single-stochastic-pair-behaves-differently). Suppose on all satisfiable inputs a uniform polynomial-time receiver gets a verified word with inverse-polynomial probability for **every** promised table of forced correlation at least $`\delta`$, using $Q$ independent seeds, where

```math
 0\le\delta\le\beta,\qquad 1\le Q\le\mathrm{poly}(n),
 \qquad Q\delta^2=O(\log n).
 \qquad (1)
```

Then SAT is in $`\mathrm{BQP}`$. Here it is enough to grant the receiver's guarantee on unique-source instances and the short, privately described tables in the proof. The converse is immediate by verified search ignoring the records.

In particular, for **one** fresh record, universal extraction up to and including the threshold is equivalent to SAT in $`\mathrm{BQP}`$. Above it by an inverse polynomial the [direct read](extracting-a-witness-from-one-coherent-mask-record-per-fresh-hash.md#costs-and-signed-checks) already works unconditionally. No lower bound against a receiver tailored to a **particular** supplier, or against a direct public SAT algorithm, follows. The conditional project would obtain $P=NP$ under $`P=\mathrm{BQP}`$ if a receiver as in (1) were built. We have no such construction.

## Input and quantifiers

Grant [the public activation, mask length and forced fraction](one-witness-from-the-average-over-forced-histories.md#one-activated-input) and [the passive example law](passive-parity-examples-with-the-verifier-in-view.md). The input has $n$ source bits including any source auxiliaries. Use the complete seed $s$, consisting of the width bits, every affine row including unused rows, and the polarity $z$. There are $S$ equiprobable seeds, with

```math
 \log_2 S = 2\log_2 q+(q-1)(n+1)+1,\qquad
 q=2^{\lceil\log_2(n+2)\rceil}.
```

With $`N=2^D`$ masks, the fraction of forced pairs $(s,h)$ is $`p\ge3/(32q)`$ on satisfiable sources. Their required reply is $`z+h\cdot E(x)`$ over the binary field for any surviving source word $x$. A measured example is a uniform $(s,h)$ and one bit $b$ drawn from any fixed conditional law there. Its correlation is the mean of $+1$ for agreement and $-1$ for disagreement **conditional on being forced**. Dead and flexible histories have arbitrary answer laws.

A fixed pure table $T$ assigns a real nonnegative unit two-vector $`v_{sh}`$ to every pair. A record is the ordinary classical string $s$ and

```math
 |\Psi_s(T)\rangle=N^{-1/2}\sum_h |h\rangle v_{sh}.
```

Its correlation uses the measured bit in the same test. Across records the table is fixed, and each seed is drawn afresh. No side information about the table, no conditional call, no inverse and no reuse of a requested seed are provided. The receiver can read the signed activation, make its own computations and use arbitrary ancillary systems. We charge all failures, allow at most $Q$ records and pad an early stop by unused records. A guess is always checked on the original input.

[Adcock and Cleve's coherent parity procedure](https://arxiv.org/pdf/quant-ph/0108095v1#page=6) uses inverse access. [Caro et al., version two, Definition 8, Theorem 5 and equation (34)](https://arxiv.org/pdf/2306.04843v2#page=26) give Fourier sampling from mixtures of deterministic tables. That is a positive result for **different** quantum records. After comparing agnostic parity learning, mixture-of-superpositions examples and passive noisy parity, the missing step here was to average over pure probability amplitudes so that only a classical sample was needed. We do not claim priority for the general simulation idea.

## A table distribution with a common amplitude

Choose $`0\lt w\lt1/2`$, set $`r=w/(1-w)`$, $`u=\sqrt{2-r^2}`$ and write

```math
 l=(0,1),\qquad g=\tfrac12(u+r,u-r).
```

For each pair independently draw a bit $b$ from the measured law, then draw $l$ with probability $w$, otherwise $g$. Swap its coordinates if $b=1$. This specifies one fixed table for all uses. Both choices are nonnegative unit vectors. Their expected signed probability difference in favor of $b$ is

```math
 \gamma=(1-w)ru-w=w(u-1).
```

This approaches $`\beta`$ at $`w=a/(1+a)`$ in the notation of the threshold proof. The amplitude difference instead has mean zero. Thus $`\mu=wl+(1-w)g`$ has equal coordinates, independent of the orientation. If $X$ exchanges the two coordinates, let

```math
 d_b=X^b(l-g)/\|l-g\|,\qquad
 \kappa=w(1-w)\|l-g\|^2=1-\|\mu\|^2 .
```

Conditional on $b$, the second moment of the vector equals $`\mu\mu^\top+\kappa d_b d_b^\top`$. Distinct masks contribute the product of their means. Consequently, at **any** seed, including a dead one, the averaged density is exactly

```math
 \rho_s=|+\rangle\langle+|^{\otimes D}\otimes\mu\mu^\top
  +\frac{\kappa}{N}\sum_h |h\rangle\langle h|\otimes
               \mathbb E_{b\mid s,h} d_b d_b^\top .
 \qquad (2)
```

To simulate it, receive one ordinary measured example. Keep its seed. With probability $`1-\kappa`$ discard the example mask and answer, prepare a uniform mask and a plus answer. Otherwise prepare the measured mask as a basis state and the one-qubit vector $`d_b`$. Forget the simulation branch. Its internal states can have negative amplitudes. The density actually handed to the receiver is the mean of admissible pure records **before** conditioning on good table correlation.

## Fresh seeds, good tables and accuracy

If the $Q$ seeds are distinct, the density averaged over the fixed random table is the tensor product of (2) for those seeds. Indeed each matrix entry uses at most $2Q$ table positions. Independence on that many positions suffices. A repeated seed can change the density, but the probability of any repeat is at most $`Q(Q-1)/(2S)`$. Even joint quantum measurements can change their mean success by at most that amount. A deliberately repeated seed would be a different resource.

Suppose the measured law has correlation at least $c$. The pure table's correlation has expectation at least $`\gamma c`$ and variance at most $1/(pSN)$, by pairwise independence on the forced entries. For example $w=3/8$ gives $`\gamma\gt1/10`$. Thus the probability of missing correlation $c/10$ is at most

```math
 \frac{1}{pSN\,c^2(\gamma-1/10)^2}.
```

A receiver guaranteed success $L$ on each good pure table has averaged success at least $L$ times the good probability. The measured simulation loses only the repeat probability and its own state-preparation error in addition. For polynomial $Q$ and inverse-polynomial $c,L$ this preserves inverse-polynomial success. This proof uses a mathematical distribution over potentially huge tables. The implementation consumes **one measured example per record**, never evaluating a conditional probability of that law. Conversely measuring pure records gives independent classical examples. This proves the first consequence with the guarantee quantified over inverse-polynomial thresholds.

## A blind simulation on the same public input

For the second consequence first suppose there is exactly one satisfying source word $x$. Every forced history has the reply

```math
 b_*(s,h)=z+h\cdot E(x)\pmod2.
```

Use this even on dead histories when defining a hypothetical noisy measured law, agreeing with it with probability $`(1+\eta)/2`$. The [unique-source comparison](passive-parity-examples-with-the-verifier-in-view.md#when-examples-actually-are-noisy-parities) makes this step valid without a hardness premise about ordinary learning parity with noise. The true label is used **only in the analysis**.

We will arrange that the simulator (2) with this noisy law succeeds with probability $`L'`$ at least inverse polynomial, using $`\eta\le\delta/\beta+2^{-4n}`$. Replace the noisy bit by a fair coin and generate the uniform history directly. This is the public-only computation. It does not satisfy the original correlation promise, so the following comparison is necessary.

Expose in the analysis the simulator's classical choices in each record. Use a likelihood factor $1$ on the common arm. On the residual arm use $`1+\eta`$ for a coin equal to $`b_*`$ and $`1-\eta`$ otherwise. Given those choices, both computations send exactly the same states to the same receiver. Under the fair simulator the per-record second moment is

```math
 1-\kappa+\tfrac{\kappa}{2}\big((1+\eta)^2+(1-\eta)^2\big)
   =1+\kappa\eta^2.
```

Let $W$ be the product of the factors and $v$ the conditional verification probability of the receiver's complete joint operation. Cauchy and $`0\le v\le1`$ give

```math
 (L')^2=(\mathbb E_{\rm fair}Wv)^2
 \le (1+\kappa\eta^2)^Q\,\mathbb E_{\rm fair}v .
 \qquad (3)
```

This retains inverse-polynomial success throughout (1). There is no assumption that the receiver's own outputs are independent. Only the simulation coins are. This comparison also works at zero noise, where the incorrect guesses get zero likelihood.

### Reaching the boundary with short table descriptions

Choose $w$ by rounding $`a/(1+a)`$ down on a grid of spacing $`2^{-4n}`$, and round $`\delta/\beta`$ up to obtain $`\eta\le1`$ on the same grid. The latter choice is not needed by the public simulator. Near this interior maximum the derivative of $`\gamma`$ is bounded, so the expected correlation is at least $`\delta-O(2^{-4n})`$. To include equality at the threshold, at each entry allow an independent override of probability $`\epsilon=2^{-n}`$ by the deterministic basis answer $`b_*`$. Now the mean exceeds $`\delta+\epsilon/2`$ for all sufficiently large $n$, since $`\gamma\eta\le\beta\lt1/4`$. The bad table probability is at most $`4/(pSN\epsilon^2)`$, still negligible.

The simulator **omits** the overrides. Couple the tables before and after them at each column. The expected squared Euclidean change of one record is at most $`2\epsilon`$, by nonnegativity. Pure-state trace distance is bounded by vector distance. Telescoping products and Cauchy give at most $`Q\sqrt{2\epsilon}`$ loss, without any assumption on the final measurement. Thus if good tables guarantee $L$, the simulator before replacing the noisy answers has

```math
 L'\ge L\left(1-\frac{4}{pSN\epsilon^2}\right)
        -Q\sqrt{2\epsilon}-\frac{Q(Q-1)}{2S}.
```

For precision, use independent uniform bit strings at table positions to select the orientation, the low amplitude and the override by disjoint substrings. Give each position a distinct field element using the full history. A uniform polynomial of degree at most $2Q-1$ evaluated on those elements gives $2Q$-wise independent strings by interpolation. Use a binary field of power-of-two degree at least the larger of the input length and the needed number of random bits per entry, choosing the smallest such degree. The [tower operations](one-witness-from-the-average-over-forced-histories.md#construction-cost) have polynomial cost. Only the $2Q$ coefficients, thresholds and $x$ are needed privately. Each such table has polynomial description length even for polynomially many jointly processed records.

Given such a private description, compute $`b_*`$ and the polynomial value reversibly on the mask, prepare the chosen one-qubit state and erase those calculations, retaining no which-mask work. The table entries use ordinary basis states and one algebraically specified rotation up to exchange. The short-description assertion uses ideal amplitudes with efficient approximation. The private constants, their circuit and the seed for their random choice are **not** supplied to the receiver. The argument does not demand a public uniform compiler that finds $x$.

## Original witness, all trials and cost

The public simulation of (3) uses only the source, fresh uniform full histories, fair bits and single-qubit preparations. It uses the same signed trial layout and the same receiver as on the hypothetical records. Charge the entire polynomial [activation construction and prefix cost](one-witness-from-the-average-over-forced-histories.md#construction-cost), generation of $Q$ histories, $O(QD)$ elementary mask operations, the receiver's clock and original word verification. Approximate each coin and rotation to trace or statistical error at most $`2^{-n}/Q`$. Their combined loss is negligible. The cubic root and radicals admit polynomial-bit approximation by bisection. Standard finite gate synthesis at this precision has polynomial overhead.

To handle arbitrary SAT, apply [Valiant and Vazirani, Theorem 1.1](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=5) or the [explicit singleton bound](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced) to the original witness coordinates. On each randomized restriction implement the verifier and affine tests by deterministic gate extensions, enforcing proper clauses by all sign paddings on existing names. This gives one full source extension per surviving input word. The isolated source is now the input of the public signed body, with **all** its variables included in the tag. Isolation happens with inverse-polynomial probability on YES and never on NO. Truncate the receiver at its polynomial bound even outside the promise. Always check the original input after removing auxiliaries. Unpromised trials cannot create a false witness. Repeat polynomially to obtain bounded error, with finite small sizes handled exhaustively.

Conversely, given bounded-error quantum SAT decision, fix the source bits one by one with error reduced below $1/(6n)$ per test and verify the resulting candidate. This ignores all records and succeeds with probability at least $5/6$ on YES. This proves the reverse implication under the same promise.

## Checks and scope

[The simulation](../experiments/simulating_clean_mask_records_from_independent_public_replies.py) compares all 16 two-bit response functions on four addresses. Each has 256 pure low/high and orientation choices at each of three noise strengths. All 12,288 weighted contributions give (2) by direct contraction. At $w=3/8$ and $`\eta=1/2`$, the measured correlation is about $0.052617$ and the second-moment price per record is $1.077307$. Two requests at a deliberately identical seed and fixed pure table give SWAP expectation one. Independent simulation at that seed gives about $0.503220$, exhibiting the need to charge collisions.

The public control keeps only the source word $4$ of the one-hot triple. Removing displayed zero-based slot four instead leaves word $1$, since the source is little-endian. The corrected print omits $(1,2,-3)$. Both signs, dead and live hashes and the fully activated negative file give 240 complete signed verification checks with ten accepting. A degree-five secret polynomial over a 64-bit field was evaluated on each of the 1,024 masks in four 45-bit history slices. Only the two live slices enter the correlation test. Their observed scores are $0.059525$ and $0.070052$. They are finite examples, without an all-seed claim for that fixed salt.

The three candidate parities take each pattern on 128 masks. As an example of a joint strategy, measure all answers, count agreements for each candidate, break ties uniformly and check the selected word. Under the averaged independent simulation, the two other candidates have independent fair counts independent of the true count. Ten records at the preceding parameters give success $0.380804$ versus $1/3$ for the blind control. This finite calculation concerns (2), without the overrides or repeated seeds. Reading the three candidate assignments from this particular public source is cheaper.

[Lean](../lean/PublicMaskSimulation.lean) checks the covariance, canceled first moment, arm price and the likelihood inequality for any finite verification statistic. The quantum realization, isolation and concentration arguments remain mathematical. The supplied-record reduction changes the input comparison, with no solution yet for a general polynomial number of independent measured examples.
