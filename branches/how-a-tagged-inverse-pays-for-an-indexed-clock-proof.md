# How a tagged inverse pays for an indexed clock proof

**CLOCK, r1868.** A [passing sampler proposal](when-a-noisy-sampler-gives-away-a-padded-rejection.md#one-history-then-one-wrong-answer) already gives single-valued nondeterministic access to the actual rejecting run. Here is a different way to pay for deterministic access. It only needs preimages on most draws of one nearly length-preserving circuit. A single extra hash field suffices. There is no requirement to find the seed actually drawn or to sample the inverse distribution.

Two consequences concern the [same clock comparison](what-one-indexed-proof-must-hide-at-the-frozen-clock.md#the-comparison).

* With a little extra room for **indexed proofs**, still inside the same shorter allowance, a passing sampler without an affordable indexed proof on the very same input forces a quantitative inversion lower bound.
* At the **original budgets**, hard false output implies survival with the sampler if there are no infinitely-often auxiliary-input one-way functions secure against nonuniform polynomial-size circuits. This replaces the earlier sufficient assumption $`\mathrm{SAT}\in\mathrm P/\mathrm{poly}`$. The latter would make inversion easy by searching a preimage bit by bit with satisfiability circuits. No separation between these assumptions is needed.

The statements are conditional and apply to selected tests. Neither a general clock discrepancy nor a one-way function is established.

## Counting representatives

Take any proposal that passes all defect tests, including the upper probability tests, for one actual main input. This may be a dishonest proposal. In the [sampler notation](when-a-noisy-sampler-gives-away-a-padded-rejection.md#clipping-and-counting-without-an-inverse), use

```math
j=\lceil\ell^{1/4}\rceil,\qquad
\rho=2^{-j},\qquad K=\rho^{-4},\qquad
\eta=\rho^4/1024,\qquad B=16K/\eta .
```

The thinned circuit takes a uniform seed among $KM$ seeds to a cell, which is an address and an output symbol. The $M$ addresses include the inner-product mask in the binary case. Denote this circuit by $f$. Select the first $K$ seeds of each cell in the analysis, or all if fewer. Their total is $`\mu KM`$. Passing the excess test implies $`\mu\ge\lambda-\eta`$ for the claimed mass floor $`\lambda`$.

Add a tag $`\tau(x)`$ in a range of size $B$, using a binary linear map on the seed bits. A random matrix collides any two distinct seeds with probability $`1/B`$. Each selected seed has fewer than $K$ other selected seeds in its cell. Fix a matrix for which at most a $`K/B`$ fraction of all seeds are selected and involved in such a collision. There is no restriction on the unselected seeds. Consider

```math
g(x)=(f(x),\tau(x)).
```

Assume a circuit returns **some** preimage of $`g(x)`$ with probability at least $`1-\eta/8`$ for uniform $x$. For a randomized circuit fix coins attaining at least its average success. There is only one such circuit, used for all cells and questions at this length.

For any requested cell, try all $B$ tags. Check the returned seed by the forward circuit and keep one seed per successful tag, up to $K$. Successful tags are distinct, hence so are their preimages. Each selected seed outside the collision and failure sets contributes a different successful tag in its cell. An inverse can serve a selected seed by returning an unselected one. Clipping the successes to $K$ still covers that count. If $`\widetilde\mu`$ is the resulting total divided by $KM$, then

```math
\widetilde\mu\ \ge\ \mu-K/B-\eta/8
\ \ge\ \lambda-19\eta/16.
```

[The two finite bounds](../lean/FrozenSamplerTags.lean) are `someTag` and `countTags`. The hash trick is in the spirit of [Impagliazzo and Luby](https://doi.org/10.1109/SFCS.1989.63483). Here only the first $K$ representatives matter, even for a cell with vastly more preimages. We do not recover a general conditional sampler.

## From these counts to the actual run

Use this deterministic procedure at each point of the [curve decoder](when-a-noisy-sampler-gives-away-a-padded-rejection.md#how-a-proposed-decoding-can-be-checked). It supplies both the counts and their witnesses. In a bit recovery trial, for any fixed proposed anchor, each query other than the two prescribed points is uniform on the full field grid. Conditional on the nonzero anchor parameter, the free quadratic coefficient has a nonzero multiplier at each such point. This includes the fallback choice of parameter. In binary mode include all masks in a point mass and average over them. The expected normalized mass is exactly $`\widetilde\mu`$.

A curve average is in $`[0,q]`$ and different curves use independent random bits. With $`R=q^4`$ curves, the probability of falling short of $`\lambda-2\eta`$ is at most

```math
\frac{4q^2}{R\eta^2}=o(1/\ell).
```

This uses only a deviation of $`\eta/2`$. A whole record needs $`O_p(\ell)`$ bit trials. Thus for each time separately, except on a fraction tending to zero of its tapes, the recovered data constitute a legal offer for that record. On more than five sixths of tapes the entire set of legal offers is exactly the true singleton, by the [independent-pair argument](where-order-is-lost-in-a-replay-of-the-frozen-clock.md#what-is-given-to-the-program) and [`legalSingletons`](../lean/FrozenSamplerSingleton.lean). No test relies on the anchors being correct. Output a default when the mass check fails. The result is correct on more than three quarters of tapes for all sufficiently large inputs.

Fix $`16\ell`$ common independent tapes giving a strict majority at every time. Indeed the probability of any failure is at most $`2^\ell e^{-2\ell}`$ by the bounded independent sum estimate and a union bound. Majority per bit now gives the real record deterministically.

If the generator has $w$ gates and the inverter $L$, the deterministic circuit and the resulting indexed rejection proof each cost at most

```math
(w+L+\ell)q^{O(1)} . \qquad (1)
```

Here $`q=2^{\lceil\sqrt\ell\rceil+32j}`$ and sizes of interest have logarithms $`O(\ell)`$. Directly wire copies of the generator and inverter. The number of cell and tag queries, field calculations, list operations, anchors, other advice and copies is polynomial in $q$. Each explicit wire name costs $`O(\ell)`$ bits. For the last step grant the [previous-visit proof](why-the-frozen-test-must-be-allowed-to-select-a-member.md#what-a-counterexample-to-the-selected-test-would-imply). Time and a second position in the time interval after a specified write index the copy facts. The circuit gives the true previous visit for each read. No search for the last write to an arbitrary dormant cell is necessary. The explicit [read multiplexers](what-one-indexed-proof-must-hide-at-the-frozen-clock.md#the-particular-gates) simulate the guarded reads within polynomial overhead in $`\ell`$.

### A same-input consequence

In one version of $G$ keep the sampler cap $s$ and use $`s2^{\lfloor u/2\rfloor}`$ description bits for indexed proofs, where $`u=\lceil\ell^{3/4}\rceil`$. The shorter allowance remains $`r=s2^u`$. Index verification still fits because its overhead is polylogarithmic. The [simultaneous integer bounds](what-one-indexed-proof-must-hide-at-the-frozen-clock.md#both-unary-allowances-with-rounding) include this increase. All other prices are unchanged. Use the **true text** of this version of $G$ throughout. In particular the run whose sampler passes and the run to which the indexed proof refers have identical bits.

Suppose a sampler proposal passes and no indexed proof fits. The thinned proposal has $`w\le(s+\ell)q^{O(1)}`$. The augmented circuit above can be made length-preserving by ignoring extra random input bits or appending fixed zero output bits. Any correct inverse still supplies a seed on truncation. Its length $b$ satisfies $`b=(1+o(1))\ell`$, including the field and hash fields. By (1) no inverter of size $`s2^{\lfloor u/3\rfloor}`$ can succeed on $`1-\eta/8`$ of its own draws, for all sufficiently large such instances. The ratio $`2^{u/6+O(1)}`$ absorbs the entire $`q^{O(1)}`$ overhead. This conclusion concerns **availability of a certificate**. An actual wrong answer on a particular sampler question might occur even when other certificates are available.

## What a gap at arbitrarily late occurrences would imply

Return to the **unchanged** test with indexed description cap $s$. Suppose hard false output holds, with constant $`\gamma`$ in the lower bound $`2^{\gamma n}`$ at every sufficiently large $n$. Consider the quadratic-clock [early-exit program](what-one-indexed-proof-must-hide-at-the-frozen-clock.md#embedding-the-hard-decision-as-an-early-exit) on a late occurrence, with the genuine text of the sampler-inclusive test. All indexed, lookup and order comparisons are already handled by that proof. There is a constant $`\beta`$ independent of the occurrence such that the following holds at every sufficiently late occurrence, for all sufficiently large $m$ there.

**If a sampler proposal passes**, there is a length-preserving circuit of input length $`b=(1+o(1))\ell`$, evaluable at description cost at most $`2^{(1/(4E^2)+o(1))b}`$, on which every inverter of size $`2^{\beta b}`$ has failure probability greater than $`\eta/8`$.

Indeed $`\ell=2\log_2 N+O(1)`$, and the generator and hash cost $`(s+\ell)q^{O(1)}`$, giving the asserted description bound. The early-exit program exposes each of the ground gate values at a known record position with $`n=\lfloor\lfloor\log_2 N\rfloor/8\rfloor=(1/16+o(1))b`$. A sufficiently successful inverter gives a circuit for these values by the record part of (1), independent of whether the resulting target proof fits $s$. Use the [unit proof](what-one-indexed-proof-must-hide-at-the-frozen-clock.md#why-the-additional-sampler-needs-a-qualification-here) on the **source**. It only needs the requested equation and the facts at its at most two parents. For a value circuit of size $V$, this description costs $`(V+n)n^{O(1)}`$ when $`\log V=O(n)`$. Choose $`0\lt\beta\lt\gamma/32`$, and take $E$ so large that $`1/(4E^2)\lt\beta`$. The source proof would cost less than $`2^{\gamma n}`$. This establishes the bound without any assumption about satisfiability circuits.

### The sparse sequence

If sampler proposals pass at infinitely many raw sizes for each of an unbounded set of occurrences, take an increasing sequence of such occurrences. Choose one sufficiently large successful size at each, increasing the bit lengths and absorbing the occurrence-dependent small terms. This gives length-preserving functions with description size $`2^{o(b)}`$, while the inversion lower bound stays $`2^{\beta b}`$ at required failure

```math
\varepsilon=\eta/8=2^{-13-4j}=2^{-o(b)}.
```

The input for the hard inversion task is always the output of a uniform seed. The predictor exponent remains two.

The circuit descriptions may be advice and the good sizes may have unbounded gaps. We spell out the cryptographic quantifiers to avoid converting this inadvertently into a uniform or all-length conclusion. Use [Arnon, Mazor, Pass and Silbak, Definition 2.6](https://eccc.weizmann.ac.il/report/2026/322/download/#page=10) with nonuniform security and infinitely many lengths. In fact we obtain a common subsequence of public strings on which every polynomial-size circuit family has negligible inversion success.

Choose a strictly increasing security parameter $d$ along the subsequence with

```math
d\ge b^2,\qquad d\ge 1/\varepsilon,\qquad
\log_2 d=o(b),
```

large enough for a self-delimiting circuit description of length at most $d$. Pass that description, padded to $d$ bits, as the public auxiliary string. The evaluator is one fixed algorithm. Extend the described function from $b$ to $d$ bits by identity on the extra bits, then apply independently on $`d^2`$ blocks, for equal input and output lengths $`d^3`$. Invalid descriptions may specify identity. The evaluator runs in time polynomial in $d$. For a single block, a successful inverse on the extension gives one on the original distribution by supplying random independent extra bits. They may be fixed by averaging.

Here is the quantitative direct product step, granting the [standard construction and its length cost](https://theory.stanford.edu/~trevisan/pubs/LTW05.pdf#page=4). Fix a polynomial-size adversary and a public string on the sequence. Suppose success on the product is at least $`p=2^{-\beta b/4}`$. Write $`a=d^2`$. For a single output $y$, let $`\alpha(y)`$ be the success probability for the **whole** product if $y$ is placed at a uniformly random coordinate and all other outputs are independently sampled. Call $y$ rare if $`\alpha(y)\lt p/(2a)`$ and let $z$ be its total probability of rarity under the one-block law. Success with some rare coordinate has probability at most $p/2$, by summing over coordinates. Thus

```math
(1-z)^a\ge p/2,\qquad z\le\ln(2/p)/a\lt 1/(4d)
```

eventually. Embed a challenge repeatedly and check candidate preimages. With $`\lceil(2a/p)\ln(4d)\rceil`$ trials the failure probability on a nonrare input is at most $`1/(4d)`$. Total failure is below $`1/(2d)\le\varepsilon`$. All coins can be fixed jointly by averaging. The uniform placements may also be fixed as constants during that averaging. The circuit size, including fresh product evaluations, is $`2^{\beta b/4+o(b)}`$, contradicting the bound above. Therefore success is eventually below $p$, negligible in $d$ along this sequence.

In particular, in the absence of such infinitely-often auxiliary-input one-way functions, the hard false family supplies a survivor **including the sampler** at every sufficiently late occurrence of this program. Otherwise infinitely many late occurrences would each have infinitely many sizes with passing proposals. We would obtain exactly the forbidden sequence. Occurrences and thresholds are existential. The argument does not give a uniform way to recognize or construct the hard public strings.

### If the gap is present at every large size

Suppose instead that at arbitrarily late occurrences **every** large $m$ has a passing proposal. Then we can cover every sufficiently large security parameter $d$. For a fixed positive integer $J$, first choose such an occurrence with $`J/(4E^2)\lt 1/4`$. At all sufficiently large $d$ take

```math
m=\lfloor d^{J/(2E)}\rfloor,\qquad
b=(J+o(1))\log_2 d .
```

The description fits $d$, $`1/\varepsilon\le d`$ and $`b^2\le d`$. Choose increasing thresholds so all these bounds hold in each interval and $`b\ge (J/2)\log_2 d`$. Use successive integers $J$ on successive intervals. This diagonal choice still has $`\log_2 d=o(b)`$, so the same fixed product evaluator now has the nonuniform auxiliary-input guarantee at **all** sufficiently large lengths.

This distinction also follows the direction of [Chakraborty, Hulett, Khurana and Tomer, Definitions 1 and 4 and Theorem 5](https://arxiv.org/pdf/2602.17651v1#page=15), used in the [uniform-sampler comparison](training-a-uniform-sampler-from-an-advantage-on-two-witnesses.md). Absence of all-length auxiliary-input one-way functions grants universal extrapolation on infinitely many lengths. These lengths might miss a sparse obstruction entirely. Neither the short hash nor the product above assumes regular preimage counts. The direct product increases the length substantially.

## Evidence

* [FrozenSamplerTags](../lean/FrozenSamplerTags.lean) at `a12f3ab78` proves the tag choice from pair collision probabilities and the deterministic clipped-count inequality for every verified inverse. Lean 4.19.0 at trust zero with mathlib `c44e0c8ee` reports `propext`, `Classical.choice` and `Quot.sound`.
* [Finite controls](../experiments/check_preimages_of_the_frozen_clock_counts.py) at `93b33e737` test all $`16{,}384`$ tiny cell, tag and inverse tables in the stated binary control. Of these, $3008$ use returns outside the selected representatives, and $4980$ attain the loss bound with a positive shortfall. On the [previous shuffled sample](../experiments/check_coverage_of_an_unordered_clock_sampler.py) there are $`262{,}144`$ seeds and clipped total $`253{,}952`$. A perfect untagged inverse giving one representative per cell certifies just $`63{,}488`$. With $2048$ tags the total recovered is $`253{,}784`$, or $`253{,}306`$ with $512$ failed seeds. The latter inverse uses $8172$ unselected returns. It uses an explicit whole-table index and scaled constants. All $`65{,}535`$ nonempty product success events on two copies of four outputs pass the rare-coordinate count, including $240$ with a successful rare coordinate.

```sh
lake env lean --trust=0 -DwarningAsError=true lean/FrozenSamplerTags.lean
python3 -B experiments/check_preimages_of_the_frozen_clock_counts.py
```

Use the pinned mathlib environment and the repository root. The transition from the recovered mass to deterministic records, the quantitative length changes and the direct product argument are handwritten. We use the ordinary previous-visit equations. An unchecked answer from a recursive oracle has no such justification. The existence of the stated inversion hardness is open, as is the full ordinary CLOCK operation.
