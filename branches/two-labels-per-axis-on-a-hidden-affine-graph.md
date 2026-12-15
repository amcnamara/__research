# Two labels per axis on a hidden affine graph

December 15, 2026. Family 947. At one known affine size, keeping words independently at an optimized rate gives the sharp guarantee up to inverse-polynomial improvements that would imply $`\mathrm{NP}\subseteq\mathrm{P/poly}`$. It also gives an explicit law on the [two public sign trials](one-witness-from-the-average-over-forced-histories.md). Under that law forcing has constant probability. **Computing the forced answer remains open.** A callable predictor even just on this law has a separate uniform consequence below.

## What the transformation sees

Fix $`\alpha\gt0`$. Let $L$ be padded description length, $n$ the number of original input bits of a verifier circuit $C$. Promise an affine satisfying set of known size $`m=2^r\le L^\alpha`$. A polynomial-size randomized transformation sees all of $C$ and outputs a polynomial-size circuit retaining or discarding each word. Neither an affine parametrization nor a word is supplied. The same results hold with the size bound and inverse polynomial in $n$ on polynomial length circuits. Padding is explicit and carries no advice about the solutions.

Count survivors before the fresh mask. For singleton success require exactly one. For force success require at least one and a constant parity on their tags. Include every deterministic auxiliary bit of both the verifier and the chosen retention circuit in the word to be tagged. An injective extension by other polynomially many deterministic bits works too. Only the original satisfying set has the affine promise. The retention circuit is fixed before the mask. There is no extra nondeterministic choice of a gate completion.

For a probability $p$ of retention define

```math
 I_m(p)=mp(1-p)^{m-1},\qquad
 F_m(p)=2\left((1-p/2)^m-(1-p)^m\right).
```

For each score the guarantee is its maximum on the unit interval, to negligible error. A transformation exceeding that maximum by a fixed inverse polynomial on **all** sufficiently large promised inputs gives the stated nonuniform inclusion. The conclusion holds even for a single prescribed admissible sequence of sizes, with the sequence as advice for the upper comparison. At $`m=1`$ the maximum is one.

Grant [Chao, Xu and Zakharov, Theorem 1.3 and Section 4](https://arxiv.org/pdf/2607.25920#page=6) for singleton counts on ordinary random affine flats. Their Gowers inequality suggests bounding mixed terms by the all-omitted term. Use the [iterated Cauchy–Schwarz calculation](https://people.maths.ox.ac.uk/~tillmann/GreenTao.pdf#page=12) here with independent endpoint pairs. This changes the list of constraints needed in the [precommitted affine circuit](charging-an-affine-parity-to-the-next-empty-region.md) and works also for growing $r$. Grant the [independent retention game](the-independent-retention-game-at-every-polynomial-witness-bound.md) and [prescribed large counts](hiding-a-large-prescribed-number-of-satisfying-words.md) on general witness sets. Their upper comparisons do not require all final graphs to be affine. Here that property holds for each selection and replacement, including at counts larger than description length.

## The fresh score and the matching sampler

Write $N$ for the extended word length, padded to at least $L$ by fixed zeros in the length version. Use the field and power map of the [public construction](one-witness-from-the-average-over-forced-histories.md#one-activated-input),

```math
 t=\max(3,\lceil\log_2(N+1)\rceil^2-1),\qquad
 E(x)=(1,x,x^3,\ldots,x^{2t-1}).
```

The rank is over the binary field after expanding symbols in the fixed basis. Any at most $`2t`$ distinct tags are independent. A dependency on a nonempty subset forces the constant and every odd power sum displayed to vanish. Squaring supplies all the intervening positive exponents. The Vandermonde rows starting at exponent zero forbid this, including when one word is zero.

Thus for $b$ survivors the conditional probability of forcing lies between

```math
 f(b)=2^{1-b}\mathbf 1_{b\gt0}
 \quad\text{and}\quad f(b)+2^{1-2t}.
```

For $`b\le 2t`$ the lower expression is exact. Otherwise the rank is at least $`2t`$ and at most $b$, and the two constant answer patterns are possible because the constant coordinate is present. The public shift $z$ swaps the signs. Independent retention gives precisely the two displayed functions for singleton success and expected $f$ respectively.

For $`m\gt1`$, maximize $`I_m`$ at $`p=1/m`$. Differentiating $`F_m`$ gives a unique interior maximum at

```math
 p_*=\frac{1-2^{-1/(m-1)}}{1-2^{-1-1/(m-1)}} .
```

In particular $`mp_*\le 2m\ln(2)/(m-1)\lt3`$. Trying $`p=2(1-2^{-1/m})`$ already gives at least one half, since $`1-p\le(1-p/2)^2`$. At size one always keep the word.

To implement these probabilities, select a binary field of degree $w$ the next power of two at least $`\max(n,\lceil\log_2(L+2)\rceil^2)`$. Evaluate a polynomial with $m$ fresh independent uniform field coefficients on each zero-extended original word, retaining when its output as an integer is below the rounded-down threshold. Vandermonde inversion gives joint independence on the $m$ words. Compute the threshold by binary search using integer powers in the derivative test, with $`O(mw)`$ bits. The quadratic field tower of the public construction and Horner evaluation have polynomial cost. Coupling changes either score by at most $`m2^{-w}`$. This generator reads no satisfying word. For the arity comparison use $n$ in the precision budget and pad $N$ to at least $n$.

## One public list of tests at growing dimension

For the upper comparison start with length $`\ell`$ circuits promised to have either a unique witness or none. Pad the witness to $`q=\ell`$ bits, with every added bit required to be zero. Choose padded final length $`L=\ell^3`$ in a fixed circuit encoding with padding, or arity $`n=\ell^3`$ in the arity version. Take $`D=\lceil\log_2(\ell+2)\rceil^2`$ and $r$ blocks of $D$ tag bits each. Here $`r=O(\log\ell)`$. On each block list the coordinate bits and all parities of pairs of coordinates. There are

```math
 s=rD(D+1)/2
```

forms in total. On free labels $u$ and one register per form use the circuit

```math
 H(u,x_1,\ldots,x_s)=\bigwedge_{i=1}^s H_{i,a_i\cdot u}(x_i).
```

The two source slots for each form $i$ are public, with both circuits evaluated and the designated result selected. The unpadded arity is $`rD+qs`$. The description has length $`O(\ell\,\mathrm{polylog}(\ell+2))`$ using ordinary gate indices. This construction needs no list of $`2^r`$ forms, even when the promised count is a high polynomial in the length. Padding layouts are independent of the choices below.

Initially every slot has a unique satisfying witness. Then $H$ has an affine graph over all $u$ because each register is the affine interpolation of its two possible witness strings at the corresponding parity. The transformation has to run within its circuit size here even if the initial graph is larger than promised. Fix all the initial bytes and transformation coins. Let $g$ be the indicator of omission on the resulting graph, as a function of $u$.

Independently in each block select two uniform distinct labels. Their product consists of $m$ words. Each pair is the solution set of $`D-1`$ tests from the list. Choose a coordinate where the pair differs as pivot. Pin each common coordinate to its value, and pin the parity with the pivot for every other differing coordinate. Replace just the opposite slot of every tested form by a negative source. The remaining graph is exactly the selected product and is affine of dimension $r$. The actual words on this region are unchanged throughout the replacements. Their computation requires only witnesses in slots that are never replaced.

## The bound after fixing the initial transformation

For averaging first allow both endpoints of each axis to be independent with replacement. The probability of a repeated endpoint somewhere is at most $`r2^{-D}`$. Count labelled corners for this auxiliary average even on collisions. For functions on the label grid define

```math
 \Lambda((f_\omega)_\omega)
 =\mathbb E\prod_{\omega\in\{0,1\}^r}
 f_\omega(u_{1,\omega_1},\ldots,u_{r,\omega_r}),
 \qquad x=\Lambda(g,\ldots,g)^{1/m}.
```

For products of $g$ on $k$ corners and one elsewhere the average is at most $`x^k`$. Indeed, conditional on both draws from every other axis, the two face products have independent averages over the two draws on this axis. Cauchy–Schwarz on the remaining randomness bounds the square by the product of the two averages obtained by reflecting each face onto its opposite. Iterate on every axis. Raising to power $m$ leaves one full repeated-function average per original corner. A corner carrying one contributes one and each corner carrying $g$ contributes $`x^m`$. The all-omitted term itself is exact.

For singleton success, omit all but one corner and subtract the all-omitted term, once for each possible exception. For the forced score, expand the product with factor $`(1+g)/2`$ at each corner. It equals $`2^{-b}`$. The two bounds are

```math
 \begin{aligned}
 \Pr[b=1]&\le m(x^{m-1}-x^m)=I_m(1-x),\\[0pt]
 \mathbb E f(b)&\le 2\left(((1+x)/2)^m-x^m\right)=F_m(1-x).
 \end{aligned}
```

Both scores lie in the unit interval, so reinstating distinct pairs increases either bound by at most $`r2^{-D}`$. The estimates hold pointwise for the initial circuit and coins. They do not condition on a future random form having been omitted from the visible circuit.

## What the hybrid must know

Suppose the guarantee exceeds the relevant maximum by $`\epsilon`$, an inverse polynomial. Evaluate the singleton score or the dyadic surrogate $f$ **only on the selected region** for every intermediate transformation, even if there are other solutions. Enumeration is polynomial since $`m\le L^\alpha`$ or $`m\le n^\alpha`$. At the final stage these are all the solutions. The possible loss for the surrogate is at most $`2^{1-2t}`$ there. No gate bit computed inside a replaced verifier has to be held fixed in this comparison.

Use any distribution on ordered positive and negative source pairs and take independent draws from its two marginals for the initial and replacement slots respectively. Telescoping through $`r(D-1)`$ replacements gives a step of expected increase at least

```math
 (\epsilon-r2^{-D}-2^{1-2t})/(r(D-1)).
```

Here use $`r\ge1`$ and the minimum guaranteed $t$ for the padded layout. By averaging, fix the path, all other slot data, transformation coins and a random threshold for the dyadic score. Advise just the required untouched witnesses. These fixed data are independent of the varied slot, including when two independently sampled circuit descriptions happen to coincide. Inserting a fresh circuit in that slot gives a polynomial-size bit test distinguishing its negative and positive marginals with inverse-polynomial gap.

For completeness, finite minimax against the pair distributions gives a distribution of tests separating every negative from every positive by the same gap in expectation. For gap $`\eta`$ take $`O((\ell+1)/\eta^2)`$ independent tests. Hoeffding and a union bound over description pairs give a fixed list with strict separation, hence one advice threshold. Apply [Valiant and Vazirani, Theorem 2.5](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=5), repeating the randomized isolation enough to fix common coins over all inputs at each length. Empty instances always stay empty. This gives $`\mathrm{NP}\subseteq\mathrm{P/poly}`$.

## Can one density handle two sizes?

The root $x$ of the all-omitted moment depends on the box. A filter looking at only the first axis, accepting a fraction $p$ there, has point score $p$. Its expected forced score on a square with independent draws is

```math
 p(1-p)+p^2/8.
```

At $`p=9/10`$ this gives $`153/800\gt F_4(p)=117/640`$. Any single independent retention rate that dominates the point score is at least $p$, where the square score only decreases. The strict gap persists at nearby dyadic fractions and after conditioning on distinct endpoints in sufficiently large alphabets. Thus using one ordinary retention rate for the two **box** experiments fails.

A different precommitted layout admits a common-rate comparison on any subset of $`\{1,2,4\}`$ when the count is **not given separately**. Use one $D$-bit label, all nonzero parities of weight at most three and the same two slots per form. They specify any point, line or plane. Choose at most two independent coordinates parametrizing the flat and express every remaining coordinate as an affine function of them. Negate only opposite slots as above. The initial transformation sees no information about the future choice of flat size.

First draw a uniform affine map out of the relevant dimension, allowing degeneracy at cost at most $`3\cdot2^{-D}`$. The line endpoints are independent. On a plane any three distinct labelled corners are independent. With $x$ now the ordinary omission density, the fourfold omission probability $`z_4`$ satisfies

```math
 z_4=\mathbb E_v(\mathbb E_u g(u)g(u+v))^2\ge x^4 .
```

The expected singleton and surrogate scores on the plane are therefore

```math
 4(x^3-z_4),\qquad
 2\left(((1+x)/2)^4+(z_4-x^4)/16-z_4\right).
```

Both are bounded above by the independent rates at $`p=1-x`$, which also work on the point and line. For the finite game, choose a distribution on the promised counts minimizing the largest average independent score. This equals the best worst-count score of a mixture of retention rates by finite minimax and compactness, or by taking a fine grid as in [the independent retention game](how-well-can-an-arbitrary-filter-separate-two-witnesses.md#the-finite-independent-retention-game). The preceding hybrid now averages over this count distribution as well as the endpoints. A gap selects a size and then a replacement. The rounding error can be made smaller than any specified inverse polynomial by using a polynomial grid. For the lower sampler use degree at most three on the entire union. This comparison does not establish a common rate on arbitrary unions of dimensions.

## What a predictor on the optimal law would buy

Fix a uniform prescribed size as above. Use the optimized sampler for $`F_m`$, generate proper ternary source clauses for the verifier and retention circuits, and require both outputs true. Exclude wrong local gate readings, simplify repeated literals, and pad shorter clauses by all signs on spare distinct names. No new free input is needed. Pin every padding position. Circuit lengths and all name locations can be fixed before the retention seed, with constants set by source clauses.

Use the [numbered public pair](one-uniform-pair-for-all-clause-activations.md#the-public-positions) on this extended source. Set the public width fields to $`(u,v)=(0,4)`$, set the unused affine rows to zero, and then choose $h$ and $z$ uniformly. The candidate next bit is

```math
 b_{\rm ans}=z+h\cdot E(x).
```

The extended word $x$ includes the source gates. The subsequent gates for this history test lie outside $x$. Each fixed retention seed gives one activation vector for all masks. The width fields here are deterministic. The probability guarantee averages over **both the activation seed and fresh mask**, changing the law of the [earlier aggregate experiment](one-witness-from-the-average-over-forced-histories.md). The reader can inspect the full initial verifier, the sampled seed, all active clauses and both trial offsets in public order. Compilation, field operations, layout generation and fresh evaluations cost polynomial time. In particular for $J$ total public names one charges the $`8\binom J3`$ clause positions and the polynomial encoding into both signed matrices. The reader receives no word.

Suppose on every such promised base verifier a callable reader has mean signed correlation $`\delta\ge1/\mathrm{poly}(L)`$ conditional on forcing, with known lower bound and known conditional expected time upper bound $B$ polynomial in $L$. Hard cap a measured computation at $`\lceil4B/\delta\rceil`$ and give a fair answer on timeout. The loss is at most $`\delta/4`$. A coherent implementation requires bounded uniform forward and inverse circuits, including any reversible simulation of the capped process. The cap is enforced also on dead, flexible and off-promise calls. One can always price construction of the public data separately by its worst-case polynomial bound.

Write $`\rho`$ for the unconditional force probability, at least $`1/2-o(1)`$. The bucket size is binomial with mean at most three. Its probability of exceeding $t$ is at most $`(3e/t)^t`$ for sufficiently large $t$, negligible by padding. On a fixed nonempty bucket of size at most $t$, write $A$ for the affine hull of its tags and $R$ for the capped mean sign corrected by the shift and averaged over $z$. Orthogonality gives the identity

```math
 \mathbb E_h\left[\mathbf 1_{\rm forced}(-1)^{h\cdot a_0}R(h)\right]
 = |A|^{-1}\sum_{a\in A}\widehat R(a)
 \qquad(a_0\in A).
```

Set the score to zero for other seeds in the analysis. Its average is at least $`\rho\delta/2`$ for large inputs. Every such hull point decodes by [odd power recovery](one-witness-from-the-average-over-forced-histories.md#every-point-of-a-small-affine-hull) to at most $t$ present words, in odd number. Verify decoded words, original inputs and retention explicitly.

A classical caller can fix a sampled seed and ask fresh masks at that seed. A fraction at least $`\rho\delta/4`$ of the seeds have a positive Walsh coefficient at least $`\rho\delta/4`$ on a decodable hull. Use [Goldreich–Levin listing](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=4) with fresh response randomness, estimating each required average to the indicated inverse-polynomial precision. Alternatively [Adcock–Cleve phase extraction](https://arxiv.org/pdf/quant-ph/0108095v1#page=6) with one forward and inverse evaluation returns each label with clean probability the square of its Walsh coefficient. Jensen bounds the overall verified probability below by $`(\rho\delta/2)^2`$. The argument uses chosen masks or coherent evaluations at a fixed sampled activation. It requires no conditional sampler or forced-status test. Passive example access alone is outside the proof.

Finally apply Valiant–Vazirani to arbitrary SAT. On a unique trial append $r$ free input bits, with deterministic padding of the input description and unused positions fixed. The original satisfying set is then a translate of a coordinate subspace of the prescribed size, even if its proper gate extensions are nonlinear. Choose the padded length before picking $r$ so that the original instance and $`O(\log L)`$ free bits fit. Repeat a polynomial number of times and always verify at the original SAT input. The classical reader would give $`\mathrm{NP}=\mathrm{RP}`$. The quantum reader would give $`\mathrm{NP}\subseteq\mathrm{BQP}`$, hence $`P=\mathrm{NP}`$ under the additional external premise $`P=\mathrm{BQP}`$. The forcing guarantee by itself gives neither conclusion.

## Reproduction and scope

```sh
python3 experiments/the_independent_price_on_boxes_and_signed_circuits.py
```

The [bank and sampler](../experiments/two_labels_per_axis_for_hidden_affine_choices.py) and [finite checks](../experiments/the_independent_price_on_boxes_and_signed_circuits.py) verify $1064$ products and $276$ small flats. The complete four-by-four omission census gives $327680$ mixed tests up to symmetry, maximum expected surrogate $`265/512`$. The common-density control gives $196608$ inequalities tested in pairs on a sixteen-point alphabet. All $65536$ cubic seeds over the field of order $16$ give distinct output vectors on the four designated words. The floor threshold is $5$ and the exact forced probability is $`297185/524288`$.

For the signed control the four original words $`0,3,12,15`$ become $`16,35,76,143`$ after naming all four conjunctions of two coordinate polarities. Rank after prepending one changes from three to four. Power rank is four both times. This finite test tabulates the predicate on all sixteen inputs with arbitrary off-graph entries. It realizes every one of the sixteen possible retention patterns on the graph, separately from the seed census. The all-retained body has $4103$ names and $15366$ active clauses. All induced mask patterns were counted by independent column choices and both shift signs. With four survivors the dead, zero-only, one-only and flexible counts are $`(0,2,2,28)`$. The program checks $368$ sampled physical completions across the patterns against both signed offsets, including mismatched answers. It does not print the large amplified matrices.

[ForcedBoxCorners](../lean/ForcedBoxCorners.lean) checks the cleared reflection inequality, its second iteration and the plane comparison under the fourfold moment bound in Lean 4.19 at trust zero with the standard axioms. The general iteration, hybrid and reader consequence are mathematical arguments.
