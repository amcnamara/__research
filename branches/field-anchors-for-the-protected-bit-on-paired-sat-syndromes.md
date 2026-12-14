# Field anchors for the protected bit on paired SAT syndromes

[One accepted address](from-a-first-verified-public-syndrome-pair-to-an-ordinary-sat-witness.md) suffices for the full assignment by a deterministic descent from the two retained words. This uses the same indexing and shift, including flexible source choices.

Keep [the fixed affine three-check print](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md), with its public indexing and parameters. At the one-percent setting $d=20$, there is a **deterministic polynomial-time** reader of the marked bit whose fraction of declines on uniform distinct reached syndromes is at most $`2^{-0.00043052N}`$ for all sufficiently large $N$. It verifies every nondeclining answer by producing a short word. This improves on [the unique reader](decoding-all-incident-lines-of-the-affine-syndrome-prism.md) even on the sequence where ties limit that reader's bad exponent to $0.00026956$ or less.

The [paired-address count](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md) at the public normalized difference loses at most $0.00036945N$ entropy bits for large satisfiable inputs. So on a uniform such pair this reader **verifies both ends** with exponentially high probability. Finding such pairs on an ordinary written instance is the missing computational step. In particular this does not compute the answer on the normalized syndrome itself.

## Lists with erasures on the binary product

Write $E$ for the binary scalar code at $`Q\ge64L`$. The message consists of $L$ bits interpreted as field-polynomial coefficients. All evaluations and all binary linear forms on those evaluations give the codeword of length $Q^2$. Write $b=63/128$ for its guaranteed relative distance.

We use the fixed-order tensor list bound at the scaled radius of [Gopalan, Guruswami and Raghavendra, Theorem 2.1 and Corollary 2.2](https://arxiv.org/pdf/0811.4395#page=4). Their [Section 5](https://arxiv.org/pdf/0811.4395#page=15) also gives an algorithm with constituent lists. To specify the cost and remove randomness here, the following version enumerates bounded sets of guessed rows. We include the argument to identify where our field comparison needs something stronger.

The simple [scalar interpolation for the earlier regular example](reading-inner-product-from-one-protected-regular-syndrome-bit.md#a-deterministic-decoder-on-every-reached-syndrome) used a larger field relative to $L$. Use [Reed–Solomon and Hadamard list decoding](https://people.csail.mit.edu/madhu/papers/2000/concat-full.pdf) with the following constants. At each evaluation $x$, compute the normalized Walsh correlations $`c_{xy}`$ with all possible field symbols $y$. Give $(x,y)$ multiplicity $`\max(0,\lfloor256c_{xy}\rfloor-1)`$. Sum of squared correlations is one at each $x$, so the total number of vanishing Hasse derivative equations is at most $`Q\cdot256^2/2`$. A nonzero bivariate polynomial of weighted degree at most $33Q$ for weights $(1,Q/64)$ can satisfy them since the monomial count is at least $`32\cdot33^2 Q`$.

Within relative Hamming distance $0.43$, the true symbols have mean correlation at least $0.14$, so their total multiplicity is at least $`(256\cdot0.14-2)Q>33Q`$. Substitution of their degree-below-$`L`$ polynomial makes an identity by the root count. There are at most 2,112 such polynomial roots by the degree in the second variable. Use the [coefficient recursion after removing common powers](one-nonadaptive-batch-of-correlated-physical-gibbs-estimates.md), check the binary coefficients and re-encode. This uses polynomial time in $Q$ even without a small list of plausible input symbols.

Put $r=d-1$ and for $`1\le j\le r`$ take hard binary list radii

```math
 R_j=\left(\frac{27}{64}+\frac{r-j}{256r}\right)b^{j-1}.
```

Then $`R_1<0.43`$ and $`R_j<\min(bR_{j-1},b^{j-1}R_1)`$ for $`j>1`$, with constant slack at fixed $d$. The $`j`$th power is a matrix with rows in the previous power and columns in $E$. Compute both sets of lists recursively. A true word in range has its true rows listed on a fraction at least $`1-R_j/R_{j-1}>1-b`$. The fraction of columns missing their true entry is at most $`R_j/R_1\lt b^{j-1}`$.

Guess a constant number of positions with listed true rows and their row strings. Keep column candidates matching the guesses. Any false column survives independent uniform such positions with probability at most

```math
 \left(\frac{1-b}{1-R_j/R_{j-1}}\right)^{\text{number of guesses}} .
```

Choose enough to bring the expected total number of surviving false entries below half the column count times $`b^{j-1}-R_j/R_1`$. At a good trial, take each singleton column and erase every other column. Each row now has errors-and-erasures cost fraction below $`b^{j-1}`$, charging missing columns once and each surviving false entry twice. Recover all rows by [ordinary product decoding](the-protected-phase-on-uniform-reached-syndromes.md#decoder-cost). Verify the product and total distance. Enumerate the choices, including enough distinct positions to extend a successful repeated tuple, or all remaining good positions if the distance alone rules out false columns earlier. The implementation uses the exact discrete margins. This enumeration has polynomial cost, and the list size at each stage is bounded independently of $Q$ by the tensor bound. Equivalently, random positions with random bounded list slots hit each correct word with constant probability at fixed order, by doubling the number of guesses as needed to reduce the expected charge. A trial returns at most one word.

To list binary words of cost at most $`2R_r`$, where cost means twice the error fraction plus the erasure fraction, replace all erasures by zero or all by one and try both. At least one cost in ordinary Hamming distance is at most $`R_r`$. Verify the original cost. The resulting list bound $K$ is a constant depending on $d$.

## Why a whole field position can be trusted

Let $W$ be the field table of the [incident-line construction](decoding-all-incident-lines-of-the-affine-syndrome-prism.md#input-and-the-two-decoding-steps). Before the last binary form, the coordinate consists of $r$ binary axes of length $Q^2$ and a last field argument $z$. For the true homogeneous difference we know more than membership in the product. It is encoded from a **symmetric binary tensor** $T$. Define the raw field table

```math
 A_z(i_1,\ldots,i_r)=
 \sum_{i=0}^{L-1}T(i_1,\ldots,i_r,i)z^i .
```

The received table at $z$ estimates the application of $E$ in the first $r$ axes of $`A_z`$, extending the binary maps to field-valued entries by XOR. Let

```math
 \alpha=1/32,\qquad \beta=1/64,\qquad
 \delta_{\rm list}=(1-\alpha)2R_r .
```

Suppose the field table has cost fraction below $`\delta_{\rm list}`$. On more than $`\alpha Q`$ positions $z$, its column has cost fraction at most $`2R_r`$. At each $z$ project the column by **every** binary linear functional $h$ on the field, leaving erasures erased. A projected error costs no more than the field error. Compute the preceding binary lists. At a good $z$ each list contains its true binary word. Form guesses for the full column by taking all combinations of listed words on a fixed basis of functionals, at most $`K^{\log_2 Q}`$. Keep a combination only if it belongs to the lists on all functionals. Undo the binary encodings by linear left inverses. Each resulting raw field candidate projects to the corresponding raw binary candidates because the input maps are binary. Write $G$ for all positions where the true full column is listed, so $`|G|\ge\alpha Q`$.

A direct guess of logarithmically many full columns can have superpolynomial cost. Use a **constant** number of full guesses. In the analysis take independent uniform anchors $w$ from $G$ with their true $`A_w`$. At $z$, a listed binary candidate $P$ for $`h(A_z)`$ must satisfy, for every tuple $I$ of $r-1$ remaining indices,

```math
 \sum_i P(i,I)w^i
   =\sum_j h(z^j) A_w(j,I).
```

On true inputs this is precisely the swap of the two tensor slots, with the binary projection on the $z$ slot. No commutation of $h$ with multiplication by an arbitrary field element is assumed. A wrong $P$ gives a nonzero polynomial difference at some $I$, so agrees with at most $`L-1\le\beta Q`$ true anchor positions. This test permits $h=0$, repeated positions and repeated tensor indices. The implementation leaves the $I$ axes encoded throughout. Their maps are injective over the field, so equality and the count of matching anchor positions are unchanged.

With $s$ guesses the expected number of surviving false **binary** entries, counted separately at each $(z,h)$, is at most $`KQ^2(\beta/\alpha)^s`$. Choose a constant $s$ giving less than $`(\alpha-\beta)Q^2/2`$. At a trial with fewer survivors than this bound, discard full candidates having any projection that failed. A position retaining even one false field candidate consumes at least $Q/2$ false binary entries. Indeed, on a single nonzero coordinate of its difference from the true candidate exactly half the linear functionals detect that difference. There are fewer than $`(\alpha-\beta)Q`$ such positions, no matter how many false full candidates each one carries.

Finally score a survivor $A$ at $z$ by counting **positions** $w$ with some survivor $B$ satisfying

```math
 \sum_i A(i,I) w^i=\sum_j B(j,I) z^j
 \quad\text{for every } I .
```

Score simultaneously, before deleting candidates. All listed truths score at least $`\alpha Q`$. A false candidate has at most $L-1$ matches against true entries by the same polynomial argument. Every additional match needs a position retaining a false entry. Thus its score is strictly below $`\alpha Q`$. On this trial the threshold recovers exactly the listed truths. The decoder discards trials with duplicates above threshold or too few positions, interpolates at $L$ distinct field arguments and checks the other survivors. It tries all field anchors and list slots, a polynomial at fixed order. As in the binary step, $L$ distinct true anchors already eliminate every false projected entry if this is cheaper. The full proposal list can be polynomial in $Q$. There is no assumption that only one symmetric tensor fits.

This strengthens the [simultaneous filter on bounded lists](filtering-transposed-syndrome-lists-when-most-layers-are-wrong.md). That argument charged individual survivors. Here the binary list bound pays for **positions** in a growing-alphabet field list. Using only a basis of projections for the survival checks would lose the $Q/2$ charge.

## Actual bits and the rate gain

Use the [weighted incident scores](decoding-all-incident-lines-of-the-affine-syndrome-prism.md#how-many-line-costs-can-be-charged-twice) with their common point threshold. The charge argument needs only that a true table below a given cost appears among the proposals. It applies with $`\delta_{\rm list}`$ in place of the unique radius and with

```math
 \tau^2\ge 2(m-1)\delta_{\rm list}(1-\tau),\qquad
 \lambda=(1-\tau)m\delta_{\rm list}\frac{Q-m+1}{2Q}.
```

Sweep the physical margins on a representative of the received syndrome as before. Each proposal is re-encoded. Verify the homogeneous lift, translate the representative and check the actual $N$ equations and weight at most $t=N/8$. A valid proposal returns its marked bit. Otherwise decline with default zero. Any true direction compatible with the cost bound suffices, since the free pairs and period-three pad were already minimized. Different verified words have the same bit by protection. All costs include the generator order, field, incidences, linear algebra, repeated sites and auxiliary equations. All searches are deterministic with polynomial clocks at fixed $d$, including on inputs where no guess succeeds.

In particular if a short representative incurs fewer than $`kB\lambda/2`$ set bits on the chains, the decoder succeeds. To see this use the raw confidence $`|1-2z_i|`$ for a chain with error fraction $`z_i`$. Averaging over common margin cuts gives expected cost $`2z_i`$. The sharper distributional bound uses the [tilted physical count](decoding-all-incident-lines-of-the-affine-syndrome-prism.md#cost-of-failing-every-physical-threshold) unchanged. Put $`n=N-G_0`$ after removing one copy of each of the $`G_0`$ identical column pairs. Relative to the uniform **distinct** reached set $`\mathcal R`$, the fraction of declines is at most

```math
 (n+1)2^{L^d+2+B\log_2(k+1)-nF(t/n,kB\lambda/n)},\quad
 F(q,\theta)=h(q)-\theta-(1-\theta)h((q-\theta/2)/(1-\theta))
```

for binary entropy $h$. For the original uniform short ball or its outer shell take $n=N$ and omit $L^d+2$. On these parameters $`\lambda<2t/N`$. For a supplied state losing at most $l$ syndrome-basis min-entropy bits relative to $`\log_2|\mathcal R|`$, multiply the distinct decline bound by $2^l$. Twice the square root bounds the reversible private phase error with an untouched reference and every continuation. The uniform history caller uses the physical count and orthogonal history registers. Its dyadic padding receives the correct default at a singleton unmarked pad bit.

At $d=20$ the limiting guaranteed dense cost is $0.0007211645$ to the digits shown. The limiting lower bound on the decline exponent is greater than $0.00043052963$. This exceeds the [old tied-support ceiling](decoding-all-incident-lines-of-the-affine-syndrome-prism.md#a-legal-input-on-which-the-erasure-sweep-always-declines). It also exceeds the $0.00036944037$ upper bound on the limiting deficit for **all** normalized pairs on satisfiable inputs. The latter comparison holds in the checks for orders 14, 15, 20 and 26. At order 44 the list exponent bound improves on unique decoding but falls below that order's pair deficit upper bound. We claim the paired transfer here at order 20.

## A decision transfer on the same print

At the one-percent setting take the explicit [two-promise SAT map](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#deciding-whether-there-is-a-pair), with one forced input in the real mode. Denote the public normalized difference by $`\sigma`$. Put

```math
 I=\{s\in\mathcal R:s+\sigma\in\mathcal R\},\qquad
 J=\{s:\text{both physical verifications at }s,s+\sigma\text{ succeed}\}.
```

A binary address identifies an ordered pair, independent of how many words spell it. Membership in $J$ is deterministic polynomial time. We have $`J\subseteq I`$ on both sides. On NO, $I$ is empty. On YES, translation by $`\sigma`$ preserves the uniform measure on $I$. Hence

```math
 \frac{|I\setminus J|}{|I|}
 \le 2\frac{|\mathcal R|}{|I|}\Pr_{\mathcal R}[\text{decline}]
 \le 2^{-0.000061N+o(N)} .
```

For a verified pair, XOR of the two short lifts gives a normalized word of weight at most $2t$. Its input value must be the forced one. At a wrong value a label absent from all compatible assignments is active, giving density at least $21/64$ before lifting and weight strictly above $2t$ after lifting. The same argument at any forced stage of a satisfiable search yields the bit by XOR of the two outputs. At a flexible stage the two-bit XOR can be arbitrary.

Consider a uniform polynomial-time classical or quantum procedure given just the public input of the two-promise map, with a polynomial clock even when the source is unsatisfiable. Require on YES total variation distance at most $1/10$ to the uniform law on $I$. The existence of this procedure is equivalent to $`\mathrm{SAT}\in\mathsf{RP}`$ or $`\mathrm{SAT}\in\mathsf{BQP}`$, respectively.

* Draw and test membership in $J$. Success is at least $0.9-o(1)$ on YES and impossible on NO. The finitely bounded small lengths can be handled by enumeration. The lower direction also works within the same variation distance of **any** law on $I$ with min-entropy at least $`\log_2|\mathcal R|-0.0004N`$, by the two decline bounds. This requires no lift from the sampler.
* Conversely use [uniform generation on a polynomially verifiable support](exact-physical-sampling-from-a-bounded-error-sat-decision.md) on $J$, under the corresponding decision hypothesis. Even the bounded trial of [Bellare, Goldreich and Petrank, Theorem 3.1](https://cseweb.ucsd.edu/~mihir/papers/ug.pdf#page=7) suffices. Amplify each simulated oracle query so the probability of any error is below $1/100$, and repeat a fixed number of trials to bound failure by another $1/100$. Enforce the cap and return any address at timeout. Uniform on $J$ differs from uniform on $I$ by exactly the displayed missing fraction. This direction uses no efficient test on the remaining addresses and makes no claim about exact uniform sampling on $I$.

This equivalence also holds if only the weaker high-entropy target above is required, because uniform on $I$ is eligible for large inputs. Under the external hypothesis $`\mathsf P=\mathsf{BQP}`$, constructing the quantum sampler would imply $`\mathsf P=\mathsf{NP}`$. The list decoder supplies the verifier, with no method here to generate its inputs efficiently from the matrix alone.

## Checks and limits

[Binary lists](../experiments/deterministic_tensor_lists_for_affine_prism_votes.py) and [tests](../experiments/check_binary_tensor_lists_with_anchors.py), signed fb3116ef, use the earlier [field kernel and power-series root routine](../experiments/weak_literal_advice.py). Six finite Hasse interpolations recovered their true messages. At the two-bit Hadamard base, two tensor axes and 65,536 hard binary centers plus 1,024 mixed erasure centers, the decoder agreed with exhaustive lists after 532,575 anchor branches.

[Field reader](../experiments/field_anchors_for_incident_prism_lists.py) and [physical test](../experiments/check_field_anchors_on_tied_prism_rows.py), signed 8afdf877, use the same threshold and literal lift checker as [3f2ec06e](../experiments/decode_affine_prism_by_all_incident_lines.py). Run both tests with Python 3 and NumPy. The full two-axis evaluation at $Q=4$ survived an arbitrary last field argument in each of 96 tests with cost 13 on the other three columns. Field test parameters are finite controls, separate from the large-field asymptotic estimates.

For the literal matrix shorten just the first axis to the four binary forms $x$ on two bits. The second axis is still evaluation at $z$ in the four-element field. The table is $`x^\top T(1,z)^\top`$ for a binary two-by-two matrix $T$. Pin zeros and link successive ones of the output for the identity matrix, giving a single nonzero legal dense direction. Keep all line origins, directions and four polynomial arguments, two sampled slots per line, all final forms and 512 chain copies. Both original signs use all 3,144,952 ternary rows, with delay 393,119.

* Tying exactly half the copies on the 1,056 nonzero positions for the matrix with only bottom-right entry one erases six table positions. This rank-one direction violates the physical homogeneous checks. Elimination with all surviving point values fixed can recover the unique legal completion. The old strict product test declines because the erasures cover a nonzero word. The list reader verifies both signs at weights 270,337 and 270,338.
* Change all copies of another 132 positions. A single untied table value now has the same gap as every uninjured value and is wrong. Pinning all surviving field values gives no solution. Filling the erasures in the fully expanded binary word by all zeros or all ones costs 12 or 16 errors against distance 12, outside the scaled list guarantee. Sorting instead by the last field argument gives 1, 4, 4 and 4 options. Two tables interpolate from surviving positions. Only one gives a legal homogeneous direction. The actual syndrome entry verifies the marks at weights 337,921 and 337,922. Both controls change a free dense copy to require a nonzero correction.

[Lean position charge](../lean/PrismFieldAnchors.lean), signed a563b3c6. In a fresh directory run `LEAN_PATH=. lean --trust=0 -DwarningAsError=true -o NAME.olean NAME.lean` with Lean 4.19.0 on `PrismSyndromeAnchorFilter` and `PrismFieldAnchors` in order. `charge` and `recover` use only `propext` and `Quot.sound`. These declarations take the binary survival counts, the cost per contaminated position, true compatibility and the polynomial root cap as hypotheses. Field interpolation, slot exchange, physical costs and the complexity reduction are separate mathematical arguments.
