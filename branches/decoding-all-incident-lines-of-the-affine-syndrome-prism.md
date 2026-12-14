# Decoding all incident lines of the affine syndrome prism

Keep [the affine SAT encoder and its full regular print](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md) at **one fixed** positive entropy loss parameter. There is a deterministic polynomial reader for the protected bit whose error on uniform distinct reached syndromes is exponentially small. This holds for every generated instance with the protected-bit promise. The exponent depends on the fixed parameter. At the one-percent setting, with tensor order 20, the error is at most $`2^{-0.00025833N}`$ for all sufficiently large $N$. The same bound holds on physical schedules drawn uniformly from the short ball or its outer shell. The associated reversible phase switch works with an untouched reference.

There are growing inputs at this setting on which this reader misses a fraction at least $`2^{-0.00026956N}`$ of the reached set. It can be forced to decline on both arms of a coherent caller with a relative sign, even if the direction used to force the decline violates the original equations. The gap between this particular algorithm and acquiring the sign on worst-case legal inputs remains open. The conditional objective under $`\mathsf P=\mathsf{BQP}`$ still needs such a transfer or another argument.

## Input and the two decoding steps

The algorithm gets the public generator parameters, original ordering, matrix $M$ and one binary syndrome $s$. It can regenerate the layout. No schedule, error locations, orientation, real selection or oracle is supplied. Write $N$ for the number of physical bits, $t=N/8$ for the delay and $p$ for the mark. The reached set consists of all $Me$ for $`|e|\le t`$. At protected steps these words all give the same $`e_p`$ within each syndrome. Every output other than a decline is verified by producing a physical word, checking all $N$ equations and its weight. A decline returns zero.

As in [the cubic reader](the-protected-phase-on-uniform-reached-syndromes.md), solve $Mz=s$ with the two identical columns of each tap pair and the circulant minimized separately. For any short $e$ at $s$ the homogeneous difference $z+e$ has one dense word in the allowed tensor space. Each present dense bit repeats in $k$ positions of its own chain, and all omitted forms vanish. On a chain guess the majority of $z$ and take as confidence the absolute vote margin divided by $k$. Try every common threshold starting at zero, erasing all ties and margins at most the threshold. Keep omitted bits zero. Decode the partially erased dense word as below. For each proposed dense direction, check that its canonical lift is homogeneous. Add the lift to $z$ and verify. For the true direction this succeeds, since the two cores, all running parities, taps and repeated coordinates then agree with $e$, up to the independently minimized pair and pad choices.

The change in the dense decoder is at overlapping lines. The [sampler distance construction surveyed by Dinur et al.](https://www.cs.tau.ac.il/~amnon/Papers/DHLKT.Soda18.pdf#page=3) collects symbols into tuples. We use the given affine tuples, including zero directions and repeated slots, with a direct second-moment estimate. No extra level of a double sampler is available. Reuse [Forney generalized minimum distance decoding](https://www.cambridge.org/core/books/abs/introduction-to-coding-theory/concatenated-codes/3FB061515D84EE99CA6AE0290BF34161) and the [product and Berlekamp–Welch implementation](the-protected-phase-on-uniform-reached-syndromes.md#decoder-cost). Throughout, cost is twice the number of errors plus the number of erasures.

With $L$ labels and order $d$, the ordinary tensor before the last binary form gives a table $W$ of field symbols on $`V=\mathbb F_Q^{2d-1}`$. Put

```math
 a=(63/128)^d,\qquad \delta=2a,\qquad
 D_*=\frac{Q-m+1}{2Q},\qquad B=Q^{4d}.
```

Here $m$ is the number of sampled slots and $`Q\ge64\max(L,m)`$. The ambient table code has relative distance at least $`\delta`$. Its last axis is evaluation of a binary-coefficient polynomial of degree below $L$, with distance $Q-L+1$. Every other paired axis uses evaluation and all binary forms, distance $(Q-L+1)Q/2$, in parallel on the bits of the remaining field symbols. A field-symbol erasure or error pays for any one bit. Decode each bit column, reassemble and check total symbol cost. The product decoder thus works below relative cost $`\delta`$, with the actual product distance used if stronger. The ambient product need not impose symmetry, compatibility or normalization.

For every ordered pair $u,v$ read a binary row of $Q^2$ positions, the evaluations at all field points of

```math
 \sum_{j=0}^{m-1} X^j W(u+c_jv)
```

followed by all binary forms. Decode the row below cost $`D_*Q^2`$ using **field** coefficients. A decoded polynomial has confidence $`g=1-\text{cost of guess}/(D_*Q^2)`$. Abstentions have zero confidence. Give every slot's inferred coefficient that much weight at its point. For the proof put $Z$ equal to the true row cost divided by $`D_*Q^2`$, capped at two. At each slot the charge is $1-g$ for a correct estimate, $1+g$ for a wrong estimate and one for abstention. This is at most $Z$, since a wrong polynomial and the true one together incur cost at least twice the row distance. This statement also covers a wrong polynomial agreeing on a particular coefficient.

Normalize each point's symbol scores by the full incidence count $`m|V|`$. Take a largest score and its gap $b$ above the runner-up, allowing zero scores. With $`\mu`$ the point's mean incident $Z$, the charge $c=1-b$ if right and $1+b$ otherwise satisfies $`c\le\mu`$. Indeed if the total score is $T$ and the true score is $w$, the average slot charge is $1+T-2w$. When right, $T-w$ includes the runner-up. When wrong, $T-w$ includes the winner and the runner-up is at least $w$. Ties cost one. Sweep the common gap threshold starting at zero and decode the resulting table for each cut.

## How many line costs can be charged twice?

Take any $`\tau`$ with $`0\le\tau<1`$ and $`\tau^2\ge2(m-1)\delta(1-\tau)`$. The dense decoder includes the true word in its proposals at relative cost strictly below

```math
 \lambda=(1-\tau)m\delta D_* .
```

In fact $`\rho=\mathbb E Z\lt m\delta(1-\tau)`$. Let $S$ be the points with $`\mu>\tau`$, let $`s_0`$ be their fraction, and let $X$ count slots of a uniform line lying in $S$. The enumeration gives $`\mathbb E X=ms_0`$ and $`\mathbb E X(X-1)=m(m-1)s_0^2`$ by pairwise independence. Since $`Z^2\le2Z`$ and $`(X-1)_+^2\le X(X-1)`$, Cauchy–Schwarz gives

```math
\begin{aligned}
 m\,\mathbb E_{\rm point}(\mu-\tau)_+
 &=\mathbb E[ZX]-\tau ms_0\\[0pt]
 &\le \rho+\sqrt{2\rho m(m-1)}\,s_0-\tau ms_0
 \le\rho .
\end{aligned}
```

Now consider just the gap cuts in $`[0,1-\tau)`$. With a uniform cut the point cost has expectation at most $`(c-\tau)_+/(1-\tau)`$, truncated above by two. This follows by retaining the point with probability $`\min(1,b/(1-\tau))`$. The expected table cost fraction is below $`\delta`$. One tried threshold therefore works. Distinct proposals cannot both have cost below $`\lambda`$ on the dense input. A table difference has support fraction $`p_0\ge\delta`$. Its nonzero rows occur with probability at least $`mp_0/(1+(m-1)p_0)`$ by the same two moments and Cauchy–Schwarz. Multiply by $`D_*`$ and use $`\tau\ge(m-1)\delta/(1+(m-1)\delta)`$. The physical reader also verifies extra proposals outside the radius.

All confidence sweeps use sorted integer margins with a common denominator at the given step. At each nested product the threshold cost is polynomial, with fixed depth for fixed $d$. Including the public elimination, field operations, time to name every slot and verification of each lift gives a deterministic polynomial clock in $N$. Validate sizes and bound the loops on arbitrary inputs. The two continuous thresholds used in the analysis require no gate precision or randomness.

## Cost of failing every physical threshold

Take $n=N-G$ for distinct syndromes, deleting one identical column in each of $G$ pairs. As in [the arbitrary-pair count](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#the-quotient-and-the-two-ball-calculation), this preserves the reached set, and at most $`2^\ell`$ reduced words give any one syndrome, with $`\ell=L^d+2`$. For uniform physical schedules instead take $n=N$ and $`\ell=0`$, counting schedules directly. Define

```math
 q=t/n,\qquad \theta=kB\lambda/n,\qquad
 u=\frac{q-\theta/2}{1-\theta},\qquad
 F(q,\theta)=h(q)-\theta-(1-\theta)h(u).
```

Here $h$ is binary entropy. We have $`0\lt u\lt q<1/2`$ since $k=B^2$, $N=kB+8D$ with $`G\le D`$, and $`\lambda\le m/2^d\le1/128`$. The fraction of wrong answers is at most

```math
 (n+1)\,2^{\ell+B\log_2(k+1)-n F(q,\theta)}.
```

To see the improvement over counting individual wrong majorities, let $`z_i`$ be the error fraction of a fixed short representative on chain $i$. Its margin is $`|1-2z_i|`$ independent of the translated bit. Write $`D_2`$ for binary relative entropy in bits. Consider a common random confidence threshold with chain confidences clipped from $`C|1-2z_i|`$ to one, where

```math
 C=\frac{\log_2((1-u)/u)}{2 D_2(1/2\Vert u)}.
```

Every resulting erasure pattern is tried. At a cut uniform in $`[0,1)`$, the expected chain cost is $`1+C(2z_i-1)`$ clipped to $`[0,2]`$. The unclipped expression is the tangent at $1/2$ to $`D_2(z_i\Vert u)/D_2(1/2\Vert u)`$. Convexity and nonnegativity bound the clipped cost by the same ratio. Omitted forms contribute zero. Failure forces every threshold to cost at least $`\lambda B`$, whence

```math
 \sum_i k D_2(z_i\Vert u)\ \ge\ kB\lambda D_2(1/2\Vert u).
```

Under independent Bernoulli $u$, any fixed vector of chain counts has probability at most two to the negative left side by the binomial entropy bound. All other coordinates are free in this estimate. There are at most $(k+1)^B$ count vectors. Each word in the ball has probability at least $`u^t(1-u)^{n-t}`$. Divide the resulting count by the shell lower bound $`2^{nh(q)-\ell}/(n+1)`$, using

```math
 \theta D_2(1/2\Vert u)-D_2(q\Vert u)=F(q,\theta).
```

Every erroneous syndrome has a bad representative in the reduced ball. The same calculation with physical length bounds either the ball or the shell directly.

## Control and reference

Use reversible evaluation, apply the sign and uncompute. Under a syndrome-basis min-entropy deficit of $r$ bits from the uniform reached law, multiply the distinct-syndrome bound by $2^r$. Twice the square root of this result bounds trace distance for the private switch, with all reference registers and every continuation, by [purification and the Walsh representation](the-protected-phase-on-uniform-reached-syndromes.md#private-phase-and-coherent-inputs). The class-zero switch is exact. For the [one retained caller](one-coherent-caller-for-an-exponentially-accurate-private-prism.md), orthogonal schedule ranks give the physical bound directly. The dyadic filler at the last pad position contributes no error since the correct protected bit is zero and the default is zero.

Choose a fixed rational upper approximation to the smaller nonnegative solution of $`\tau^2=2(m-1)\delta(1-\tau)`$, for example the dyadic returned by `proved_rate` at $Q=64m$ (a numerical call only). As $L$ grows, the limiting guaranteed exponent is

```math
 c_{\rm read}=F(1/8,(1-\tau)ma).
```

The $O(B^2)$ core overhead and $`O(B\log B+L^d)`$ counting terms are sublinear. At $d=20$, $m=649$, this exceeds $0.00025833617$. Thus a deficit of $0.00025N$ leaves exponentially small trace error. The uniform caller itself has trace error at most $`2^{-0.00012916N}`$ eventually. For comparison the arbitrary-pair lower on the limiting entropy cost of a normalized shift uses $ma/(1+2(m-1)a)$ at $Q$ tending to infinity and gives $0.00026930903$ or better. Neither quantity proves that the reader handles the actual pair. The earlier selected arms have limiting deficit $`h(1/8)-h(1/8-m/2^d)<0.00174010`$. In particular a demand for trace exponent above $0.00087005$ on the same retained caller suffices for the [conditional SAT extraction](one-coherent-caller-for-an-exponentially-accurate-private-prism.md) by its square-root projection estimate. This reader does not claim that exponent.

## A legal input on which the erasure sweep always declines

Take **any nonzero ambient** table word $`W_0`$ and its sampled binary output $`C_0`$. On every position of its support tie exactly half the $k$ copies, independently choosing which half. The error vector can be arbitrary elsewhere subject to the delay. The canonical representative used by the algorithm can only flip whole chains relative to this vector. Therefore those ties occur regardless of its choice.

Every line meeting the support of $`W_0`$ has at least $`Q^2D_*`$ erased bits, since its polynomial for $`W_0`$ is nonzero. Such lines always abstain. Every point with $`W_0`$ nonzero thus has gap zero, so the outer word has erasures covering a nonzero word. Its strict distance test cannot pass. More erasures at either sweep retain the obstruction. No equation about compatibility of $`W_0`$ was needed.

There is a public growing choice with $`|C_0|/B\le ma+o(1)`$. Approach $L/Q=1/64$ from below, for example by adding independent input variables in the protected SAT construction. Each adds its two labels and preserves a forced input. If unused variables are removed, disjoint clauses on fresh variables instead have fixed label increment. Choose a binary scalar polynomial with $`L-O(\log Q)`$ distinct roots by accumulating whole squaring orbits until the next orbit would raise the degree to $L$ or more. Each orbit has size at most $`\log_2 Q`$, and the product of the monic linear factors has coefficients fixed by squaring. Use its order-$`d`$ tensor. The fraction of nonzero field symbols is twice the $`d`$th power of the scalar binary weight fraction, hence $2a+o(1)$. Union bound over the slots and pay half for the last binary form. These choices can all be generated in polynomial time.

Put $`J=k|C_0|`$. In either length $n$ reserve two positions outside the repeated chains, the mark and a pad bit, using exactly one under a fair control. Use weight $t-1-J/2$ in the remaining $n-J-2$ positions outside these chains. This is feasible for large instances since $`J/n\le ma+o(1)<1/4`$. The number of choices at each control is

```math
 \binom{k}{k/2}^{|C_0|}
 \binom{n-J-2}{t-1-J/2}.
```

The logarithm is $J+(n-J)h((t-J/2)/(n-J))-o(N)$ by the mode bound and $`B\log(k+1)=o(N)`$. Even restricting each factor separately to the first power-of-two many strings costs at most $B+1$ bits. In reduced length each syndrome loses at most $`\ell=o(N)`$ bits by multiplicity. The mark-one branch consists entirely of errors. Thus at either length the uniform bad fraction is at least

```math
 2^{-N(F(1/8,ma)+o(1))}.
```

This uses monotonicity of $F$ in its second argument. At order 20 the exponent is below $0.00026955214$. This lower bound concerns the stated reader only.

For an efficient hostile caller, keep the power-of-two ranks and the control, unrank in reduced length and query the physical schedules in order. The two branches differ by exchanging the mark and pad bit. The syndrome min-entropy loss is at most $N F(1/8,ma)+o(N)$. In class one request the whole file and cancel its characters on the retained records as in [the earlier majority attack](the-protected-phase-on-uniform-reached-syndromes.md#a-matching-exponent-for-this-reader). Every history got default zero, so the residual relative sign is negative in place of positive. A final Hadamard distinguishes with certainty. For the uniform physical caller the same cancellation leaves a pure rank vector with just the erroneous history phases reversed, independent of the classical file. With error mass $b$ its trace distance from the ideal vector is $`2\sqrt{b(1-b)}`$. This also handles the dyadic variant, where valid ranks retain at least half the mass.

## Verification

* [Decoder](../experiments/decode_affine_prism_by_all_incident_lines.py) and [field interpolation](../experiments/majority_on_uniform_reached_regular_syndromes.py), signed 3f2ec06e. The previous binary-coefficient caller still checks the same alphabet. In the [new checker](../experiments/check_incident_affine_prism_votes.py), signed 1a16f4ac, the complete regular example is the reduced four-element field fixture of [the overlap test](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md), with 3,354,616 ternary checks, 512 copies and delay 419,327. The finite kernel is generated by the constant-one field table. The ambient reader allows all field constants. This exercises the physical equations separately from the growing SAT parameters.
* With 64 injured lines, a four-point subspace loses the raw vote 12 to 20 and wins the weighted comparison 72 to 40. On the physical input, 80 injured lines at weights 163,842 and 163,843 give verified answers zero and one at the first cut. Unweighted voting declines at all three cuts. Weights 263,170 and 263,171 require the second physical cut to return the two correct words. Ties on all 1,536 changed positions at weights 393,218 and 393,219 force three declines per input. Every test includes a tap-pair error and a pad error.
* Python 3 with NumPy also checks 262,144 excess bounds, 384 line interpolations with unrestricted field coefficients, eight order-two tensor trials at cost 6,638 on 65,536 positions, four orbit polynomials and exact rational exponent enclosures. The arithmetic checks use orders 14, 15, 20, 26 and 44.
* [Finite incident charge](../lean/PrismIncidentCost.lean), signed deac8ae6, proves `charge` for nonnegative costs scaled with the threshold to a common integer denominator. Its numerical hypothesis is the cap times the total cost times the second factorial moment sum bounded by the squared threshold times the squared hit sum. The moment identities, field decoder, tilted count and circuit transfer are separate mathematical arguments. In a fresh directory with Lean 4.19.0 run `LEAN_PATH=. lean --trust=0 -DwarningAsError=true -o NAME.olean NAME.lean` in order on `PrismSyndromeAnchorFilter`, `PrismLineSample` and `PrismIncidentCost`. All four new declarations used only `propext` and `Quot.sound`.
