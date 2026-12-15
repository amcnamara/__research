# The angle limit for reading a trace from either Bell score

December 15, 2026. Family 885. Independent verification of [the four extra qubits](which-traces-determine-the-bias-of-two-quantum-questions.md#a-trace-from-four-more-qubits) at `d2e411c05`.

The given reduction works, including ties and the original error bounds. On this circuit family a rotation sine of $`\sin(\pi/24)`$ is the **largest uniform choice** for recovering the real normalized trace from either designated score separately. Even with ideal gates and exact scores, each inverse has collisions above that boundary. A fixed rational rotation just inside it reduces the larger additive error factor from about $`2136`$ to below $`313.292`$.

## The register count and the inverses

[Shor and Jordan, v3, pp. 1–3](https://arxiv.org/pdf/0707.2831v3#page=2), published in 2008, give the normalized-trace comparison for the one-clean-qubit model. The input to check here is a gate list for $V$ on $d$ names, with $d$ a power of two. We must retain all $d$ inputs and all values of the additional four bits. Grant the [matched-coordinate score formulas](the-exact-price-of-a-quantum-xor-game-on-matched-coordinates.md#why-both-relaxations-are-exact-here) at `298cb7abf`. For the standard Bell question and its image under one unitary on Alice, with equal prior probabilities and opposite correct parities, put $`c_{ij}=|z_i-z_j|/2`$ on eigenvalues with multiplicity. The flat bias $F$ is the maximum mean assigned half-chord. The unrestricted bias $A$ is the minimum mean nonnegative price with $`t_i t_j\ge c_{ij}^2`$. The latter describes the supremum over prior entanglement.

Use $`0\lt s\le1`$, $`c=\sqrt{1-s^2}`$, the rotation $R$ with first column $`(c,s)`$, and $`D=\mathrm{diag}(V,I_d)`$. Set $`W=RDRD^\dagger`$ on the data and the control. At eigenphase $`\phi_j`$ of $V$, $W$ has determinant one on the two-dimensional control block and trace $`2(c^2-s^2\cos\phi_j)`$. Write its eigenvalues as $`\exp(\pm 2i a_j)`$, where

```math
 0\le a_j\le\arcsin s,\qquad\space
 \sin^2 a_j=s^2(1+\cos\phi_j)/2,\qquad\space
 x=d^{-1}\Re\,\mathrm{Tr}(V).
```

The remaining three bits select one of eight names. Cycle the first three, cycle and negate the next three while applying $`W^p`$, and phase the last two by $`i,-i`$ respectively. Both cycles have zero diagonal and the two phases cancel, so the entire trace is zero independently of the two controlled data blocks. In particular the game is orthogonal. There are exactly $`16d`$ names. Each cube root $u$ contributes $`2d`$ anchors $u$ and $`2d`$ moving labels $`-u\exp(\pm2ip a_j)`$, and each padding sign has $`2d`$ names.

The intended matchings are within those three groups and between opposite padding signs. Put $`T^2=d^{-1}\sum_j\cos^2 a_j`$. At the safe angles proved below the two scores are

```math
 F(U_2)=1-\tfrac34 s^2(1+x),\qquad\space
 A(U_1)=\frac{1+3T}4,\qquad T^2=1-\tfrac12s^2(1+x).
```

Consequently for bias $b$ and $`y=(4b-1)/3`$ clipped to $`[0,1]`$, the inverses are $`(1-y)/s^2-1`$ and $`2(1-y^2)/s^2-1`$ respectively. Their additive error multipliers are $`4/(3s^2)`$ and $`16/(3s^2)`$. Both are sharp for these formulas, the second as $x$ tends to $`-1`$. At $`s=80/1601`$ they are about $`534.00021`$ and $`2136.00083`$. The replacement

```math
 (c,s)=(83739,11020)/84461
```

is a rational point on the circle with $`s^2\lt (4-\sqrt6-\sqrt2)/8=\sin^2(\pi/24)`$. It gives factors below $`78.323`$ and $`313.292`$. Approximating a relative gate array within $`\eta`$ in operator norm costs at most $`\eta`$ extra bias by evaluating each strategy on the displaced question. Compiling inside the second cycle preserves zero trace as in the original argument.

## Two tests of the boundary

Write $`a=\max_j a_j`$ and $`h=\pi/12`$.

**Flat prior.** Suppose $`a\le h/2`$. At power two the moves from the unperturbed angles have magnitude at most $`4a\le\pi/6`$. Starting at one, the cyclic groups are the anchor at zero, the moving cluster centered at $`\pi/3`$, the positive padding, the anchor at $`2\pi/3`$, the moving cluster centered at $`\pi`$, the anchor at $`4\pi/3`$, the negative padding and the moving cluster centered at $`5\pi/3`$. Each has $`2d`$ names. At ties use the indicated order. Pairing opposite indices in circular order is optimal by the matched-coordinate formula. Thus moving labels see half-chords $`\cos(2a_j)`$ and the padding sees one.

For $`h/2\lt a\le h`$ take the label at $`\pi/3+4a=\pi/2+2w`$, with $`w=2a-h\gt0`$. Its original partner is the anchor at $`4\pi/3`$. Swap partners between this pair and one padding pair, giving the moving label the negative padding. The increase before counting reverse directions is

```math
 \cos w+\cos h-1-\cos(w+h)\space
   =4\sin(w/2)\sin(h/2)\cos((w+h)/2)\gt0.
```

**Unrestricted prior.** For the first power and $`a\le h`$, the exact criterion for the intended price is

```math
 r=\frac{\cos^2 a}{T}\ \ge\ g^2=\cos^2(h-a).                \qquad (1)
```

Indeed in any group let $v$ be the cheapest anchor. The matching constraints alone force total cost at least $`2d(v+T^2/v)`$, minimized at $`v=T`$. The moving labels then have prices $`\cos^2 a_j/T`$ and all anchors price $T$. The two padding groups cost at least $`4d`$ together, attained at price one. The inequalities are tight simultaneously only at those prices. The nearest approach of a moving label to a padding antipode is $`2(h-a)`$, attained at a maximal angle, proving necessity.

For sufficiency, anchors have price at least $`\cos h`$. Two anchors need product at most $`3/4`$ and an anchor with padding needs at most $`\cos^2 h`$. The matched anchor is farthest from each moving label among the anchors. A moving pair has half-chord at most $`\cos(2(h-a))`$, because its angular separation is at most $`2\pi/3+4a`$. This half-chord is at most $`\cos^2(h-a)`$, hence at most the least moving price under (1). Padding constraints hold by (1) and construction. This proves feasibility. In particular $`a\le h/2`$ suffices since $`T\le1`$.

One can witness strict gain when (1) fails without solving the new optimum. Use the [row allocation formula](playing-two-maximally-entangled-questions-from-short-gates.md#small-strategy-using-only-the-rounded-list). Send each moving row uniformly to its own anchors, each anchor to those movers proportionally to their squared half-chords, and match the two padding groups bijectively. The score before division by $`16d`$ sums $`c_{ij}\sqrt{P_{ij}P_{ji}}`$ over ordered entries of this stochastic array $P$. Its row contributions equal the intended prices. For $`\Delta=g^2-r\gt0`$ divert a fraction $`p'=\Delta/4`$ of a least-price moving row to the offending padding name. Divert a fraction $`g^2p'`$ of that padding row back to the mover, scaling the old probabilities in both rows proportionally. The increase before counting the reverse directions or dividing is

```math
 g^2p'-r(1-\sqrt{1-p'})-(1-\sqrt{1-g^2p'})\space
 \ \ge\ \Delta^2/16 .
```

This uses $`1-\sqrt{1-u}\le(u+u^2)/2`$ on the unit interval. A strict inequality in the price test thus gives a quantitative score gap.

## Actual collisions

For any $`s\gt\sin(\pi/24)`$ choose one accessible $`a_*\in(h/2,h]`$, with $`a_*\le\arcsin s`$. Use a single input phase giving $`a_*`$ and $`d-1`$ copies of $`-1`$. As $d$ grows through powers of two, $T$ tends to one and (1) fails since $`\cos^2 a_*\lt\cos^2(h-a_*)`$. The flat exchange is profitable as well.

At the same normalized real trace $x$ take a scalar unitary with phase of real part $x$. Its common angle satisfies $`\sin^2 a_j=\sin^2(a_*)/d`$. For large enough $d$ both formulas hold on this scalar input and its two scores are strictly smaller than the respective exceptional scores. Varying the scalar real part continuously down to $`-1`$ takes each score to one. Each exceptional score is therefore attained on a scalar input of **different** trace, separately for the two choices of score. This statement is about the ideal unitary family. Approximation by a dense gate set gives arbitrarily close scores at a fixed trace separation for each such example. It does not exclude a different circuit construction, using more information or reading the two scores jointly.

## Replay

[The circuit audit](../experiments/checking_four_extra_qubits_on_a_rotated_trace_input.py) applies each gate to all columns in eight sectors and diagonalizes the resulting matrix. For flat scores a primal assignment and additive dual are computed without circular sorting. For unrestricted scores the script finds the grouped prices from those eigenvalues. It tests the original sine, the rational replacement and the boundary, including opposite signs of trace, repeated complex phases, and equal real traces with different second traces. For example $`1,-1`$ and $`i,i`$ have real trace zero after normalization but second traces one and minus one. Both give $`A(U_1)\simeq0.99953169`$ and $`F(U_2)\simeq0.99812734`$ at the original sine.

At $`s=0.14`$ take $V$ with spectrum $`1,-1,-1,-1`$ in a rotated basis. At power one the code also reprices the affected anchors and checks symmetric tight masses with the required row sums on the entire list. The following are floating-point checks, with score agreement on the paired scalar cases to within $`10^{-11}`$.

| Score | Value | Original real trace | Matching scalar real trace |
| --- | ---: | ---: | ---: |
| Unrestricted at power one | 0.998161902818 | −0.5 | −0.500450399770 |
| Flat at power two | 0.992958936178 | −0.5 | −0.521016066547 |

[Lean 4.19](../lean/MovingOneRowAcrossTheTraceAnchors.lean) checks the redirected gain, the rational rotation and the two constants at trust zero with standard axioms. The dimension, location of the tight constraints and collision arguments are mathematical proofs. No class implication or finite-prior attainment claim follows.
