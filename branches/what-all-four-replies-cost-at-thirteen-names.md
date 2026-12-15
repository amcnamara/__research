# What all four replies cost at thirteen names

December 15, 2026. This part of the [NAMES review](../metrics/proof-reviews.md#does-the-two-way-converse-improve-published-mathematics) follows reconciliation with [the original proof, equations (3), (6) and (7)](https://github.com/amcnamara/__research/blob/b7bf3bd11dc01856ef799a4900055daf215f80b0/branches/comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md#an-order-bound-and-a-sharper-scalar-test). The starting point is that proof's harmonic bound. The extra constraint is normalization over **all** Alice reply strings. The [earlier independent check](the-cost-of-two-distinct-replies-at-thirteen-labels.md) used two of them and required no false positives. Both sorts of errors are allowed here.

## Result

Bob answers equality on a fixed list of $N$ known labels. Keep the original finite-dimensional protocol assumptions, including unrestricted finite prior entanglement, independent of the two private labels, and a fixed public schedule with no free messages. For the products of transmitted dimensions from Alice and from Bob write $K$ and $U$ for **their squares**, respectively. Let $`K,U\ge4`$. Write

```math
L=U(K-1),\qquad
s=\mathbb E_i P_{ii},\qquad b=\mathbb E_{i,j}P_{ij},
```

where $`P_{ij}`$ is the chance of answering yes, and in $b$ the labels are independent and uniform. Then

```math
b\ \ge\ \frac{s^2}{L+s}
          +\frac{s^4}{L(L+s)^2} . \qquad (1)
```

The first term is the parent's equation (3). The second is positive whenever $`s\gt0`$. At $`N=L+1`$, let $e$ denote the average false-positive rate over ordered unequal pairs. A second calibration gives

```math
1-s+N e\ \ge\ \frac1{L^2}. \qquad (2)
```

Consequently, when Alice and Bob each send **one qubit**, $`L=12`$ and $`N=13`$, their error on an equal or unequal pair with equal prior probabilities is at least

```math
\frac{1-s+e}{2}\ \ge\ \frac1{3744}.
```

This is the score of choosing a uniform distinct pair and giving each party an independent uniform member of that pair. The bound holds even if their laboratory dimensions grow without limit across a sequence of protocols. With no false positives the mean false-negative rate is at least $`1/144`$. There is no assertion of sharpness. For example the perfect twelve-label protocol extended by giving two labels the same name has balanced error $`1/156`$ at thirteen. Exactly two ordered unequal pairs then collide.

## Keep all replies when guessing feedback

Teleport every message with fresh shared pairs. Fix one string of all Bob's teleportation letters and feed it to Alice as her incoming messages. On input $i$ she can now perform her operations without receiving anything and send the entire string $m$ of her own letters, with $K$ possibilities. Bob, on label $j$, runs his original side in order, using the corresponding prefixes of $m$. He reports yes only if his own letters exactly match the guess and he gets yes in the original protocol.

For each fixed complete transcript these local branch maps give the joint probability in the actual interactive execution. One may commute operations on separate registers after all classical letters are fixed. No commutation of operations in one laboratory is needed. Each actual transcript has probability $`1/(KU)`$ and preserves the ideal output law by the Bell contraction in the [two-reply check](the-cost-of-two-distinct-replies-at-thirteen-labels.md#closest-inequality). Summing the $K$ transcripts matching the fixed guess therefore gives $`P_{ij}/U`$. This works for any order.

Let $w$ be the unit initial vector after purification. Let $`A_{im}`$ be Alice's positive effect for sending string $m$ on label $i$, and $`B_{jm}`$ Bob's positive effect for a yes on this simulation. Each is at most identity and they act on separate factors, with identities implicit. In particular, $`\sum_m A_{im}=I`$ for every $i$. Write

```math
F_m=\mathbb E_i A_{im},\qquad
G_m=\mathbb E_j B_{jm},\qquad
H_m=\mathbb E_i A_{im}B_{im}.
```

Use angle brackets for the expectation in $w$. The identities are

```math
\sum_m F_m=I,\qquad
\sum_m \langle H_m\rangle=s/U,\qquad
\sum_m \langle F_mG_m\rangle=b/U . \qquad (3)
```

The following argument needs only (3), the effects and their cross-party commutation. In particular it works on one-way classical messages with $K$ possible values by setting $`U=1`$, subject to the scalar conditions on $t$ below.

## The scalar remainder

Fix a message and omit its subscript. Take $`0\lt t\le1/8`$. We have $`0\le H\le F,G`$. Although $H$ need not commute with either, the two means $F$ and $G$ commute. At a joint spectral pair $`f,g`$ put

```math
D=f+(1-t)g,\qquad k(f,g)=\frac{(2-t)fg}{D}
```

with value zero at zero denominator. The parent's harmonic comparison gives $`H\le k(F,G)`$. For clarity, split a vector into parts $x$ and $y$ by the joint spectral weights $`(1-t)g/D`$ and $`f/D`$, assigning the common kernel to either. Cauchy in the seminorm from $H$ bounds its squared norm on the sum by

```math
\frac{2-t}{1-t}\langle x,Fx\rangle+(2-t)\langle y,Gy\rangle.
```

This gives the stated function. The spectral operations are immediate for finite matrices. With commuting bounded positive effects on a Hilbert space the same proof uses the joint spectral measure, with bounded weights and the same choice on the common kernel.

Here is the extra loss used in place of the parent's pointwise nonnegativity test.

```math
 fg+t^2(1-f)-t(2-t)k(f,g)
 \ \ge\ \frac{t^2}{(1-t)^2}(1-f)(f-t)^2 . \qquad (4)
```

For $`D=0`$ this follows from $`t\le1-t`$. Otherwise write $`f=t y^2`$, $`g=t z`$ with $`y,z\ge0`$, $`d=y^2+(1-t)z`$. Multiply the difference of the two sides by $`(1-t)^2 d/t^2`$. The result has the following two expansions.

```math
\begin{aligned}
&(d-(2-t)^2)y^2 z(1-t)^2
  +(t y^2-1)^2(t y^2-2t+1)d,\\[0pt]
&(1-t)y^2(d-(2-t)y)^2 + d(y-1)^2
\big[t^3y^2(y+1)^2+y(2-y)\\[0pt]
&\hspace{95pt}{}+t((1-t)y^2-4y+5)+1-7t\big].
\end{aligned}
```

For $`y\ge 2-t`$ the first expansion is nonnegative. Below that threshold the second is, since $`1-t\ge4/5`$ and $`4y^2/5-4y+5=(2y-5)^2/5`$.

## The means cannot all lose zero

Put $`u=1-(K-1)t`$, require $`2Kt\le1`$ and set

```math
W=\sum_m (I-F_m)(F_m-t I)^2,\qquad
V=\sum_m F_m(F_m-u I)^2 .
```

For each fixed $c$ and vector $x$, sum $`F_c^{1/2}(F_m-tI)x`$ over $`m\ne c`$. The sum is $`F_c^{1/2}(uI-F_c)x`$. Bounding its squared norm by $`K-1`$ times the sum of squared norms, then summing over $c$, yields

```math
V\le(K-1)W.
```

Indeed in the double sum the middle factor for each $m$ becomes $`\sum_{c\ne m} F_c=I-F_m`$. This step works for noncommuting Alice means. Adding $W$ cancels the cubics and gives

```math
\begin{aligned}
K W &\ge W+V\\[0pt]
&=(2Kt-1)\sum_m F_m^2+
 \big(-2t+(K-1)t^2+u^2\big)I\\[0pt]
&\ge K(K-1)t^2 I .
\end{aligned}
```

The last inequality uses $`\sum_m F_m^2\le I`$ and the sign of the coefficient. Thus (4) has a uniform positive total loss. Summing its expectations over all messages and applying (3) gives

```math
 b\ \ge\ t(2-t)s-Lt^2+\frac{Lt^4}{(1-t)^2}. \qquad (5)
```

For the original split, $`t=s/(L+s)`$ is admissible when $`s\gt0`$, since $`L\ge4(K-1)`$. This proves (1), which is automatic at zero. To obtain (2), take $`t=1/(L+1)`$ in (5) and substitute $`b=(s+Le)/(L+1)`$.

## How much of the earlier open gap is removed?

[Gazi et al., v1, Theorem 5 and Section 9](https://arxiv.org/pdf/2610.41448v1#page=19) consider $K$ one-way classical messages with shared entanglement or commuting operators, allowing abstention but no wrong answers. Set $`U=1`$ in (3) and (5). Only the prohibition on false yes answers is needed, so $`b=s/N`$. At $`N\ge\max(8,2K)`$ choose $`t=1/N`$ to obtain the second inequality below. The first is their shared-randomness construction.

```math
\frac{K-1}{N}
\ \le\ \eta^{(K)}_{\mathrm{Cqc}}(N)
\ \le\ \frac{K-1}{N-1}\left(1-\frac{1}{(N-1)^2}\right).
```

The upper bound applies to the mean diagonal success and therefore to worst-case conclusive probability. At thirteen labels and four messages the interval is $`[3/13,143/576]`$. The published upper bound is $`1/4`$. This gives a strict improvement for those parameters, even after taking the supremum. It leaves a gap from the known lower bound. Their Theorem 1 is stronger for two messages.

The new term is a consequence of the previous argument in [the parent note](comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md) combined with normalization over replies. The original unrestricted-total optimum remains attainable by putting both qubits in the same direction. Neither estimate supplies the gate-dependent comparison strategy on unknown witnesses.

## Exact checks and remaining handwritten steps

[CoupledReplyLoss.lean](../lean/CoupledReplyLoss.lean) at `dfe57f10d` uses the parameters above, realifying the Hilbert space. The [query recorded before local search](../metrics/lean-search-benchmark/captures/unavoidable-loss-from-the-sum-of-reply-effects.json) returned the two-reply lemma but no simultaneous norm bound. The proof has no dependency on the two-reply lemma.

* `scalar` checks both polynomial expansions and their signs. `spectral_loss` proves (4) with ordinary division, including zero denominator.
* `Outcomes` takes the maps $`R_m=F_m^{1/2}`$ and vectors $`y_m=F_m w`$. It requires unit $w$, the frame identity $`\sum_m \lVert R_m x\rVert^2=\lVert x\rVert^2`$ on all vectors, $`\langle R_m w,R_m x\rangle=\langle y_m,x\rangle`$, and $`\sum_m y_m=w`$. `across` proves the Cauchy step, and `unavoidable` proves the bound for $W$ on $w$.
* `sum_loss` takes the summed spectral inequality as a hypothesis and combines it with `unavoidable` to give (5). `calibrated`, `endpoint` and `split` check the substitutions giving (1), (2) and the balanced error bound.

Teleportation, construction of the effects, the harmonic comparison, joint functional calculus, conversion to the Lean hypotheses and the one-way application are handwritten. The eight printed declarations were checked in a clean archive with only `propext`, `Classical.choice` and `Quot.sound`. Reproduce using Lean 4.19.0 and [Mathlib `c44e0c8ee`](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b).

```sh
proof="$PWD/lean/CoupledReplyLoss.lean"
(cd "$MATHLIB_PROJECT" && lake env lean -DwarningAsError=true -t 0 "$proof")
```
