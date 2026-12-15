# A cubic bound for the four replies to an equality test

December 15, 2026. This strengthens the numerical guarantee from the [NAMES comparison using all replies](what-all-four-replies-cost-at-thirteen-names.md). It also applies to the [one-way sum rule of Gazi et al., v1, Theorem 5](https://arxiv.org/pdf/2610.41448v1#page=19). The earlier split calculation used an upper bound of one on a sum of second moments. Keeping the third moments instead sharpens the loss, including when both kinds of errors are possible.

## The experiment

Keep $N$ public names. Bob alone answers. Write $s$ for the mean yes probability on equal pairs, $e$ on ordered unequal pairs and $`b=(s+(N-1)e)/N`$ on independent pairs.

Take $K$ possible whole messages from Alice and $U$ possible whole feedback strings from Bob. They may be interleaved in a fixed schedule. The two cases of interest are

* $`K=U=4`$ after teleporting one qubit each way, with any input-independent finite entanglement and arbitrary local operations,
* $`U=1`$ for a one-way $K$-symbol channel assisted by entanglement, even with commuting operators. Abstention counts as not saying yes.

As in the [all-replies reduction](what-all-four-replies-cost-at-thirteen-names.md#keep-all-replies-when-guessing-feedback), we need only a one-way simulation with yes probabilities divided by $U$. Alternatively, choose uniformly one full string of Bob's messages as shared randomness. Alice acts on that fixed feedback, sends all her own messages, and Bob accepts only if his own simulation both agrees with the guess and accepts. Summing over guesses, each genuine branch has its original probability times $`1/U`$. No branch has to be equiprobable. Local branch operations commute **between** parties. Guessed messages do not have to agree on rejecting runs. For registers of general dimensions use the respective squared dimension products for $K$ and $U$ after teleportation.

Assume $`N\ge5`$ and $`K\ge2`$. Put

```math
t=\frac1N,\qquad r=\frac{t}{1-2t},\qquad d=\frac{t}{1-1/K-t}, \qquad a=1+2r-d .
```

Then

```math
s-a(N-1)e\ \le\ Ut\,\frac{K-1-Kt}{1-2t} . \qquad (1)
```

**Thirteen names.** For $`N=13`$, $`K=4`$ we have $`r=1/11`$, $`d=4/35`$, $`a=411/385`$. With $`U=4`$, equation (1) becomes

```math
s-\frac{4932}{385}e\le\frac{140}{143}, \qquad \frac{1-s+e}{2}\ge\frac{35}{42744}.
```

This is a gap for the original balanced experiment, including mixtures and limits. It improves $`1/3744`$. Duplicating one name in the perfect twelve-name protocol still gives error $`1/156`$. Sharpness for the two-sided experiment remains open.

**General boundary.** At $`N=U(K-1)+1\ge5`$ the right side of (1) is $`1-(U-1)/(N(N-2))`$. For $`U\gt1`$ this excludes perfect equality. This conclusion also holds for a classical protocol with the stated message alphabets and prior entanglement. The fixed schedule matters for counting the strings. The finite rank proof remains an alternative for the direct two-register exchange.

**One way.** Take $`U=1`$ and $`e=0`$. The probability of a conclusive correct answer on the worst input cannot exceed $s$. For $`2\le K\lt N`$ compare

```math
\frac{K-1}{N}\ \le\ \eta\ \le\ \frac{K-1}{N}+\frac{K-2}{N(N-2)} \ \lt\ \frac{K-1}{N-1}.
```

Here $`\eta`$ is the best worst-case efficiency in their zero-error test with abstention. The left side is the known shared-randomness construction. Name a random subset of $`K-1`$ labels individually, otherwise abstain. The far right is the implication of their Theorem 5, with slack $`(N-K)/(N(N-1)(N-2))`$ over the middle bound. At four symbols and thirteen labels this brackets the optimum between $`3/13`$ and $`35/143`$, improving the earlier upper bounds $`1/4`$ and $`143/576`$. For two symbols this recovers the value in their Theorem 1 in the stated size range. Their stronger asymmetric guarantees for selected inputs are separate.

## The third moment constraint

Write $`C_{im}`$ for Alice's effect of sending message $m$ on label $i$ in the one-way experiment and $`D_{jm}`$ for Bob's acceptance effect on that message and label $j$. Let

```math
F_m=\mathbb E_i C_{im},\qquad G_m=\mathbb E_j D_{jm},\qquad H_m=\mathbb E_i C_{im}D_{im}.
```

These are positive contractions. Cross-party effects commute, $`H_m\le F_m,G_m`$, and $`\sum_m F_m=I`$. In the initial state the expectation of $`\sum_m H_m`$ is $`s/U`$ and that of $`\sum_m F_mG_m`$ is $`b/U`$.

Set $`v=1/K`$. For any unit vector $w$, put $`x_m=(F_m-vI)w`$. Since $`\sum_m x_m=0`$,

```math
\begin{aligned}
\sum_m\lVert F_m^{1/2}x_m\rVert^2
 &=\sum_m\left\lVert\sum_{j\ne m} F_m^{1/2}x_j\right\rVert^2\\[0pt]
 &\le(K-1)\sum_j\langle x_j,(I-F_j)x_j\rangle .
\end{aligned}
```

Thus the left side is at most $`(1-v)\sum_m\lVert x_m\rVert^2`$. Expanding this inequality gives

```math
\sum_m F_m^3\ \le\ (1+v)\sum_m F_m^2-v I . \qquad (2)
```

The $`F_m`$ need not commute with one another. For $`0\lt t\le1/5`$ define the cubic

```math
R(f)=\frac{(1-t-f)^2(1-v-2t+f)}{(1-2t)^2(1-v-t)}.
```

Its leading coefficient is positive. In the numerator the quadratic coefficient is $`-(1+v)`$. Applying (2) cancels the entire contribution from $`\sum_m F_m^2`$. The remaining affine terms give

```math
\sum_m R(F_m)\le\frac{K-1-Kt}{1-2t}I .\qquad (3)
```

## A scalar bound with a double contact

Fix a message and omit its subscript. I claim

```math
t(1+a)H-aFG\ \le\ t^2 R(F) .\qquad (4)
```

Put $`Z=\min\{I,\frac{a}{1+a}(F/t)^{1/2}\}`$ by functional calculus, with the minimum taken pointwise. Split each test vector into its parts under $`I-Z`$ and $Z$. Weighted Cauchy in the seminorm from $H$, then $`H\le F,G`$, gives

```math
H\le(1+a)F(I-Z)^2+\frac{1+a}a G Z^2 .
```

In particular the second term multiplied by $`t(1+a)`$ is bounded by $`aFG`$ since $G$ commutes with $F$. For the first term it is enough to check the following at a spectral value $`f=t y^2`$, $`y\ge0`$. Put $`B=1+1/a`$. For $`y\ge B`$ the first term is zero and $`R(f)\ge0`$. Below that cutoff we need

```math
y^2(1+a-a y)^2\le R(t y^2) =(1-r(y^2-1))^2(1+d(y^2-1)). \qquad (5)
```

Here $`0\le d\le2r`$, $`r\le1/3`$. Thus $`a\ge1`$, $`1\lt B\le2`$ and $`r(B^2-1)\le1`$.

The definition of $a$ makes the two sides and their derivatives agree at $`y=1`$. The right minus the left is $`(y-1)^2 q(y)`$, where

```math
\begin{aligned}
q(y)&= d r^2 y^3(y+2)+(1-d)(1+r)^2(2y+1)\\[0pt]
&\quad+(-d^2+2dr+2d-3r^2-4r-1)y^2 .
\end{aligned}
```

Now $`q(0)\ge0`$ and $`q(B)\ge0`$ by (5)'s two endpoint values. At $B$ the derivative of the left side of (5) is zero. With $`h=B^2-1`$ the derivative of the right side is

```math
2 B(1-rh)(d-2r-3drh)\le0 .
```

Hence $`q'(B)\le0`$. Interpolate at zero and with both value and derivative at $B$. The remainder has a sign.

```math
\begin{aligned}
B^2q(y)
&=q(0)(B-y)^2+q(B)y(2B-y)\\[0pt]
&\quad-q'(B)y(B-y)B\\[0pt]
&\quad+d r^2 B^2 y(B-y)^2(y+2B+2)\ \ge\ 0 .
\end{aligned}
```

This proves (4). Equivalently one can apply the [parent's harmonic comparison](comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md#an-order-bound-and-a-sharper-scalar-test) with $`\lambda=a/(1+a)`$. At spectral values $`f=t y^2`$ and $`g=t z`$, the remaining check after clearing the denominator is

```math
\big((1+a)^2-a(a y^2+z)\big)y^2z\le (a y^2+z)R(t y^2).
```

The left side is nonpositive above the cutoff. Below it one can substitute the left side of (5) for the cubic and obtain the square $`a y^2(z-y(1+a-a y))^2`$ as slack. This is the version in Lean.

## Return to the split

Summing (4), taking the initial-state expectation and using (3) gives

```math
t(1+a)s-a b\le U t^2 \frac{K-1-Kt}{1-2t}. \qquad (6)
```

Substitute $`t=1/N`$ and $`b=t(s+(N-1)e)`$ to get (1). The balanced bound follows by using $`s\le1`$ and $`a(N-1)\ge1`$.

There is a small additional optimization. Equation (6) holds for **any** $`0\lt t\le1/5`$, with $`r,d,a`$ defined accordingly. For $`K=U=4`$, take $`t=(7-\sqrt{33})/16`$, which satisfies $`U t(K-1-Kt)/(1-2t)=1`$. With thirteen labels this gives

```math
\frac{1-s+e}{2}\ge\frac{13t-1}{24} =\frac{75-13\sqrt{33}}{384}.
```

Indeed (6) implies $`b\ge t-t(1+a)(1-s)/a`$, and $`13t(1+a)/a\le13`$ suffices after replacing $b$. The optimized bound is about $`0.000835`$. This last choice of $t$ is handwritten.

## Verification

The [saved obligation](../metrics/lean-search-benchmark/captures/cubic-bound-on-all-accepting-replies-for-equality.json) returned `CoupledReplyLoss.across`. [ReplyCubic.lean](https://github.com/amcnamara/__research/blob/8a9d13deadd9b9847159137228b07cdae82a85af/lean/ReplyCubic.lean) applies it to the centered vectors used in (2). The declarations `third` and `aggregate` verify (2) and the unnormalized form of (3) on each unit vector using square roots of the effects as the frame. The three scalar declarations `majorant`, `spectral` and `atThirteen` verify (5) and the cleared harmonic inequality. Given the summed spectral comparison, `thirteen` and `balanced` check the rational bounds at thirteen. The reduction to effects, operator application of the scalar inequalities, general parameters in (1), and the final optimization above are written arguments. The numerical bounds do not assume the finite-dimensional rank result or a limit on local memory.

Reproduce from a clean archive with Lean 4.19.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b).

```sh
tmp="$(mktemp -d)"
git archive 8a9d13dea lean/ReplyCubic.lean lean/CoupledReplyLoss.lean lean/lean-toolchain | tar -C "$tmp" -xf -
(cd "$MATHLIB_PROJECT"
 export LEAN_PATH="$tmp/lean:$(lake env printenv LEAN_PATH)"
 lean -DwarningAsError=true -t 0 --root="$tmp/lean" -o "$tmp/lean/CoupledReplyLoss.olean" "$tmp/lean/CoupledReplyLoss.lean"
 lean -DwarningAsError=true -t 0 "$tmp/lean/ReplyCubic.lean")
```

All seven printed declarations and eight in the imported file reported only `propext`, `Classical.choice` and `Quot.sound`. The change is to the quantitative communication test. It gives no new operation on hidden satisfying inputs.
