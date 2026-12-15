# What one rare reply says about the other three

December 15, 2026. Final quantitative check of [NAMES](which-equality-bounds-use-the-direction-of-each-qubit.md). This follows review of the original argument. It tightens the [third-moment bound](a-cubic-bound-for-the-four-replies-to-an-equality-test.md) using commutation **across different replies**. No third moment is needed. It does not change the exact capacities or the verdict on priority.

For a fixed public list of $N$ labels write $s$ for mean yes probability on equal pairs and $b$ for mean yes probability on independent uniform labels. Let $e$ be mean yes probability on ordered distinct pairs. Assume arbitrary prior entanglement independent of the private inputs, local quantum operations and a fixed public schedule with only Bob answering. Use one qubit each way without any other communication. Then

```math
\frac{4}{25}s-b\le\frac{2248}{28125},\qquad
s-b\le1-\frac{2252}{28125}.
\qquad (1)
```

At thirteen the balanced error satisfies

```math
\frac{1-s+e}{2}\ge\frac{1151}{675000}.
```

This is about 0.001705, up from [about 0.000835](a-cubic-bound-for-the-four-replies-to-an-equality-test.md#return-to-the-split). The known duplicate construction gives $`1/156`$. The actual minimum remains open.

For a **one-way** four-letter classical message, allowing inconclusive answers and prohibiting false yes answers, the same proof gives $`s\le7306/30375`$ at thirteen. Hence for the conclusive worst-case efficiency in [Gazi et al., v1, Theorem 5](https://arxiv.org/pdf/2610.41448v1#page=19), including commuting operators, we have $`\eta\le s`$ and obtain

```math
\frac3{13}\le\eta\le\frac{7306}{30375}\lt\frac{35}{143}\lt\frac14.
```

The first bound is their shared-randomness construction, the second is proved below, the third fraction is the earlier cubic estimate and the last is their sum-rule upper bound. No optimum is asserted.

## The extra condition on a reply

Use the [one-way simulation](a-cubic-bound-for-the-four-replies-to-an-equality-test.md#the-experiment). Teleport the qubits and guess the first two-bit letter from Bob, rejecting on a failed guess. Equivalently for a general classical schedule guess the entire feedback string uniformly and require agreement. Use $`U=4`$ for the split, $`U=1`$ for the one-way application. Alice's transmitted alphabet has four letters. For the order in which Bob sends last, his last send can also be replaced by a dummy. Success on a yes event is scaled by $`1/U`$.

Let $`C_{im}`$ be Alice's effect for reply $m$ on input $i$, and $`D_{jm}`$ Bob's effect for a yes answer at that reply on input $j$. Define

```math
F_m=\mathbb E_i C_{im},\quad G_m=\mathbb E_j D_{jm},\quad
H_m=\mathbb E_i C_{im}D_{im}.
```

All are positive contractions, $`H_m\le F_m,G_m`$ and $`\sum F_m=I`$. Every $`F_i`$ commutes with **all** the $`G_j`$. There is no commutation requirement within either family. In the initial state,

```math
\sum_m\langle H_m\rangle=s/U,\qquad
\sum_m\langle F_mG_m\rangle=b/U .
```

Put $`t=2/25`$, $`c=3/40`$, $`h=1-3c=31/40`$. Let $`Q_j`$ project onto the spectrum of $`G_j`$ at most $`t/36`$. For $`D_i'=(cI-F_i)_+`$ we have

```math
(F_j-hI)Q_j
=\sum_{i\ne j}(cI-F_i)Q_j
\le\sum_{i\ne j}D_i',\qquad
\sum_j(F_j-hI)Q_j\le 3\sum_i D_i'.
\qquad (2)
```

Indeed the compression of a positive operator by a commuting projection is dominated by that operator. Each term on the right is used three times. The measurement that defines $`Q_j`$ on Bob's side need never be performed.

## The scalar comparison

For a single reply omit its subscript. By the [harmonic inequality at equal weights](https://github.com/amcnamara/__research/blob/b7bf3bd11dc01856ef799a4900055daf215f80b0/branches/comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md#an-order-bound-and-a-sharper-scalar-test), $H$ is dominated by the function $`2fg/(f+g)`$ of the commuting pair $`F,G`$, taken as zero at the joint origin. This follows by splitting a test vector in spectral proportions $`g:f`$, bounding the two parts using $`H\le F,G`$ and applying the squared triangle inequality with factor two. Use the closed spectral subspaces also in infinite dimension. I claim

```math
2tH-FG\le t^2\left(\frac{401}{360}I-\frac43F-3(cI-F)_++(F-hI)Q\right).
\qquad (3)
```

To check it, set $`x=f/t`$, $`z=g/t`$, so $`0\le x\le25/2`$ and $`z\ge0`$. Divide by $`t^2`$. The left is bounded by

```math
L=\frac{4xz}{x+z}-xz\le(4-x)z.
```

At the origin use $`L=0`$. Write $R$ for the scalar right side after division.

* For $`z\le1/36`$, $R$ is the lesser of $`61/180-f/3`$ and $`41/360+8f/3`$. Both are nonnegative. For $`x\le4`$ both are at least $`1/9`$, while $`L\le1/9`$. For $`x\ge4`$ use $`L\le0`$.
* For $`z\gt1/36`$ and $`x\ge4`$, $`R=401/360-8x/75`$ and $`L\le(4-x)/36`$. The difference of the two affine bounds is at least $`1/60`$ at the worst endpoint $`x=25/2`$.
* For $`z\gt1/36`$ and $`0\le x\le4`$, put $`y=\sqrt x`$. The difference $`y^2(2-y)^2-L`$, multiplied by $`x+z`$, is $`y^2(z-y(2-y))^2`$. It suffices to show

```math
y^2(2-y)^2\le\min\left\{\frac{401}{360}-\frac{8y^2}{75},\space
\frac89+\frac{2y^2}{15}\right\}=R.
```

Put $`u=y-1`$, so $`|u|\le1`$. The two margins are

```math
\frac{13}{1800}-\frac{16}{75}u+\left(\frac{142}{75}-u^2\right)u^2,\qquad
\frac1{45}+\frac4{15}u+\left(\frac{32}{15}-u^2\right)u^2 .
```

In the second replace $`u^2`$ inside parentheses by one. The resulting quadratic is positive by completing the square. In the first replace it by $`1/4`$ for $`|u|\le1/2`$ and complete the square. Otherwise replace it by one and use $`u\le2u^2`$. This proves (3).

Sum (3) over all four replies. By (2) the last two terms together are nonpositive, and $`4\cdot401/360-4/3=281/90`$. Taking the initial-state expectation gives

```math
2t\,s/U-b/U\le t^2\frac{281}{90}.
\qquad (4)
```

For the split use $`s\le1`$ to get (1). Use $`13b=s+12e`$ directly in (4) to get the error lower bound. For one way at thirteen with no false yes answers use $`b=s/13`$. Each conclusion is uniform in the size of the prior.

## Why same-reply constraints alone lose precision

Here is an exact control on the relaxation. Keep $`0\le H_i\le F_i,G_i\le I`$, $`F_iG_i=G_iF_i`$ and $`\sum_iF_i=I`$. Drop commutation with the **other** replies. Put $`r=(7-\sqrt{33})/16`$, so $`4r(3-4r)=1-2r`$. In dimension four use a unit vector $w$ and the four unit vectors $`u_i`$ of a regular tetrahedron in its orthogonal complement. For example take the three coordinates $`(\pm1,\pm1,\pm1)/\sqrt3`$ with sign product positive. They sum to zero and their outer products sum to $`4I/3`$ on that complement. On the plane of $`w,u_i`$ put

```math
F_i=\begin{pmatrix}
1/4&\sigma\\[0pt]
\sigma&3/4
\end{pmatrix},\qquad
\sigma^2=(1/4-r)(3/4-r),
```

and let $`F_i`$ vanish on the remaining directions. These sum to the identity and have nonzero eigenvalues $`r,1-r`$. Put $`H_i=G_i=rP_i`$ with $`P_i`$ the eigenprojection at $r$. Then $`\langle w,P_iw\rangle=(3/4-r)/(1-2r)`$. Hence the relaxed numbers at $`U=4`$ are exactly $`s=1,b=r`$. This attains the earlier [optimized cubic test](a-cubic-bound-for-the-four-replies-to-an-equality-test.md#return-to-the-split) and violates (1) since $`r\lt2/25`$.

Indeed for distinct $`i,j`$ the line of $`P_i`$ has nonzero components both in the plane of $`w,u_j`$ and orthogonal to it. It cannot be an eigenline of $`F_j`$. Thus these matrices fail the very cross-party commutation used in (2). They are not a protocol.

## Consequence for a public circuit

For the balanced pair experiment on a fixed public list of size $`N\ge2`$, (1) implies

```math
p=\frac12+\frac{N}{2(N-1)}(s-b)
\le\frac{26999}{28125}+\frac{1}{2(N-1)} .
```

In the [mask and sampling argument](what-the-split-communication-bound-buys-on-public-circuits.md#check-the-consumer-before-drawing-the-pair), the reciprocal list size is negligible. Thus the same conclusion about sampling verified preimages in joint variation distance now needs only success $`26999/28125`$ plus an inverse polynomial. In particular **success at least $`24/25`$ suffices without a further gain**, since the two constants differ by $`1/28125`$. This is strictly below the earlier sufficient constant $`(25+\sqrt{33})/32`$. The algorithm must still use the fixed split, run within the public polynomial clock including fresh state preparation on every call, and meet the success premise on every sufficiently large promised circuit. The best blind split construction used here reaches $`23/24`$ up to negligible rounding. The gap to the new threshold is $`367/225000`$. There is no procedure here that closes it. Two qubits both sent to Bob still have the direction-free threshold $`31/32`$.

## Verification

The [search question](../metrics/lean-search-benchmark/captures/using-the-other-three-effects-at-each-rare-reply.json) surfaced the earlier two-reply projectors and `CoupledReplyLoss.sum_loss`. The latter sums a different bound with no cross-reply projection. I found rational constants by solving a discretized scalar relaxation. The grid has no role in the proof.

[CrossReplyEstimate.lean](https://github.com/amcnamara/__research/blob/08da088028878795128803c6d06c027110cf4ff7/lean/CrossReplyEstimate.lean) proves (2) in quadratic forms on a real inner product space, the denominator-cleared scalar comparison for (3), and aggregation of the four per-reply expectation inequalities. The final four declarations check the constants for the two models and list score. Use the real part of the inner product to supply the real space. Dilation, the simulation, the harmonic comparison, the spectral substitutions, the relaxation example and downstream computation remain written proofs. In a clean archive all ten axiom queries used only `propext`, `Classical.choice` and `Quot.sound`. With Lean 4.19.0 and [Mathlib at c44e0c8ee](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b), reproduce from the repository root.

```sh
tmp="$(mktemp -d)"
git archive 08da08802 lean/CrossReplyEstimate.lean lean/lean-toolchain | tar -C "$tmp" -xf -
(cd "$MATHLIB_PROJECT" && lake env lean -DwarningAsError=true -t 0 "$tmp/lean/CrossReplyEstimate.lean")
```
