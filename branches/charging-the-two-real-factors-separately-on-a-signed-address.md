# Charging the two real factors separately on a signed address

December 17, 2026. BIAS, family 947, r1876. Working proof.

The [real inverse obstruction](when-an-exact-real-rank-inference-still-misses-the-address.md) uses the skew part of a **product**. Here the bound can be placed on a **difference**. If the two factor norms are at most $u$ and $v$, the parameter can be reduced to $`\sqrt{uv}`$ by rescaling. This also covers near cancellation when the separate norms are large. The proof uses the factor combination in [Kunisky and Yu, Theorem 2.6](https://arxiv.org/pdf/2611.05250v1#page=23) and prices the inverse conclusion even at exact equality.

Use the same substitution, single starting vector, signed old family and calculus. Suppose $`F Z=I_w`$ is available, with inner dimension $r$, $`w\ge r\ge 1`$, and degrees at most $f$ per factor on the indicators of the free block. Put

```math
       A=(F+Z^\top)/2,\qquad B=(F-Z^\top)/2.
```

Use hats for operator representatives as in the [mass gap argument](when-an-exact-real-rank-inference-still-misses-the-address.md#what-an-idempotent-would-have-to-weigh). Take $`K\ge1`$ with $`\|\widehat B\|\le K`$. One can take any larger bound, for example by summing norms over the Fourier shifts of $B$. Equivalent representatives acting the same in every product of charged degree are allowed. Transposes must use adjoints. A constant rescaling of $F$ and the reciprocal rescaling of $Z$ keeps both products unchanged. This gives the stated geometric mean bound, with a floor of one.

Let $S$ be the number of shift classes through support $`2f`$ and $L$ the guaranteed total degree. Let $`C=(3K)^3`$. It suffices to have a positive integer $j$ with

```math
  256 f(j+1)\le L,\qquad
  25 C^6\sqrt{w S}\,\delta\lt1,\qquad
  \delta=1/T_j(1+2/K^2),
```

where $`T_j`$ is the Chebyshev polynomial of the first kind. Thus for fixed $f$, polynomial $w$, and $`K\le L^{1-\eta}`$ for any fixed $`0\lt\eta\lt1`$, the rank inference cannot refute at strict excess. At equality it can be repeated arbitrarily often, together with ordinary closure and dropping squares. This is a second sufficient test. Either test can be used at each step.

## Multiplication on the two sides

All matrix identities below take place in commutative polynomial entries with matrix multiplication in the displayed order. Use zero equations already known on the starting vector, with room for all the multipliers. A transposed scalar matrix of zeros still consists of zero entries. For a rectangular matrix $X$ put

```math
                 |X|^2=\tau(X^\top X),
```

summing the squared norms on the starting vector in each input position. Thus $`|X|=|X^\top|`$ by cycling the ordinary polynomial trace. A left multiplier of operator norm at most $b$ on the required vectors costs at most $b$ in this seminorm. Transpose to control right multiplication. No cyclicity of a trace against an arbitrary vector in the full operator algebra is being used.


Since $`FZ=I_w`$ and its transpose hold entrywise,

```math
        D=AA^\top=I_w+BB^\top.
```

This identity also acts on any input vector reached by additional products within the cap. Indeed reorder to apply the equation first on the right, entry by entry. The action of $`A^\top`$ on such vectors has norm at most $`\sqrt{1+K^2}`$ by its squared norm. The same holds for $A$ with room for one more application. For any allowed $x$,

```math
  \|\widehat A x\|^2\le\|x\|\ \|\widehat A^*\widehat A x\|
       \le\sqrt{1+K^2}\|x\|\ \|\widehat A x\|.
```

In particular either-sided multiplication by $`F,Z,A`$ or their transposes costs at most $`3K`$.

Take the polynomial

```math
 t(x)=\frac{T_j(1+2(1-x)/K^2)}{T_j(1+2/K^2)},
 \qquad g(x)=\frac{1-t(x)}x.
```

Here $`t(0)=1`$. At the spectrum of $`I+\widehat B\widehat B^*`$ we have $`|t|\le\delta`$ and $`|g|\le2`$. Use $`G=g(D)`$ and $`R=I_w-DG`$. These cost at most two and $\delta$ respectively on reached vectors by the spectral theorem, substituting $`I+BB^\top`$ into each power. In particular $`|R|\le\sqrt w\,\delta`$.

Put

```math
  H=A^\top G A,\quad E=I_r-H,\quad M=A^\top G F,\quad
  N=Z G A,\quad T=A^\top A.
```

Each of $`H,M,N,T`$ costs at most $C$ on either side. All four are square of side $r$. The trace comparison gives

```math
          |E|^2=r-w+|R|^2.
```

Indeed expand both squares and cycle the polynomial trace. This excludes $`w\gt r`$, since $`w\delta^2\lt 1`$. Now let $`w=r`$ and write $`b=\sqrt w\,\delta`$. Both starting errors have seminorm at most $b$.

## Recovering the reverse product

We have $`N=2H-M^\top`$ and

```math
 MN=A^\top G^2 A,\qquad T M N=M N T=H^2.
```

The first identity uses $`FZ=I_w`$, the next ones use that $D$ commutes with $G$. Since $`MN`$ is symmetric, substituting $N$ gives $`M H=H M^\top`$. It follows that

```math
     M-M^\top=M E-E M^\top,\qquad |M-M^\top|\le2 C b .
```

Write $`[X,Y]=XY-YX`$. From $`N=2I_r-2E-M+(M-M^\top)`$,

```math
 |[M,N]|\le 4 C b+2C|M-M^\top|\le8 C^2 b.
```

Here $`|I_r-H^2|\le 2 C b`$ by factoring out $E$. The following identity moves $T$ past $M$ with an explicit error on both sides.

```math
 T M-M T=T M (I_r-M N T)-(I_r-T M N)M T+
               T M [M,N]T .
```

Hence $`|[T,M]|\le4 C^3 b+C^3 |[M,N]|\le12 C^5 b`$. Finally

```math
 \begin{aligned}
 I_r-N T M&=I_r-M N T+[M,N]T-N[T,M],\\[0pt]
 N T M &= Z (D G)^2 F = Z (I_w-R)^2 F.
 \end{aligned}
```

Right and left multiplication by $R$ costs at most one. Thus $`|2R-R^2|\le 3b`$. Combining the estimates gives

```math
  |I_r-Z F|\le (2 C+8 C^3+12 C^6+3 C^2)b\le25 C^6 b.
```

The residual $`P=I_r-ZF`$ is idempotent on the starting vector by $`FZ=I_w`$. Its degree is at most $`2f`$. The [mass gap](when-an-exact-real-rank-inference-still-misses-the-address.md#what-an-idempotent-would-have-to-weigh) gives $`|P|=0`$ or $`|P|^2\ge1/S`$. The latter is excluded. Thus every reverse entry acts as the required zero, with no rounding of coefficients.


For clarity on the degree budget, each of $`H,E,M,N,T,R`$ or its transpose has degree at most $`2 f(j+1)`$, including expanded versions. The longest products in the commutation and return calculations use at most eight such factors, counting a difference as its separate summands. The same bound covers $`A^\top G (FZ-I_w) G A`$ with the error expanded. Charging sixteen factors for the squared norm, another sixteen for the vector multiplications in the norm bounds, and doubling again for adjoints still costs at most $`128 f(j+1)`$. The larger budget stated above leaves room for unexpanded zero equations of the two factors, and for the idempotence test. The proof of the initial line $`FZ-I_w`$ itself is not multiplied out. Only that line needs the additional room.

[AThinInverseAtTheMeasuredAddress](../lean/AThinInverseAtTheMeasuredAddress.lean) at `aa750dc0e` verifies the rectangular trace comparison, the multiplication order including the explicit $`FZ-I_w`$ error, and the scalar cost calculation from the local norm estimates. [TraceOfTheOldRankDefect.convolution](../lean/TraceOfTheOldRankDefect.lean) verifies the mass inequality from the absolute convolution. The operator construction and analytic bounds are the arguments here.

Consequently the same absolute signed bound $`2m2^{-k^2}`$ holds for scores using the proposal only through refutation outcomes with these extra inferences. This does not establish that an arbitrary real factorization can be put in either form with controlled norms. It does not price other uses of the signed clauses, or a change to the binary rank test.
