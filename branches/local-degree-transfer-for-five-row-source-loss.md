# Sum-of-squares degree for printed five-row loss

The bare and decorated printers preserve an odd-parity feasibility pseudoexpectation at the same degree when the parity constraints are given by their forbidden corners. For a general signed proper three-literal source, the degree-$`D`$ relaxed minimum of the printed loss lies between the source minima at degrees $D$ and $2D$, for even $`D\ge8`$. Both statements allow one anchor shared by every clause. The degree comparison concerns minimum loss. [Literal rows, closing pad and partition normalization](sat-loss-at-five-row-private-junctions.md)

Work in the Boolean quotient $`x_i^2=x_i`$, using multilinear representatives. A degree-$`D`$ pseudoexpectation is normalized, linear on degree at most $D$, and nonnegative on $h^2$ for every polynomial $h$ of degree at most $D/2$. A cubic forbidden-corner equation $f=0$ requires $`\widetilde E[h f]=0`$ whenever $`\deg h+3\le D`$.

## A literal substitution for odd parity

Write $u,v,w$ for the truth bits of the three signed literals in port order. Pin the shared anchor to zero and set the path vertices to

```math
                 (v_1,v_2,v_3)=(u,1-w,1).
```

Set each right bit and helper to one and each closing pad to zero. For the decorated printer set the three extra bits to $(1,1-u,0)$. In each triangle at least one endpoint or extra bit is zero and at least one is one. The closing ends are opposite. The first and third path differences are exactly $u,w$, so they can never cross a false literal. At the middle port, a failed endpoint row requires $v=0$ and $u= w$. The two original row indicators surviving the substitution are exactly the patterns $000$ and $101$. Every other indicator vanishes identically in the Boolean quotient.

Both patterns violate $`u\oplus v\oplus w=1`$. Under this restriction any polynomial on printed bits pulls back to one of at most the same degree, and its square pulls back to the square of that polynomial. If the source pseudoexpectation enforces its four forbidden even corners per signed triple, the pullback therefore enforces *each* printed clause with every admissible multiplier at degree $D$. If the source instead enforces only the cubic spin parity equation, an additive allowance of two degrees suffices. Multiply the even-parity indicator by the two one-bit selectors for the values of $u,w$ to isolate the desired even corner, then reduce on the Boolean cube. No search for a globally consistent source assignment enters this construction.

## The cost of affine private means on an ordinary OR clause

For a fixed anchor, the smallest possible worst-case expected printed loss over the seven satisfying inputs is exactly $1/4$ among randomized completions whose first two path-bit means are affine functions of the source. The kernel may correlate all private bits and may use arbitrary means for the remaining bits.

Take anchor zero and let $`m_i(x)`$ be the conditional mean of $`v_i`$ at source word $x$. At inputs $100,010,001,101$, respectively, the realized loss is at least $`1-v_1,\ v_1+(1-v_2),\ v_2,\ v_1-v_2`$. For example, at $010$ a first path bit equal to one costs one at the false first port. A second path bit equal to zero incurs a separate failure at the false third port or at the closure. The other bounds follow by summing differences across the corresponding false ports and including the closure when needed. The affine identities

```math
 m_1(101)=m_1(100)+m_1(011)-m_1(010),\qquad
 m_2(101)=m_2(001)+m_2(110)-m_2(010)
```

show that the sum of the four expected losses is at least $`2+m_1(011)-m_2(110)\ge1`$. To attain the bound choose one of the following four pairs $`(v_1,v_2)`$ uniformly:

```math
       (u,1-w),\qquad (1-w,1-w),\qquad (0,1-w),\qquad (u,1).
```

Keep $`v_3=1`$, use the same right bits, helpers and pad as before, and set the triangle bits to $`(1,1-v_1,0)`$. Each pair incurs one failed row at just one of the seven satisfying inputs, respectively $101,010,100,001$. All four incur one failed row at $000$. Complementing the path, anchor and triangle bits handles the other fixed anchor. In particular no deterministic pinned-anchor literal substitution extends all seven satisfying words exactly.

## Arbitrary ordinary sources

Keeping all the other choices above, set $`v_2=u\lor v=u+v-uv`$. The middle difference can now switch only when $v=1$. The third difference is one exactly when $u=v=0$. Precisely one printed row then has the source violation indicator $(1-u)(1-v)(1-w)$, and all other rows have zero violation. The only nonliteral private substitution in each clause is $`v_2`$.

Let $`m_D(F)`$ be the infimum of $`\widetilde E[V_F]`$ over all Boolean degree-$`D`$ pseudoexpectations with no clause equations imposed. Composing any degree-$`2D`$ source functional with this quadratic substitution defines a degree-$`D`$ printed functional. Indeed the pulled-back square of a degree-$`D/2`$ polynomial has a square root of degree at most $D$, and expectation of the objective is preserved term by term. Consequently $`m_D(\mathrm{printed})\le m_{2D}(\mathrm{source})`$.

For the reverse inequality, now leave every printed bit free. In a single block let $`x_0=a,x_1,x_2,x_3`$ be the path, $`\Delta_i=\mathbf1\{x_{i-1}\ne x_i\}`$, $`C=\mathbf1\{a=x_3\}`$, and $`F=\prod_i(1-u_i)`$ the source violation. The printed loss is $`C+\sum_i\Delta_i(1-u_i)`$ plus nonnegative local losses on at most three bits. For three Boolean sites define

```math
 T(x,y,z)=\mathbf1\{x\ne y\}+\mathbf1\{y\ne z\}-\mathbf1\{x\ne z\}.
```

Each $T$ is nonnegative. Telescoping the path gives the following identity on the full Boolean cube:

```math
\begin{aligned}
 C+\sum_i\Delta_i(1-u_i)-F
 &= C(1-F)+\sum_i\Delta_i\big[(1-u_i)-F\big]\\[0pt]
 &\quad +F\big[T(a,x_1,x_2)+T(a,x_2,x_3)\big].
\end{aligned}
```

A split at the second vertex gives a certificate with roots of degree at most four. Put $`b_i=1-u_i`$, $`P=b_1b_2`$, $`Q=b_3`$, and $`d=\mathbf1\{a\ne x_2\}`$. Separate the gap into the three brackets

```math
 [b_1\Delta_1+b_2\Delta_2-Pd]
 +[Q\Delta_3+C-Q(1-d)]
 +[Pd+Q(1-d)-PQ].
```

The first bracket equals $`(b_1-P)\Delta_1+(b_2-P)\Delta_2+P T(a,x_1,x_2)`$. The second equals $`(1-Q)C+Q T(x_2,x_3,1-a)`$, and the last equals $dP(1-Q)+(1-d)Q(1-P)$. For Boolean arguments $`T(x,y,z)=2[(x-y)(z-y)]^2`$. Each accompanying Boolean indicator is its own square on the cube. The resulting seven squares have roots

```math
\begin{gathered}
 (b_1-P)(a-x_1),\quad (b_2-P)(x_1-x_2),\quad P(a-x_1)(x_2-x_1),\\[0pt]
 (1-Q)(1-a-x_3),\quad Q(x_2-x_3)(1-a-x_3),\\[0pt]
 (a-x_2)P(1-Q),\quad (1-a-x_2)Q(1-P).
\end{gathered}
```

Use coefficient two on the third and fifth squares and one on the others. Degree-eight positivity suffices, including with the common anchor and arbitrary overlap in the source. Restricting a printed pseudoexpectation to source bits and summing over blocks therefore yields

```math
   m_D(\mathrm{source})\ \le\ m_D(\mathrm{printed})\space
                         \le\ m_{2D}(\mathrm{source}),\qquad D\ge8,\ D\ \mathrm{even}.
```

This transfers a source energy relaxation or an applicable source feasibility gap to the named microscopic variables. A cold partition estimate also requires a specified scoring rule and its normalization. [Literal verification of both maps and the converse certificate](../experiments/check_sos_loss_projection_at_five_row_junctions.py)
