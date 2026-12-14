# A seven-variable quadratic triple with no robust six-dimensional restriction

There is a quadratic map $`f:\mathbb F_2^7\to\mathbb F_2^3`$ whose triple exterior product vanishes and whose arbitrarily coupled powers have deterministic polynomial-time witnesses at every target, **although every six-dimensional restriction has a one-copy affine hole**. Thus one cannot decide the higher-dimensional zero-wedge problem simply by seeking a robust six-variable restriction. Six is the last input dimension covered by the three exceptional orbits in the small-dimensional census. [Six-dimensional classification](quadratic-triple-holes.md) · [Algorithms for its robust zero-wedge orbits](quadratic-orbit-cycles.md)

With variables numbered from zero, take
```math
\begin{aligned}
 f_1&=x_1x_5+x_2x_4+x_3x_6,\\[0pt]
 f_2&=x_0x_1+x_2x_6+x_4x_5,\\[0pt]
 f_3&=x_0x_5+x_0x_6+x_1x_3+x_1x_6+x_2x_3 .
\end{aligned}
```
Its three masks in lexicographic pair order are $135680,278529,3248$.

## SQ-RADICAL. A seven-dimensional test and the restriction certificates

For any alternating seven-by-seven binary matrix $A$, form the vector of Pfaffians of its six-coordinate principal deletions. It is the unique nonzero radical vector at rank six and zero at lower ranks. Indeed the Pfaffian cofactor identity places it in the radical, and an alternating matrix has a nonsingular principal minor of its full rank. For a three-space of alternating polars $`B_i`$, the XOR of the seven cofactor vectors for its nonzero members gives the coordinates of $`B_1\wedge B_2\wedge B_3`$ in the basis of six-coordinate sets. On each such set summing the cubic Pfaffian of $`\sum t_i B_i`$ over the three binary $`t_i`$ extracts precisely its square-free top coefficient, the mixed exterior product.

In the displayed example all seven nonzero combinations have rank six. In character-mask order $`1,\ldots,7`$ their radical vectors are
```math
                        1,\ 8,\ 45,\ 16,\ 99,\ 78,\ 25 .
```
Their XOR is zero, proving the wedge vanishes; their radical lines are distinct, so the common essential dimension is seven. Even without the constructive result below, the standard quadratic Walsh estimate gives one-copy robustness: a nonzero scalar character contributes at most $`2^{7-6/2}=16`$ in absolute value to a fiber Fourier sum, so every perturbed fiber has at least $`(128-7\cdot16)/8=2`$ points.

For the negative restriction claim the [checker](../experiments/seven_variable_quadratic_core.py) gives 23 fixed linear perturbations as triples of seven-bit row masks. For each of the 127 nonzero normals $h$, it selects the 64 inputs satisfying $h^Tx=0$. At least one of the 23 perturbed output tables takes fewer than eight values on those inputs. Altogether 216 pairs of hyperplane and perturbation directly witness a missing target. This proof requires neither an orbit isomorphism test nor exhaustive search over the local perturbations. Adding any affine map to a restricted block merely relabels its possible perturbations. Translation to the opposite affine hyperplane likewise changes the restriction only by affine terms, because $f$ is quadratic. The example therefore excludes affine as well as linear six-dimensional cores.

There is an exact extension test behind this construction. If $g$ is a quadratic map and an extra bit gives $`f(u,t)=g(u)+t\ell(u)`$ up to affine terms, define
```math
             H(g)=\{L: g(u)+Lu\text{ misses a target}\}.
```
Then $f$ is one-copy robust if and only if $`H(g)\cap(H(g)+\ell)=\varnothing`$. For a fixed perturbation on $u$, its two slices have the linear parts $L$ and $`L+\ell`$. If each misses some target, the coefficient of $t$ in the external perturbation lets their two missing targets be aligned. Conversely a missing full target is missing on both slices. The set $H(g)$ is invariant under addition of any polar translation $`u\mapsto g(a+u)+g(a)+g(u)+g(0)`$. When the old triple is zero-wedge, the condition to remain zero-wedge is linear in the new rows, namely $`\sum_i\ell_i\wedge B_j\wedge B_k=0`$ with $j,k$ the other indices. The construction uses the low-dimensional zero-wedge constraint rather than requiring one slice of every extension to be universally robust on its own.

## SQ-DUAL. An exact rank-metric pivot test in dimension three

For any binary matrix subspace $`M\subseteq\mathrm{Mat}_{3\times3}(\mathbb F_2)`$ of dimension $s$, take its dual $`D=M^\perp`$ with respect to the entrywise binary dot product. Form a multiset $S$ with **two copies of each rank-one word and one copy of each rank-three word of $`D`$**. Let $`N=|S|`$, and let $w(T)$ be the number of its words whose dot product with $T$ is one, with multiplicity. For every offset $T$ one has
```math
  |(T+M)\cap\mathrm{GL}_3(2)|=
        8[\,T\in M\,]+2^{s-5}\bigl(10-N+2w(T)\bigr).
```
In particular, if $N=10$, every offset has a pivot exactly when $S$ spans $D$. For general $N$ the test requires $`8+2^{s-5}(10-N)>0`$ for the zero coset, and $`w(T)>(N-10)/2`$ for each nonzero quotient character. This uses the minimum weight of the binary evaluation code on $S$, counting a nonzero quotient character with zero evaluations as weight zero. The expression does not assume distinct columns or a full-dimensional span of $S$.

Here is the Fourier calculation. The character sum over invertible matrices is $168,-24,8,-8$ at character ranks zero, one, two, three. To obtain the four numbers directly, write the indicator of invertibility as the sum of the binary subspace Möbius coefficients over $`U\subseteq\ker X`$. The coefficients in dimensions zero through three are $1,-1,2,-8$ by the defining zero-sum recurrence. The character sum on matrices killing a $k$-space $U$ is $`2^{3(3-k)}`$ when the character matrix's row space is in $U$, and zero otherwise. Summing according to the dimension of $U$ gives the stated four values. Filtering characters to $D$ multiplies their signed sum by $`2^{s-9}`$. Divide the four values by eight and start with weight one on every dual word. The rank-zero correction is $20$, rank-one correction $-4$, and rank-three correction $-2$. Orthogonality gives $`\sum_{z\in D}(-1)^{T\cdot z}=2^{9-s}[T\in M]`$. The two remaining signed corrections sum to $-2N+4w(T)$, yielding the formula.

## SQ-PIVOT. A fixed free three-plane for every affine coupling

Represent seven-bit vectors by masks. Set
```math
 U=\langle 13,36,82\rangle,\qquad X=\langle1,2,4,16\rangle .
```
Their displayed bases give a direct sum, and all three polars vanish on $`U\times U`$. Once $`x\in X`$ is fixed the local map $f(x+y)$ is affine in $`y\in U`$. Write its three-by-three derivative in the displayed basis of $U$, encoding each successive column as three bits in increasing mask order. At $x=0$ this matrix is 260. The four derivatives minus this constant, at the four basis vectors of $X$, have masks
```math
                         416,\ 270,\ 196,\ 25 .
```
They span a four-dimensional matrix space $M$. Thus the translation choice over $X$ realizes its whole coset, including after an arbitrary constant self or Schur perturbation. The dual of $M$ has one zero, no rank-one words, 21 rank-two words and the ten rank-three words
```math
        87,92,183,188,241,250,307,382,405,467 .
```
Those ten span the five-dimensional dual, so SQ-DUAL proves universal pivots. More specifically the zero coset has eight invertible matrices, and the other 31 cosets have four, six or ten (respectively 15, 15 and one coset). No three-dimensional restriction to a subspace of $X$ can by itself produce a robust six-dimensional block, by SQ-RADICAL.

For arbitrary affine couplings on $t$ copies, the $3t$ equations are linear in the $3t$ free $U$ coordinates after one choice of $`x_i\in X`$ at each site. Their off-diagonal blocks are fixed. Choose $`x_i`$ in order to make each leading block invertible. The next Schur complement equals a known constant plus the derivative pencil $M$ at site $i$, independently of future choices. Trying sixteen vectors supplies a nonsingular next pivot. At the end solve the full linear system once and evaluate the original affine coordinates. This is polynomial in the explicitly supplied coupling and constructs witnesses, not only a decision. The same reasoning works with other locally supplied isotropic free three-planes having the SQ-DUAL property. Their complement dimension need not equal three or four: its linear derivative image has dimension at most nine, so a basis of that image and lifts of its elements cost polynomial time in the supplied quadratic data.

The finite checker uses the explicit eleven monomials, the 23 restriction witnesses, and the listed bases. It verifies the dual identity on all 32 cosets of this pencil and on 40 additional binary matrix codes ranging in dimension from zero through nine. It recovers and checks solutions on 72 dense coupled systems of up to twelve blocks. The construction gives a positive higher-dimensional class and disproves six-core necessity; it does not classify every seven-variable block.
