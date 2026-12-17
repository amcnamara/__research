# How many missing polar directions can change the signed test?

December 17, 2026. BIAS, family 947, r1876. Working proof.

A [rank comparison](recovering-a-power-address-from-mixed-quadratic-equations.md#extract-a-common-image) can extract information from a space of mixed quadratic equations on the actual old word. This matters for choosing a sign at a proposed address. [Keeping just graph edges](when-the-quadratic-rank-step-only-sees-clause-edges.md) restricts its power. What if the reader adjoins all pair products and then keeps carefully chosen **linear combinations**?

Two limits apply without an edge basis, without any change of coordinates given to the reader, and even when bilinear certificates are selected individually.

1. Suppose the shifted variables range over a span of dimension $h$ after imposing the available affine lines. If at most $`h-4`$ independent polar directions are omitted, the rank comparison cannot reach its threshold.
2. Alternatively, fix a linear coordinate and count the generic rank $r$ left after taking out the observable products with that coordinate. The rank inference in that direction already follows at degree $`r+3`$ or the degree spent on the input lines, whichever is higher. This is a bound on the **whole** inference if such coordinates span. The number of omitted directions can be unbounded.

Both results are about the stated inference. The cost of computing the input lines, information in the coefficients of lines already available, and arbitrary operations on the signed print are distinct questions.

## Setup

Use the [binary Boolean calculus](when-the-old-clause-ranks-cannot-price-a-proposed-address.md#local-spaces-before-imposing-readings) through cap $`d\ge 3`$. Suppose it has no refutation. Put the shifted coordinates in a vector $Y$ of length $n$ in the binary vector space $V$. The coordinates are affine forms in the variables, which can include auxiliary names. The generic rank comparison uses formal indeterminates in $V$, before imposing any equation on $Y$.

A polar is an alternating form on $V$. Write $A$ for the selected span, $B$ for its annihilator in $`\bigwedge^2 V`$, and set

```math
 b=\dim B,\qquad E=(\bigwedge\nolimits^2 V)/B,\qquad
 F(Y)z=[Y\wedge z]\in E.
```

Square brackets mean the quotient. Thus $E$ is the dual of $A$, and $F$ is the transpose of the matrix of polar columns in the comparison. The usual basis in degree two consists of unordered pairs, with repeated indices zero. All signs in exterior multiplication are positive in characteristic two.

Take **any** subspace $W$ of $E$ with each basis vector $w$ certified by an affine vector $`z_w`$ through cap $d$ as

```math
                          F(Y)z_w=w.                         \qquad (1)
```

Extend the certificates linearly on the chosen basis. This includes columns of $`J^\top L J`$ and its transpose whenever forced constant, with $`J=F^\top`$. Put $R$ equal to the rank of $`F(T)`$ over rational functions of independent indeterminates $T$. The rank rule rejects for $`\dim W\gt R`$. At equality, for every $`a\in W^\perp`$ in the dual of $E$ it supplies all the coefficients of $`aF(Y)=0`$. All ranks below are exact. An underestimate from a random specialization does not justify these steps.

## Linear relations from triples

Let $U$ be the linear span of the $Y$ values on assignments satisfying **only** the affine equations available through cap $d$. Write $`h=\dim U`$. This span includes all such values, not just the directions of the affine space. Define

```math
 C=\{\beta\in\bigwedge\nolimits^2 V:
                         \beta\wedge U\subseteq B\wedge V\}.
```

Then $`W\subseteq C/B`$. Indeed take any linear functional on triples vanishing on $`B\wedge V`$. Apply it to a representative of (1) wedged with $Y$. This is well-defined in the quotient and costs a single multiplication of quadratic parents by affine coordinates. The left side vanishes, since it repeats $Y$. Thus the functional kills $`w\wedge Y`$ by an **affine** line at the same cap. It vanishes on the entire span $U$. Separation by all the functionals proves the claim.

### Lower the dimension before counting

We use two facts about exterior squares.

* For a subspace of alternating forms on $s$ coordinates of dimension above $`\binom{j}{2}`$, generic contraction has rank at least $j$, for $`j\lt s`$. Choose a leading edge basis by row reduction, with distinct sums of vertex weights as the order on edges. Scale the vertices by powers of an indeterminate and divide each leading row by its leading power, taking **least** weight first. The specialization at zero consists of the pivot edges. This cannot increase the generic rank, since any witnessing minor at zero was nonzero before specialization. The invertible scaling before specialization preserves the generic rank. A graph with contraction rank $r$ has at most $`\binom{r+1}2`$ edges. Indeed generic contraction of edges is a scaled incidence matrix, of rank the size of a spanning forest. Summing the clique bounds on its components proves the edge count.
* A space of $c$ bivectors has upper shadow of size at least that of $c$ lexicographically first pairs on the same ground set. Here upper shadow means the dimension after wedging with all vectors. Use the same leading edge basis. Every triple containing a leading pair occurs as a leading term after adjoining its third index. Count distinct triples using the upper-shadow form of Kruskal–Katona, for example [Kühn and Osthus, proof of Lemma 4](https://web.mat.bham.ac.uk/D.Osthus/bergecycledec5.pdf#page=3). This citation supplies the set bound. The passage to bivectors uses only leading terms.

Suppose $`b\le h-4`$. Then $`\dim A=\binom n2-b\gt\binom{n-1}2`$, so $`R=n-1`$ by the first fact and $`F(T)T=0`$. Assume that $`\dim W\ge n-1`$. Then $`\dim C\ge n-1+b`$.

Project onto $h$ dimensions by generic one-dimensional quotients transverse to the image of $U$. At a stage of dimension $`s\gt h`$, retain any $`s-1+b`$ dimensional subspace of the current image of $C$ for this estimate. Its annihilator has dimension $`\binom{s-1}2-b\gt\binom{s-2}2`$. Thus contracting that annihilator at the generic vector has rank at least $`s-2`$. Among the $`s-1`$ dimensions in the kernel of exterior projection, given by wedging with the generic vector, at most one belongs to the retained subspace. The image of $C$ therefore still has dimension at least $`(s-1)-1+b`$. The chosen vector is independent of the current image of $U$. Use fresh transcendental extensions throughout. All inclusions are linear and persist over those fields.

After these projections $U$ fills the ambient space. The image of $C$ has dimension at least $`h-1+b`$, and its upper shadow is contained in the shadow of the image of $B$, of dimension at most $`hb`$. But the first $`h-1+b`$ pairs comprise a full star and $b$ further edges at the second vertex. They give at least

```math
 \binom{h-1}{2}+\frac{b(2h-5-b)}2
       =hb+\frac{(h-1)(h-2)-b(b+5)}2
       \gt hb
```

triples. At $`b=h-4`$ the excess is three. This contradicts the inclusion. Consequently both excess and saturation fail under the claimed bound.

## A pivot with few remaining directions

The next argument does not require the bound on $b$. Fix a nonzero functional $`\ell`$ on $V$. Contraction takes a bivector $`y\wedge z`$ to $`\ell(y)z+\ell(z)y`$ in $`K=\ker\ell`$. Define

```math
 S=\iota_\ell B,\qquad \lambda:E\longrightarrow K/S,\quad
        [\beta]\longmapsto [\iota_\ell\beta],\qquad
 T(Y)=F(Y)|_S .
```

Put $`p=\ell(Y)`$. The map $`\lambda`$ measures the available star of products with $`\ell`$. Let $r$ be the generic rank of $T$. Then

```math
                  R=\dim(K/S)+r.                              \qquad (2)
```

Indeed at the formal generic point $p$ is invertible, and subtracting a multiple of $Y$ lets one take the columns of $F$ on $K$ alone. After applying $`\lambda`$ these are $p$ times the quotient map, so precisely $S$ remains in the kernel at this step.

For $w$ as in (1) set $`v_w=p z_w+\ell(z_w)Y`$. This is a vector of degree at most two. By contraction and by multiplying (1) by $p$ one has the following available equations.

```math
                  [v_w]=\lambda w,\qquad F(Y)v_w=pw .          \qquad (3)
```

The first equality is in $`K/S`$. In particular, for $`w\in W_0=W\cap\ker\lambda`$ the affine column $`pw`$ can be expressed as $`T(Y)c_w`$ modulo available lines, with $`c_w`$ quadratic. To see this, split $K$ into $S$ and a complement. By the first equation the complement coordinates of $`v_w`$ are zero as proof lines. Multiply them by entries of $F$ at degree three to discard that part.

### Cost of replacing columns

Take any $`r+1`$ affine columns with representations of this kind. Every minor of order $`r+1`$ on them is a line through cap

```math
                             \max(d,r+3).
```

Start with all such minors on columns of $T$, formally zero. Replace one column at a time. At the next place expand along the representation. Each quadratic coefficient multiplies a **previous minor on affine columns** of degree at most $`r+1`$. Each cubic error multiplies a cofactor on $r$ affine columns. Both fit. After addition the new minor again has degree at most $`r+1`$. This proves the claim by induction, keeping all choices at the as yet unreplaced places. Zero columns or repeated choices are allowed.

[PricingMixedPolarMinors.replaceAll](../lean/PricingMixedPolarMinors.lean) at `b8b868bfb` proves this argument for any commutative ring with additive spaces of lines and degree bounds and the stated multiplication rule. The hypothesis `rank` is vanishing of every starting determinant on the selected rows. In this application symbolic rank gives that hypothesis before passage to Boolean functions.

### Removing the pivot assumption

If $`\dim W\gt R`$, or $`\dim W=R`$ but $`\lambda W\ne K/S`$, then $`\dim W_0\gt r`$. Take $`r+1`$ independent constant columns from $`W_0`$. Apply the determinant result to their multiples by $p$, choosing a nonzero constant minor. The result is $`p^{r+1}=0`$, hence $`p=0`$ by Boolean reduction. This did not require a case split.

In the remaining saturation case take a basis $`w_1,\ldots,w_r`$ of $`W_0`$. For each $`e\in K`$ choose $`w_e\in W`$ with $`\lambda w_e=[e]`$. Equation (3) says that $`v_{w_e}+e`$ has zero complement coordinates. Thus a further affine column admitting the same representation is

```math
                         g=F(Y)e+p w_e .
```

Take the minors of $`p w_1,\ldots,p w_r,g`$. For any $`a\in W^\perp`$ they give $`p\,aF(Y)e=0`$. Explicitly, use $r$ row functionals dual to the chosen basis on $`W_0`$ and $a$ last, which costs just linear combinations of minors. The determinant is $`p^r aF(Y)e`$. If $`r=0`$, multiply the resulting affine equation by $p$. If $`r\gt0`$, use Boolean reduction.

These lines hold also when $`e\notin K`$. Choose one such $e$ and write $`Y=p e+\sum_i Y_i e_i`$ on adjoining a basis of $K$. Multiply the lines for $`e_i`$ by $`Y_i`$ and use $`F(Y)Y=0`$ and $`p^2=p`$. This costs at most degree three. In the earlier saturation case giving $`p=0`$ the same conclusion follows immediately.

Suppose there are pivots spanning the dual of $V$, each with remaining rank at most $`r_*`$. In the excess case every coordinate of $Y$ is now zero, contradicting any nonzero entry of (1) at degree two. In the saturation case, each coordinate $u$ of $`aF(Y)`$ is a linear combination of the pivot values. Applying that combination to the lines $`p u=0`$ yields $`u^2=u=0`$. This proves the inference at $`\max(d,r_*+3)`$. The same proof works for pivots spanning on the available affine hull, using the available affine equalities. Repeating any number of these operations does not increase this fixed cap if the hypotheses continue to hold.

In particular $`r\le\dim S`$. This gives an easy bound when contraction of the omitted space has small rank at each member of a coordinate basis, even for mixed polars on an unbounded set of variables.

## The first dimension beyond the count

Here is a reason for the separate pivot test. Take $`n=h=t+2`$ with $`t\ge3`$ and basis $`p,q,f_1,\ldots,f_t`$, using $p$ here as a vector. Omit the space $B$ spanned by

```math
           p\wedge f_i+q\wedge f_{i+1},
                   \qquad 1\le i\lt t .
```

It has dimension $`h-3`$. Every nonzero combination has alternating rank four since the two shifted coefficient strings are linearly independent. In particular this omitted space cannot be spanned by graph edges after a change of basis.

Its shadow contains **all** triples meeting $p$ or $q$. Indeed wedging with $p,q$ gives all triples containing both. Write $L$ for the span of the $f$ vectors. For the part meeting just one of $p,q$ it suffices by dimensions to prove that

```math
 \sum_{i=1}^{t-1} f_i\wedge v_i
   =\sum_{i=1}^{t-1}f_{i+1}\wedge v_i=0,\qquad v_i\in L
```

forces all $`v_i=0`$. Put their coordinates in a matrix with rows indexed by $i$. The first condition gives a symmetric left square and zero last column. The second gives a symmetric right square and zero first column. Thus row one is zero by symmetry on the left. By symmetry on the right this kills column two, and continuing kills the whole matrix.

It follows that $C$ is the full span of pairs incident to $p$ or $q$. No nonzero component on pairs of $L$ is possible, since wedging with a suitable third member of $L$ detects it. Thus $`\dim(C/B)=n`$, while $`R=n-1`$. The count really does stop here. It does not produce any certificate of those dimensions.

For this example the same linear relations already force the labels on the clique of $f$ coordinates to be zero. For the pivot dual to $`f_1`$, contraction of $B$ has image spanned by $p$. Only $`q\wedge f_1`$ contributes a possible nonzero entry after contraction modulo $S$. The common class of $`p\wedge f_1,q\wedge f_2`$ lies in the residual part. More explicitly, modulo $B$ the cross labels of (1) include

```math
                  q f_1,\quad p f_1+q f_2,
                   \quad\ldots,\quad p f_t ,
```

where a pair now denotes the corresponding coordinate of the unprojected $`Y\wedge z_w`$. Take a label with the first two entries zero and write $`u=Y_{f_1}`$. The whole contraction with this pivot is zero modulo $S$. By (3), $`u w`$ equals a multiple of $`F(Y)p`$ by a quadratic coefficient. At the second entry this reads zero equals $u$ times that coefficient. Multiplying the other entries by $u$ and using this equality gives $`u w=0`$ at cap four or the input cap, whichever is higher. If the affine span remains full at that cap, $`w=0`$. Thus **two coordinates suffice to specify each label**, well below saturation.

## Return to the address trial

Take the [high-girth old source](when-all-quadratic-consequences-miss-the-wrong-address.md#the-signed-old-instance) and the simultaneous measurement event there. Enlarge the input by naming any or all products of two bits, with complete XOR or AND definitions as appropriate. The products are for this inference on the supplied formula. Adding new bits to the word *before* drawing measurements would require a fresh measurement argument.

Project to its unrefuted ternary block at each requested address. With the extra product definitions each surviving name now costs degree at most two in the block. A proof through degree $D$ therefore projects through degree $`2D`$ using the ordinary Boolean multiplication rules. Multiplying by a quadratic name takes two multiplications, with the needed room inherited from the parent. All added definitions reduce identically, and the original residual rows are unchanged. Choose $`2D`$ within the [free quadratic range](when-all-quadratic-consequences-miss-the-wrong-address.md#freeing-two-coordinates).

Let $Y$ include the original $N$ block bits. The affine equations available at this cap vanish under the substitution on the entire block cube. Therefore $`h\ge N`$. With every pair of those bits included in $Y$, even $`h\ge N+\binom N2`$ because the nonconstant monomials are independent modulo constants. The same holds for any common shift or invertible change of these coordinates. Thus the first bound applies to arbitrary selections omitting at most $`N+\binom N2-4`$ directions in that case. The second argument separately allows any number of pivot tests with spanning pivots and $`r_*+3\le D`$. Both conclusions hold simultaneously on the same printed clauses at every proposal. For a score in $`[-1,1]`$ using the candidate only through these refutation outcomes, the absolute signed gap remains at most twice the original measurement exception $`m2^{-k^2}`$. No claim is made about smaller variable lists with a different $h$ or about a reader using other operations on the surviving equations.

## Checks and scope

[The check at `b8b868bfb`](../experiments/checking_the_missing_polar_directions_on_old_clauses.py) verified the two signed lists of $171$ old clauses on $66$ names and all $32$ symbolic proposals from the [earlier full signed run](when-all-quadratic-consequences-miss-the-wrong-address.md). The six independent directions were checked on the unlifted cubic control. That finite control refutes at degree four, so this computation does not give a lower bound with the product lift.

On $`6,7,8,11,13`$ directions the omitted example allows respectively $`6,7,8,11,13`$ dimensions by the shadow alone. Dropping the middle omitted direction leaves just one in each case. For $`t=3,4`$ a separate check uses a free second vector of variables, zero clique, the first two cross entries zero and just **one** later entry set to one. None of the seven trials forces $`Y_{f_1}=0`$ at degree three, all do at four. The check omits the other constraints on that second vector. It is not a degree separation for the original rank call.

Lean 4.19 checked `PricingMixedPolarMinors.replaceAll` at trust level zero with the standard three axioms. The algebraic rank and shadow arguments above remain separate. On the [positive hidden product](recovering-a-power-address-from-mixed-quadratic-equations.md#signed-check) with matrix dimensions three by two, all $511$ nonzero polar combinations have rank at least four. A nonzero observable star would give a rank-two form. Thus no pivot lowers its generic rank of eight. This confirms the importance of the hypotheses. Neither argument gives an unrestricted bound on the signed comparison.
