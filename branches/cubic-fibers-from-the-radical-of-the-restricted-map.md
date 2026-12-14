# Which cubic fibers survive a change of slicing direction?

On the [signed activation input](recovering-the-activated-cubic-system-from-one-hidden-map.md) every transverse direction gives the same partition of the structural solutions. The public words in a part form a coset of a single recoverable space of dimension $`8\binom n3`$. A part passes or fails as a whole. I obtain this partition directly in the output space, without choosing a transverse direction to filter the equations. The main distinction is between the common polar radical on a slice and the actual free directions. A vector in the former may still change a clause value.

## The data and the comparison

Use the legal-input promise of `7d533d184`. Write $F$ for the given vector of Boolean polynomials of degree at most two on the binary space $V$ of dimension $N$. In the hidden affine coordinates there are three bits $a,b,r$, old bits $`x_1,\ldots,x_n`$ with $`n\ge3`$, $`p=\binom n2`$ pair bits $`y_{ij}`$, $`t=\binom n3`$ triple bits $`z_{ijk}`$ and one free bit $`w_C`$ per signed corner $C$ of a triple. Indices within pairs and triples increase. The given outputs span the equations

```math
\begin{aligned}
 &ab+1,\quad y_{ij}+x_ix_j,\quad z_{ijk}+y_{ij}x_k,\\[0pt]
 &ra,\quad rx_i,\quad ry_{ij},\quad rz_{ijk},\quad rw_C+\alpha_C L_C .
\end{aligned}
```

Here $`\alpha_C`$ is zero or one. In $`L_C`$ each squarefree monomial of the indicator of the forbidden corner is replaced by its named bit, including $a$ for one. The equations in this display have distinct quadratic terms, so the mixing from these output coordinates to the received list is injective, including for redundant lists. The proof uses the displayed output axes to identify subspaces. The algorithm receives only the mixed list.

I grant the comparison at `720076cd9` and the Jacobian identities in [Canteaut, Couvreur and Perrin, v3, Propositions 14 and 16](https://arxiv.org/pdf/2103.00078v3#page=10) ([published version](https://doi.org/10.1109/TIT.2022.3166692)). A double difference is the linear part of a derivative, and the input and output linear maps transport that bilinear operation. Extended-affine equivalence also allows an additive affine correction. This prompted a separate check on the full values of the map. Searches for quadratic polynomial isomorphism, polar radicals, Jacobian ranks and more recent extended-affine tests for almost perfect nonlinear functions gave no direct solution of this one-list problem. Indeed any nonzero free-bit direction has derivative zero throughout half the domain, far outside the two-preimage condition. I found no relevant correction. The calculations here require no claim of novelty.

## First isolate the true free directions

Let $`B(v,u)=F(v+u)+F(v)+F(u)+F(0)`$. For subspaces, $B$ applied to the two spaces denotes the span of these vectors. On directions, a hidden coordinate denotes its linear part, written with a bar when needed. Recover $`K=\ker\bar r`$ by the basis rank test from the parent. The star at $r$ gives rank at least $`N-2`$ in every direction moving it. In every other direction the rank is at most $`3+n+\binom{n-1}2`$, strictly smaller. Define

```math
 U=B(K,K),\qquad R=\{v\in K:B(v,K)=0\},\qquad A=B(V,R).
```

* $U$ is the entire first line of output axes. Each occurs separately by evaluating on two hidden unit directions in $K$.
* $R$ moves only $`y_{in}`$, the triples and the free bits. Each other coordinate available in $K$ meets a surviving edge and can be detected by a contraction at its other endpoint.
* $A$ consists of the star axes indexed by these same directions. For **every** $`e\notin K`$, the map $`v\mapsto B(e,v)`$ on $R$ is the same isomorphism onto $A$. This follows both from the radical condition and from the separate endpoints of the star. In particular $`U\cap A=0`$.

Compute the linear map $`J:R\longrightarrow \mathrm{out}/A`$ given by $`J(v)=F(v)+F(0)\pmod A`$. Its image records exactly the changes to the late pair and triple definitions. All effects through the star and the linear activations are removed. Thus $`S=\ker J`$ is the space of free directions. For any one nonzero $u$ in $S$, the difference $`F(x+u)+F(x)`$ vanishes precisely when $`r(x)=0`$. Its value at physical zero determines the unknown offset of $r$. This step uses actual affine information.

In the parent construction, the polar support on the tangent space is the annihilator of $R$ there. Thus a linear combination of output rows passes its structural filter at $e$ exactly when it kills $`B(e,R)=A`$. On the correct slice, satisfying all filtered rows is precisely $`F(x)\in A`$. This enforces the anchor and every monomial definition. The clause part vanishes exactly when $`F(x)\in U`$ on this slice. The simultaneous test is $`F(x)=0`$. These descriptions do not depend on the selected $e$.

## A second rank gap recovers the old readings

First obtain $`D=\{v\in K:B(v,V)\subseteq U\}`$. This is the line moving only $b$ since every other tangent coordinate is a star endpoint. Its contraction with $K$ gives the anchor axis. Write $E$ for the inverse image of $`\mathrm{im}(J)`$ under the output projection modulo $A$, enlarged by this anchor axis. Now put

```math
 K_0=\{v\in K:B(v,K)\subseteq E\},\qquad M=B(K_0,K_0).
```

The surviving polar axes modulo $E$ are exactly the pairs on the first $`n-1`$ variables. Their joint radical $`K_0`$ is defined inside $K$ by setting these $`n-1`$ direction bits to zero. This uses the presence of at least two such bits. Within $`K_0`$ the only products left are the anchor and $`y_{ij}x_n`$. Consequently, for $`v\in K_0`$, the contraction on $K$ modulo $M$ has entries

```math
 \begin{aligned}
 &\bar x_n(v)\,\bar x_i(u) && (i\lt n),\\[0pt]
 &\bar y_{ij}(v)\,\bar x_k(u) && (i\lt j\lt k\lt n),
 \end{aligned}
 \qquad u\in K .
```

When $`\bar x_n(v)=1`$ its rank is $`n-1`$ by the first line. Otherwise all entries factor through $`\bar x_3,\ldots,\bar x_{n-1}`$, of dimension $`n-3`$. Testing a basis of $`K_0`$ therefore reads a **linear** functional there. Its kernel $L$ fixes all old readings inside the slice. The dimension of $`K/L`$ is $n$.

The [Lean check](../lean/LastBitByPolarContraction.lean) proves `LastBitByPolarContraction.lastBitRank` with $`m=n-3`$. The two lines above give its hypotheses of a surjective first projection and a remaining contribution through $m$ coordinates killed by that projection. Identification of those maps with the input is the argument above. With Mathlib `c44e0c8ee` on the search path, `lean +leanprover/lean4:v4.19.0 --trust=0 -DwarningAsError=true lean/LastBitByPolarContraction.lean` passed. The reported axioms were `propext`, `Classical.choice` and `Quot.sound`.

## Projecting and lifting

Choose any base point on $`r=0`$ and a basis for $`K/L`$. These choices just relabel the old readings by an affine bijection. Fix one reading. The polar on $L$ has only the anchor, of rank two. Split this translate of $L$ into its four cosets of the radical of that polar. In each coset $F$ is affine, so solve $`F(x)=0\pmod A`$ by ordinary elimination. Exactly one of the four systems has solutions. Indeed the anchor forces $`a=b=1`$, then each pair output and each triple output is fixed in that order. The solution space is a coset of $S$. This also proves that every permissible choice of right inverses in the parent's two layers gives this same coset. Any difference between the resulting representatives must be free.

On this entire coset $F$ has one value, the mixed vector of activated forbidden indicators. Its components are Boolean cubics in the new affine coordinates. Interpolate by the subset sums on old readings of weight at most three. The output span is exact since the output mixing is injective. Given a zero of the cubics the affine solve returns a physical word and a basis for every choice of free bits. Every public zero occurs this way since the anchor and $ra$ force $`r=0`$. A nonzero value rejects the whole coset.

[The independent implementation](../experiments/cubic_fibers_from_the_radical_of_the_restricted_map.py) takes the full mixed equations in `Reading(N, rows)` and provides `project`, `section`, `cubics` and `lift`. Only the tests know the original chart. The reader uses a polynomial number of eliminations on polynomial-sized spaces, including $`1+n+p+t`$ interpolation points. The four-coset loop first checks that the dimension is two. No exhaustive choice of directions is needed. Malformed lists can be declined and the correctness claims use the promise. Solving the resulting cubic system remains a separate task. Even without mixing, arbitrary ternary clauses are available.

## What is invisible to this reading?

Consider adding an affine map $`\Delta`$ with image in $A$. The polar and the extraction modulo $A$ are unchanged. The **original output vectors** coincide on every structural word if and only if there are $`c_i\in A`$ with

```math
 \Delta(x)= c_0 r(x) + c_1(a(x)+1) + c_2(b(x)+1).
```

To prove necessity, vary every free variable independently. Its coefficient has to vanish. On the resulting section the old bits and pair and triple labels give all nonconstant squarefree monomials of degree through three. Their independence together with one eliminates all those coefficients. What remains is an affine form on the anchor and center vanishing at $`(1,1,0)`$, component by component. Sufficiency follows by substitution. For these corrections the comparison on a single nonzero member of $S$ is also unchanged. No new physical zero can occur outside the original structural set since the anchor and $ra$ still have to vanish.

This characterizes equality on **all structural words**, including those rejected by the clause test. It is stronger than equality on the set of common zeros. It does not recognize a valid hidden origin. In particular, [the marker edit](recognizing-a-genuine-affine-origin-with-a-public-zero.md) at `b33ef1430` uses precisely $`a+1+r`$ along one free endpoint. On the enlarged family that can change legal status despite identical anchored outputs. Conversely adding just $a$ at the single active endpoint on three old bits complements its indicator. All polars agree and the seven accepted readings become their one-point complement. An unrestricted extended-affine correction would lose the witness statement.

## Checks against the received equations

The executable at `9a3fe9701` uses XOR evaluation on the whole cube for the smallest cases. In the table a mask denotes the set of forbidden readings. The last column counts directions $`u\in R`$ with $`F(x+u)+F(x)\notin U`$ on the low slice. It tests the failed shortcut of treating a general radical shift as a free shift.

| Forbidden readings | Structural words | Public zeros | Shifts changing the clause part |
|---|---:|---:|---:|
| None | 2,048 | 2,048 | 0 |
| Zero only | 2,048 | 1,792 | 1,024 |
| Zero and six | 2,048 | 1,536 | 1,536 |
| Zero through six | 2,048 | 256 | 1,792 |
| All eight | 2,048 | 0 | 1,792 |

* With seeds 473 and 91 from `f7ab6ef3f`, all 256 activation masks at both center offsets matched the exact cubic spans, old readings, lifted representatives modulo $S$ and rejection decisions. Independently generated lists used seeds 113 and 214 with redundant mixed rows. For each of 16 lists the check enumerated all 262,144 physical words and verified the filter on all 131,072 transverse directions by comparing their contractions on a basis of $R$. It also checked their contraction with the direction moving $b$ modulo $U$. Every structural word appeared exactly once among the cosets of size 256.
* To exercise the original reader itself with a different transverse $e$, let $`e_0`$ be its first unit choice. Precompose the input with $`x\mapsto x+r(x)(e+e_0)`$. This affine involution is the identity on the low slice and sends the unit direction to $e$. I tested all available unit choices and seven additional draws per list. Seed 214 gave two different labelings in 16 trials on each mask tested. The cosets agreed. These are selected full replays, separate from the exhaustive contraction check.
* At four bits, both offsets of the signed pair in `7d533d184` gave no reading for head zero and just old word eight for head eight. That reading had 32 free bits. At five bits the single-corner control gave 28 readings with 80 free bits. These counts use equality of cosets by linear algebra.
* At 543 physical bits the scope test uses the writer of `caf7df67e` and its supplied coordinates solely to check the marker equation. In both pairs seven of the 629 received rows changed. Their change vector is exactly the polar contraction of the center direction with the marker's free direction times $`a+1+r`$. On the 256 canonical anchored words the two pairs respectively kept 43 and 32 accepted readings, each with 448 free bits. The perturbation is nonzero at the original chart origin. I grant the separate recognition proof and do not run a recognition test here.

## Effect on the ordered reader

The [ordered reader](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md) also contracts later polars with a right inverse of the first pair layer. This is independent of the choice for a more specific reason. For a given first-layer increment both lifts fix the center, old bits and anchor bits. Their difference fixes all early pairs too, so lies in $R$. Its contraction with every tangent direction vanishes. Adding a first-layer or anchor row to a later row also makes no change to this contraction since all its polar factors were fixed. Changing the transverse direction merely changes the extension of the resulting covectors off $K$. Thus the tensor on $K$ agrees up to the corresponding choices of bases.

The extra rank test simplifies extraction on legal inputs. It changes neither the unrestricted witness question nor either complexity-class objective.
