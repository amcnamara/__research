# One public word from hidden trigger products

**One can recover the assignment imposed by a whole group of hidden controls, even when the remaining equations are arbitrary quadratics.** If the resulting restriction has a solution covered by the [binary clause reader](finding-binary-clauses-in-a-mixed-public-quadratic-system.md), this gives a deterministic first verified pair in the [public SAT construction](verifying-a-public-pair-without-a-supplied-lift.md). The public input supplies no assignment, directions, address or lift.

A family below has exponentially many genuine words but exponentially small density among primary assignments. Every nonzero mask on its equations has growing rank in the affine identity test. The equations have a basis of affine products, so no linear consequence common to all those products can expose a proper subspace containing just the binary base. Even the solution set admits no affine change of its primary coordinates into a 2-CNF relation.

## What the public reader guarantees

Apply the [signed acquisition](one-public-selector-before-completing-the-multiplication-table.md#signed-acquisition-and-the-address-tests) of `ae9ec42b` to the proper signed triples. It produces Boolean quadratics $F$ on $n$ primary bits, with a section to all original variables. Work over the two-element field. Equations mean value zero and all products are multilinearized.

Suppose an unknown affine coordinate system splits the bits into old variables and $`h\ge2`$ controls. Let $`L=U\oplus Z`$ be the space of linear forms, where $U$ consists of old forms and the $`z_i`$ form a basis of $Z$. Write $`p_1,\ldots,p_r`$ for independent old linear forms spanning a nonzero space $P$. The only structural assumption is that the row span of $F$ has generators

```math
 G(\text{old}),\qquad (z_i+c_i)(p_j+a_j)
 \quad(1\le i\le h,\ 1\le j\le r).
```

Here $G$ is any list of old quadratics. It can include affine equations and arbitrary dependencies. None of the generators need appear as rows. Any one active control forces $`p_j=a_j`$ for every $j$. Call these equalities the active slice, which also permits every control to be inactive.

**Recovery claim.** A deterministic polynomial list contains this affine slice, expressed in the public coordinates. It works even for inconsistent $G$. The [implementation](../experiments/recovering_public_patterns_for_hidden_trigger_products.py) at `99b0e7bd` tests each proposed slice by Gaussian elimination followed by `4adac7e7`. Hence it finds a word whenever there is a presentation as above whose active slice is satisfiable and whose remaining equations meet the binary reader's promise. Concretely it suffices that the degree-three closure of the residual contain the unary and binary clauses in some affine chart that describe its solutions. This includes a slice on which all old equations vanish. An alternative polynomial witness test may be used on every slice with its own coverage condition.

Every word is checked in $F$ and then expanded and rechecked on the original triples. Failure means no word was found. In particular unsatisfiability of the active slice alone says nothing about solutions with all controls inactive.

## Recover the space of constrained forms

Let $`V=L^*`$ be the space of directions. The polar of $f$ has values $f(v+w)+f(v)+f(w)+f(0)$ and lies in the exterior square of $L$. Take the span $S$ of the public polars. In the hidden chart

```math
 S=S_0\oplus(P\wedge Z),\qquad S_0\subseteq\bigwedge^2 U.
```

Compute all $X$ on $L$ satisfying $`D_X S\subseteq S`$, where $`D_X(b\wedge c)=Xb\wedge c+b\wedge Xc`$. This is linear elimination. Take the **unital associative algebra** $A$ generated on $V$ by the transposes. Close under composition explicitly. Even one eight-coordinate example below starts at dimension 26 and closes at 40.

The [previous graph calculation](one-saturation-for-hidden-classes-of-binary-clauses.md) deals with a span of coordinate wedges. [Dani and Mainkar, Proposition 4.1](https://people.se.cmich.edu/maink1m/trans.pdf#page=6) describes the real graph shears with the complementary convention. Here $`S_0`$ need have no graph basis. We need only one full block in a layer, with no classification of the other blocks.

First $`X(P)\subseteq P`$. In $`D_X(p\wedge z)`$ the component in $`\bigwedge^2 Z`$ is the $Z$ component of $Xp$ wedged with $z$. It vanishes for every $`z\in Z`$. Two independent $z$ suffice to force $`Xp\in U`$. Project the mixed component to $`(U/P)\otimes Z`$ to obtain $`Xp\in P`$.

For analysis define

```math
 H=\{v\in V: P(v)=0,\ \iota_v S\subseteq P\},
 \qquad W=\{w\in L:w\wedge P\subseteq S\}.
```

Contraction $`\iota_v`$ fixes the first argument of a polar. We have $`U^\perp\subseteq H`$ and $`Z\subseteq W`$. Both $H$ and $`W^\perp`$ are invariant under $A$. Indeed $`XW\subseteq W`$ by differentiating $`w\wedge p`$ and using $`XP\subseteq P`$. For $`v\in H`$ and $`s\in S`$, $`\iota_{X^*v}s=\iota_v D_Xs+X\iota_v s`$ lies in $P$, and $`X^*v`$ annihilates $P$.

For every $`d\in H`$ and $`w\in W`$ the rank-one operator $`d\otimes w`$ sending $v$ to $w(v)d$ lies in $A$. Its transpose acts by the derivative $`s\mapsto w\wedge\iota_d s`$ on polars. Put $`H_0=H\cap W^\perp`$ and $`W_0=W\cap H^\perp`$. The spans

```math
 H_0\otimes W,\qquad H\otimes W_0
```

are two-sided ideals by invariance. Each squares to zero, so both belong to the Jacobson radical $J$ of $A$.

### The first layer seen by the controls

Use the standard radical algorithm over the binary field. The established dependency **CIW97** is [Cohen, Ivanyos and Wales, 1997, Definition 6 and Theorem 7](https://doi.org/10.1016/S0022-4049%2897%2900010-8), also given as [Theorem 6.3.2 and Algorithm 6.3.3](https://d-nb.info/961481226/34#page=28). Starting with $A$, at $`s=1,2,4,\ldots\le n`$ retain $X$ for which the coefficient of $t^s$ in $`\det(I+tX)`$ and in every $`\det(I+tXY)`$ vanishes, with $Y$ running over a basis of the current space. At each stage those tests are linear in $X$ on that space. The successive ideals retain $J$, and nonzero eigenvalue multiplicities are divisible by $2s$ after the step. The last space is $J$. Computing the coefficients by truncated Schur complements uses polynomial time. Ordinary trace alone loses information in characteristic two.

Compute the invariant layers

```math
 K_0=0,\qquad K_{i+1}=\{v:Jv\subseteq K_i\}.
```

Nilpotence of $J$ makes the layers exhaustive. The algorithm tries them all. For the proof take the first $`K=K_i`$ seen by some $`w\in W`$ and write $`R=K_{i-1}`$. Thus $`R\subseteq W^\perp`$. Applying $`H\otimes w`$ to a vector seen by $w$ gives $`H\subseteq K`$. Applying the first square-zero ideal gives $`H_0\subseteq R`$. The second ideal forces $`W_0`$ to vanish on $K$, since otherwise it would send a vector of $K$ to every element of $H$, some of which are outside $R$. By finite-dimensional duality, $`K\subseteq H+W^\perp`$. Consequently

```math
 K/R=((H+R)/R)\oplus((K\cap W^\perp)/R).
```

The first summand is $`H/H_0`$. Both summands are invariant. On the first, the rank-one operators above give the full matrix algebra and vanish on the second. Indeed the restrictions of $W$ span the dual of $`H/H_0`$ by the definition of $`H_0`$. The projection to the first summand therefore belongs to the induced algebra and to its commutant. Every member of the commutant preserves the first summand and acts by a scalar there.

Compute the commutant on each quotient by linear equations. Split simultaneously on its basis, retaining both binary eigenspaces where nonzero. The first summand occurs as an entire common eigenspace, since the projection separates it from the second. This procedure is polynomial even off promise. The two children within any current subspace have zero intersection, so the sum of dimensions never increases.

### Remove the error in a lift

For each vector of the resulting bases take any lift $x$ into $K$. Compute a basis of the operators $`Y\in A`$ vanishing on $R$. Test a basis of the span of their images $Yx$.

For a nonzero class in the first summand, $x=d+r'$ with $`d\in H`$ and $`r'\in R`$. Every such image is in $H$. Some $`w\in W`$ sees $x$ and kills $R$. The available operators include $`d'\otimes w`$ for every $`d'\in H`$, so the images span $H$. At least one tested direction $v$ therefore has $`z_i(v)=1`$ for some $i$. Now

```math
 \iota_v S=P
```

by the definition of $H$ and contraction of $`p\wedge z_i`$ for every $`p\in P`$. Computing these spans gives a polynomial list of candidates for $P$. No hidden block or distinguished layer is passed to the code.

## Recover all the imposed bits together

For a proposed $P$ recompute $H$ by linear constraints from the displayed definition. Use any basis of $P$, still denoted $`p_j`$, and call the desired values in this basis $`a_j`$. Changing basis preserves all control products by linear combination. Define maps to the public output space by

```math
 L_0(v)=F(v)+F(0),\qquad
 \iota_v B_F=\sum_{j=1}^r D_j(v)p_j,\qquad v\in H.
```

Here $`B_F`$ is the vector of row polars. All these maps are linear on $H$. For $`L_0`$ this uses $`B_F(v,w)=0`$ for $`v,w\in H`$, since the contraction lies in $P$ and $P$ vanishes on $H$.

Start at $E=H$ and repeat until stationary the replacement

```math
 E\longleftarrow \{v\in E:L_0(v)\in D_1(E)+\cdots+D_r(E)\}.
```

For the correct $P$, no step loses any pure control direction in $`U^\perp`$. For such $v$ the identity $`L_0(v)=\sum_j a_jD_j(v)`$ holds on the old rows and every product generator, hence on all public rows. It uses only the vectors $`a_j v`$ as preimages. At stationarity choose a linear section by elimination to obtain endomorphisms $`M_j`$ of $E$ with

```math
 L_0(v)=\sum_j D_j(M_jv).
```

Fix a control $`z_i`$ for analysis. For each $j$ some linear combination $`t_j`$ of public outputs gives exactly $`(z_i+c_i)(p_j+a_j)`$. On $E$ we have

```math
 t_j D_\ell(v)=[j=\ell]z_i(v),\qquad
 t_j L_0(v)=a_jz_i(v).
```

It follows that $`z_i M_j=a_jz_i`$ for **every** choice of section. The restriction of $`z_i`$ to $E$ is nonzero since $E$ contains $`U^\perp`$. Thus the list of common left eigenlabels includes the desired assignment. Its size is at most $`\dim E`$ by the same splitting bound. There is no need for the matrices to commute.

### Cost and the two verified addresses

The algebra has dimension at most $n^2$. Multiplying an independent queue on the left by the initial generators adds at most $n^2$ independent elements. Each radical layer and each descending restriction either stops or changes dimension by at least one. There are at most $n$ basis vectors from the common eigenspaces over all layers in total, since the layer dimensions sum to $n$. Each lift gives at most $n$ image directions, hence at most $n^2$ candidate spans and at most $n^3$ slice trials. Every step, including all residual calls, takes polynomial time on either outcome.

On a verified assignment, [`first_pair`](../experiments/trace_obstruction_to_a_binary_chart_for_hidden_triggers.py) at `0a670d75` returns the original [indexed selector](../experiments/compressed_public_address_on_a_verified_sat_assignment.py). Its `first_address()` iterates over the ones of the first syndrome. XOR with the public shift adds the two designated core rows to give its mate. This uses the order-twenty one-percent print and either public forced bit. By [the exact half-chain split](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) at `3743784e`, the two costs are at most $`649/2^{20}`$ in units of the dense length, below the guaranteed radius. Both [physical checks](../experiments/verifying_a_public_pair_without_a_supplied_lift.py) at `5ce4818e` give `verified`. In particular a zero returned with `decline` would be insufficient. The full output and the two checks are polynomial at this fixed order. On NO the algorithm cannot emit a false pair because it first requires a verified assignment. On every covered YES the success probability is one.

## Why a short list of equation masks can miss every choice

Use [the five products](../experiments/receiving_every_projected_mask_on_the_signed_clauses.py) at `8c12b067`. Number the old bits starting at zero. Write $`L_c`$ for the XOR on positions selected by the bit mask $c$. Add $k$ further disjoint pairs, so there are $s=8+2k$ old bits. Use the equations

```math
 x_{2i} x_{2i+1}=0 \quad (0\le i\lt s/2),\qquad
 q=(1+L_{28})(1+L_{158})=0,\qquad
 z_i(x_j+a_j)=0
```

for every control and every old bit, with $a$ the old word of integer value two. This word satisfies all the old rows. The active slice leaves only free controls. Omitting $q$ gives a binary base. Every generator is a product of two independent affine literals and their polars are independent. In particular a homogeneous linear consequence in the row selectors vanishing on all products must vanish everywhere. This covers the earlier [cubic support test](reading-a-mixed-public-equation-from-affine-support-identities.md) and the [formal-point refinement](test-linear-filter-identities-on-evaluation-tensors.md).

At $k=0$ the old base has 81 words, of which 61 pass $q=0$. The 20 rejected words affinely span exactly the common zero flat of $`L_{28}`$ and $`L_{158}`$. Each additional pair contributes three options of full affine span. The total number of true words is

```math
 61\cdot3^k+2^h-1 .
```

Indeed all old solutions work with controls zero and just $a$ works with any other control setting. Take $k=h$ even and growing. Uniform primary sampling has success at most $`(61/256)(3/8)^h+1/(256\cdot4^h)`$. The [output-sensitive enumeration](extending-public-evaluation-spaces-with-two-extra-degrees.md) at `1430292f` covers the fixed small examples, including 64 words at $h=2,k=0$. Its polynomial input-only bound for a capped complete list requires a polynomial number of solutions.

For the [identity projection](short-lists-of-hidden-equations-from-affine-identities.md) at `fde2c3f9` take a nonzero functional $`\mu`$ on the equation span. For every identity $`\sum_g \ell_g g=0`$ with affine multipliers, form $`\sum_g\mu(g)\ell_g`$. The dimension of these affine forms is the rank being tested. It is unchanged by either basis change. Here **the minimum rank is exactly $`h+2`$**.

* If $`\mu`$ detects any old generator $g$, write $`g=\sum_j(x_j+a_j)b_j(x)`$ with affine $`b_j`$ by expanding at $a$. For each $i$, compare $`z_i g`$ to the sum of the corresponding products with multipliers $`b_j`$. The resulting $h$ affine forms have independent control parts. If $g=LM$, its identities with multipliers $1+L$ and $1+M$ add two independent old forms.
* Otherwise pick $`g=z_i(x_j+a_j)`$ detected by $`\mu`$. The annihilators $`1+z_i`$ and $`1+x_j+a_j`$ give the first control and old directions. Swapping the control index in $`z_l g=z_i[z_l(x_j+a_j)]`$ gives all remaining control directions modulo the first. Swapping the old index via $`(x_t+a_t)g=(x_j+a_j)[z_i(x_t+a_t)]`$ gives the other old directions modulo the first. This already gives rank at least $h+s$ by considering the linear parts.
* For the functional selecting just $q$, every resulting form vanishes on the rejected words. They all have controls zero since $a$ satisfies $q=0$. Their affine hull therefore has codimension $h+2$, giving the matching upper bound.

Thus even replacing the intended equation by some other mask cannot bring this family within any fixed rank cutoff.

## Why a different binary chart cannot solve the whole system

On the 61 old words at $k=0$ the evaluation matrices through degrees one and two have ranks 9 and 32. These are small exhaustive computations on the displayed equations. The old words have full affine span and the degree-two vanishing space has dimension $37-32=5$, exactly the old rows. Adding an independent pair with settings $00,10,01$ preserves full affine span and adds just its product to that vanishing space. In a vanishing quadratic the constant-in-the-pair part vanishes by testing $00$, and testing $10,01$ separately makes both affine coefficients zero by the old affine span.

For the whole family set all controls to zero. This removes the old part of any vanishing quadratic modulo the old rows. Now vary every control at $x=a$. All control-control coefficients vanish and each control coefficient is an old affine form vanishing at $a$. Thus the full degree-two vanishing space is precisely the row span, and there are no nontrivial affine equations.

The [binary chart argument](finding-binary-clauses-in-a-mixed-public-quadratic-system.md#implications-recover-every-needed-low-row) at `24506432` shows that for a full-affine-span 2-CNF relation the polars of this space are the span of coordinate wedges in some basis. For such a graph span the derivative preserver has the matrix units allowed by neighborhood containment. Under the trace pairing $`\mathop{\mathrm{tr}}\nolimits(XY)`$ the units paired with their reverses are nondegenerate, including the entire diagonal blocks of equivalent vertices. Hence the trace kernel is supported only on strict comparisons and is nilpotent. These properties are invariant under conjugation.

For our example the trace kernel contains a **nonzero idempotent**. Here is a direct proof.

1. Since $P=U$, every preserver maps $U$ into $U$. The old part $b$ of the image of a control form must satisfy $`b\wedge U\subseteq S_0`$. A nonzero $b$ would require dimension at least $s-1$, whereas $`\dim S_0=5+k\lt s-1`$. Thus the control and old actions separate.
2. In the old action, the only extra polar beyond the matching edges is $`Q=(x_2+x_3+x_4)\wedge(x_1+x_7)`$. Differentiating any one matching edge gives only terms incident to that pair. Some cross term of $Q$ is disjoint from it, so $Q$ cannot occur in this derivative. Only that matching edge can remain. This forces each matched two-space to be invariant.
3. Compare the coefficients of $`x_1\wedge x_2`$ and $`x_7\wedge x_2`$ in $`D_X Q`$. They must agree. Differentiating the first factor contributes the same amount to each, and differentiating the second contributes $`X_{11}`$ and $`X_{77}`$. Therefore $`X_{11}=X_{77}`$ for every preserver.
4. The projector onto positions 1 and 7 along the other coordinates preserves the span under differentiation. It sends $Q$ to $Q$ and each other generator to itself or zero. Its trace pairing with every preserver is zero by step 3.

This excludes any affine 2-CNF chart on these primary variables. The earlier degree-two [closed-space test](one-public-selector-before-completing-the-multiplication-table.md) is also empty. A nonconstant prior form would require its linear part $v$ to satisfy $`v\wedge L\subseteq S`$. Wedging with the controls kills the possibility of a control component, and the dimension bound from step 1 excludes an old component. The constant alone is not stable. The active slice still fixes the old assignment outright.

### A signed realization at every growing size

For even $`h=k\ge2`$ let $T$ contain the matching rows and all cross products. Replace the first matching row by the sum $D$ of all matching rows and add $D$ to every other original row in $T$. Write these new rows as $`t_i`$. Print $`q+\sum_i t_i`$ and all $`q+t_i`$. This is invertible because the number of $`t_i`$ is even. Every displayed row contains $q$ in this basis. The matching sum has polar rank $s$. Each $`q+t_i`$ has rank at least $s-4$ by subadditivity. The old-coordinate restriction of $`\sum_i t_i`$ contains just the matching without its first pair, giving the same bound after adding $q$.

The polar rank bound $`s-4\ge8`$ persists after affine scrambling. Each row therefore uses at least four product terms. The [signed generator](../experiments/testing_public_signed_triples_without_a_complete_border.py) at `encode` shares one signed AND per quadratic monomial, with the switch corrections in the linear terms. A parity chain has a fresh internal wire at each step and leaves the last parity check on three distinct names. The scopes are recognizable after signing and shuffling. Seven forbidden corners set the three constants. Each product has its own output, its ternary clause and two binary links after substitution of constants. The parity triples have four forbidden corners and a wire outside the gate names. Every primary occurs in some product because the matching and the cross products have no common radical. Thus the parser recovers the span up to the public ordering and signs, with no free chain bits. The number of clauses is polynomial in $h$.

## Checks, limits and replay

The [primary and signed controls](../experiments/growing_product_conditions_with_a_hidden_free_choice.py) and [ambiguity checks](../experiments/check_ambiguous_directions_of_a_hidden_trigger_space.py) are at `453b778f`. At $k=0$ both ordinary `decide` and the full single-row omission search declined each signed input. The affine contraction, cubic Pfaffian and rank-two list tests gave no witness. The new reader gave the following results in the received primary order.

| Controls | Clause counts | True words per sign | Returned primary masks |
|---|---|---|---|
| 2 | 2,338 and 1,990 | 64 | 12 and 17 |
| 3 | 3,484 and 3,201 | 68 | 40 and 238 |
| 4 | 4,965 and 5,641 | 76 | 134 and 241 |

Two inconsistent 3,214-clause controls gave no word and had no satisfying primary assignment by exhaustive evaluation. The complete-list solver recovered all 64 at cap 64 in the small comparison and refused cap 63. For the growing family the tested $h=2,4,6$ counts from the formula are 552, 4,956 and 44,532. The ranks of the intended masks were 4, 6 and 8. The [signed rank and chart test](../experiments/trace_obstruction_to_a_binary_chart_for_hidden_triggers.py) at `0a670d75` recovered the addresses on both signs with 6,486 and 6,780, then 32,149 and 31,481, then 91,850 and 88,595 clauses. The six minima of the displayed polar ranks were respectively 10, 10, 14, 14, 18 and 18. The optional trace check observed eight idempotents of rank two and sixteen of rank four in the six-dimensional kernel across all twelve signed examples.

For all twelve examples, `Selector` produced and checked original order-twenty lead and stitch probes at $`Q=2^{38}`$. It appends a separate forced bit of the requested sign. The marked source name returned by `encode` has a chosen polarity and can take either value across solutions. The [independent enumeration](extending-public-evaluation-spaces-with-two-extra-degrees.md#which-bit-the-shortened-calls-used) tests the distinction on related signed inputs. The two selected $k=0,h=4$ words happen to agree at that name with the requested sign, as checked before the **shortened** two-axis replay. On the latter, both endpoints verified on all 3,144,952 rows. The weights were 270,336 and 306,240 on one sign and 270,336 and 306,242 on the other. Full-length acceptance follows from the split theorem. The probes sample the original rows without traversing the full print.

On 120 small instances with arbitrary old quadratic rows, affine disguises and row dependencies, the intended pattern appeared on the first layer in 96 and the second in 24. On the seven-variable control the unreduced commutant's chosen basis missed the intended span, and the second layer supplied it. A separate chain $`d_0=0`$, $`d_i=x d_{i-1}`$ removed one possible nuisance direction at each of six steps before retaining just the two controls. The exterior traces agreed with 224 principal-minor sums. Four copies of the same triangular action had successive ideal dimensions 3, 3, 1, 1.

The active-slice qualification is essential to this reader. Take two controls with every $`z_i x_j=0`$ on six old bits and impose $`1+x_0x_1+x_2x_3+x_4x_5=0`$. All 28 solutions have inactive controls. The recovered active slice is inconsistent and all other trials declined. This example has the small residual exploited in [counting after failed evaluations](counting-after-every-closed-evaluation-fails.md). The general missing step is to produce a witness when no recoverable slice has an accessible solution. The argument gives neither unrestricted public pair production nor either resolution of P versus NP.

[SeparatingHiddenTriggers](../lean/SeparatingHiddenTriggers.lean) at `36360086` proves `layer_block` under the two radical action hypotheses, `lift_from_layer` for a spanning family of operators killing the preceding layer, and `shared_label` given the section and the coordinate tests. The latter uses the restricted space $E$ as its domain. The simultaneous splitting bound is the earlier [independent eigenlabel lemma](../lean/IndependentBooleanBorderLeaves.lean). Lean 4.19 at trust zero reports `propext`, `Classical.choice` and `Quot.sound` for the three new declarations. The algebra construction, the two square-zero ideals, the cost proof and the computational checks are separate.

The following passed from clean archives, using mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` for Lean.

```sh
python3 -B experiments/growing_product_conditions_with_a_hidden_free_choice.py
python3 -B experiments/check_ambiguous_directions_of_a_hidden_trigger_space.py
python3 -B experiments/trace_obstruction_to_a_binary_chart_for_hidden_triggers.py
lean --trust=0 -DwarningAsError=true lean/SeparatingHiddenTriggers.lean
```
