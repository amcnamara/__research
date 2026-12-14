# Finding an affine retraction when the active forms mix

December 14, 2026. Working proof and [public reader](../experiments/finding_a_public_retraction_from_an_enlarged_space_of_forms.py) at `52b4f3d4b`. This removes **all** activation-space invariance assumptions in the [simultaneous flag theorem](choosing-affine-retractions-from-mixed-public-equations.md#iteration-without-a-preferred-ordering) at `78f1956a2`. The proof finds one useful restriction from the signed input. It does not list assignments or require that all possible moves be offered.

## Claim and input

Take proper signed triples in the syntax of [the public parser](../experiments/acquiring_a_partial_multiplication_space_from_signed_triples.py), or directly a system of Boolean quadratics. Work over the binary field. The dimension after parsing is $n$. Write $Y$ for the primary solutions and $`I_d(Y)`$ for all square-free polynomials through degree $d$ vanishing on them. Use the [same static rule](choosing-affine-retractions-from-mixed-public-equations.md#what-is-available-on-a-public-child) with fixed allowance $`e\ge1`$. After degree-three saturation take the rows through degree two and multiply by monomials with sum of degrees at most $`2+e`$, charged before cancellation. Keep the entire part of the resulting span through degree two. Assume this gives $`I_2(Y)`$. This promise applies on both answers.

After parametrizing the affine hull, impose the following additional promise only on YES. In **some** affine chart a point is $`(u,y_1,\ldots,y_m)`$. Each flag $`y_i`$ may be set to zero in any solution without changing the other coordinates. With all flags zero the old coordinates $u$ range over $C$. Assume that $C$ admits no affine hyperplane retraction and $`\dim I_2(C)\le k`$ for fixed $k$. The input supplies none of the chart, number of flags, order or equations for $C$. Arbitrary invertible row and affine input changes are allowed at the quadratic interface.

**Result.** With `last` and `shift_bound` both set to $k$, the reader obtains one checked word deterministically in time polynomial in input size on this promise. Default values are $`e=2`$ and $`k=1`$. Empty systems on the promise are recognized at entry. All attempts still cost polynomial time outside the promise, where `outside` is inconclusive. We use [the earlier signed lift](choosing-affine-retractions-from-mixed-public-equations.md#mixed-signed-returns) to reach both physical checks.

Clearing the other flags from any point shows that its old coordinates lie in $C$. In particular $C$ spans the old affine space. Each remaining flag occurs somewhere by full span, hence also occurs alone over some old point. These facts preserve full affine span on deleting any subset of flags.

## Recover one more dimension

Write $L$ for the linear forms, $`V=L^*`$ for directions and $S$ for the span of the alternating polars of $`I_2(Y)`$. Fix one flag $z$ in the hidden chart, writing the same symbol for its linear part when working in $L$. Regard the remaining coordinates as the base. Write $P$ for the linear parts of affine equations on the base holding whenever $z=1$. Splitting a quadratic into its constant and linear coefficients in $z$, and using that the one slice is contained in the zero slice, gives

```math
 S=S_0\oplus(z\wedge P).
```

Here $`S_0`$ uses only base forms. A derivative preserver is a linear endomorphism $X$ of $L$ such that $`D_X S\subseteq S`$, where $`D_X(p\wedge w)=Xp\wedge w+p\wedge Xw`$. If $P$ is invariant under all of these, the [previous acquisition test](choosing-affine-retractions-from-mixed-public-equations.md) at `97a65952e` already offers a move. This includes $P=0$. The new reader tries that list first.

Otherwise set $`Q=P+\langle z\rangle`$. For **every** preserver $X$, the mixed component in the derivative of $`z\wedge p`$ gives $`Xp\in Q`$ for $`p\in P`$. For some preserver $`X_0`$ the coefficient of $z$ on the image of base forms defines a direction $d$ nonzero on $P$. Extend it by $`z(d)=0`$. The mixed components in $`D_{X_0}S_0`$ give $`\iota_d S_0\subseteq P`$. Choose $`p\in P`$ with $`p(d)=1`$. For any $X$, the base part $w$ of $Xz$ satisfies $`w\wedge p\in S_0`$. Therefore

```math
 w+w(d)p=\iota_d(w\wedge p)\in P.
```

So $Q$ is invariant. It also has two independent directions of variation among

```math
 T=\{v\in V:\iota_v S\subseteq Q\},\qquad
 W=\{w\in L:w\wedge Q\subseteq S\}.
```

More precisely, both the pure flag direction $b$ and $d$ lie in $T$ and their evaluations on $Q$ are independent. Also $`z\in W`$.

## A polynomial list containing this space

Generate the unital algebra $A$ of the transposed preservers on directions. The invariants needed for [the earlier radical calculation](one-public-word-from-hidden-trigger-products.md#the-first-layer-seen-by-the-controls) hold with $T$ in place of its $H$.

* For $`v\in T`$, contraction of $`D_X s`$ by $v$ gives $`X\iota_v s+\iota_{X^*v}s`$. This puts $`X^*v`$ in $T$. Differentiating $`w\wedge Q`$ likewise shows $W$ invariant on forms. Thus $`W^\perp`$ is invariant on directions.
* For $`v\in T`$ and $`w\in W`$, the operator $`t\mapsto w(t)v`$ belongs to $A$. Its transpose acts by derivation on $s$ as $`w\wedge\iota_v s`$.

For clarity, the rank-one argument uses no assumption that $T$ annihilates $Q$. Let $`T_0=T\cap W^\perp`$ and $`W_0=W\cap T^\perp`$. The two subspaces $`T_0\otimes W`$ and $`T\otimes W_0`$ are square-zero ideals of $A$, hence lie in its Jacobson radical $J$. Use the established **CIW97** computation from [Cohen, Ivanyos and Wales, Theorem 7](https://doi.org/10.1016/S0022-4049%2897%2900010-8) as in [the prior implementation](../experiments/recovering_public_patterns_for_hidden_trigger_products.py) at `99b0e7bd`. Form the layers $`K_0=0`$, $`K_{j+1}=\{v:Jv\subseteq K_j\}`$. At the first $`K=K_j`$ seen by $W$, put $`D=K_{j-1}`$. Then $`D\subseteq W^\perp`$. Applying the rank-one operators gives $`T\subseteq K`$. Applying the first ideal gives $`T_0\subseteq D`$. The second forces $`W_0(K)=0`$, since otherwise $`T\subseteq D`$ despite $`z(b)=1`$. Consequently $`K\subseteq T+W^\perp`$ and

```math
 K/D=((T+D)/D)\oplus((K\cap W^\perp)/D).
```

The first summand carries all matrix units acting by zero on the other. Projection onto it belongs to the algebra and commutes with it. The commutant therefore preserves the summand and is scalar on it. Splitting into simultaneous binary eigenspaces for the commutant finds the entire summand. For a lift of any of its nonzero basis vectors, the operators killing $D$ give images in $T$ and include **all** of $T$ among the images, by using a form in $W$ seeing that vector. The existing `directions` procedure already takes a basis of these images at every candidate. This justifies using a list of vectors spanning $T$ within the ambient list.

In that basis choose a $v$ seen by $z$. Its contraction $`P_v=\iota_v S`$ lies in $`Q\cap v^\perp`$, and contains $`p+p(v)z`$ for every $`p\in P`$. Thus equality holds. The restriction of $T$ to $Q$ has rank at least two, so some other basis element $u$ is seen by $`P_v`$. Alternation gives a form in $`P_u`$ nonzero on $v$. Both contraction spaces are proper in $Q$, since each is annihilated by its own direction and both directions act nontrivially on $Q$. Hence

```math
 Q=P_v+P_u,\qquad \dim Q=1+\max(\dim P_v,\dim P_u).
```

Enumerate exactly such sums of two distinct nonempty contraction spaces from the list, retaining the rank-at-least-two test. The code computes $`T^\perp`$ as the span of contractions of $S$ by $`Q^\perp`$. No layer, direction or proposed sum needs to be distinguished in advance.

## Find the affine labels and test a displacement

For each trial $Q$, find the nonzero affine bits $`g\in\langle1,Q\rangle`$ for which $g=1$ on a solution forces one value of **every** form in $Q$. Call such a bit an atom when it is nonconstant. For each basis form $p$ split the current space of possible $g$ by linear elimination into the two kernels

```math
 pg\in I_2(Y),\qquad (p+1)g\in I_2(Y).
```

These are two alternative tests. The two kernels have zero intersection by full affine span. The implementation first checks independence of the affine basis modulo the available rows, so the same dimension bound holds without the promise. The sum of dimensions never grows. On the promise each surviving bit is the indicator on $Y$ of its corresponding value of $Q$. Indeed it is one somewhere, and depends only on $Q$. The bit is unique for that value by full span. Distinct atoms have disjoint one sets on $Y$. In particular the actual affine flag $z$, including its sign, occurs in this list for the true $Q$.

Pick **any** representative $a$ for the values of $Q$ attached to an atom $g$. For the current low basis $R$ seek $x$ with

```math
 x\in a+T,\qquad g(x)=0,\qquad f(x)=f(a)\quad(f\in R).
```

Any hit gives a move with test $g$ and displacement $`v=x+a`$. We have $`g'(v)=1`$. Every $`\Delta_v f`$ is constant on $`a+Q^\perp`$ by contraction, and zero there by testing at $a$. This covers all solutions with $g=1$. This argument does not require $a$ itself to solve the equations. For the true flag the pure displacement $b$ is feasible because some solution lies on that label, and its translate is a solution.

The first version at `b886e6ce6` tried just these equations. The new step additionally tries the other atoms all zero or exactly one of them one, with $g$ still zero. When there are no other atoms use the original trial alone. The true displacement still occurs in one of these trials. The values at $`a+b`$ agree on $Q$ with those at an actual cleared solution.

On each trial parametrize the linear pins and eliminate affine consequences of the remaining row span until there are none. If at most $k$ rows remain, multiply their Boolean zero indicators. Zero polynomial means this trial fails. Otherwise the assignment given by a term of minimum degree in the product works, since no proper subterm occurs. If more than $k$ remain skip the trial. The following argument shows why this bound suffices even for an unbounded number of atoms.

## Why only the core polars remain

Use the hidden simultaneous presentation for the proof. Join two flags by an edge if they never occur together, and write $`N_i`$ for the neighbors of $i$. Write $`L_i`$ for the linear parts of all old affine forms vanishing on the old projection when $`y_i=1`$. This definition includes any implied affine constraints. Then the low space is spanned by

1. $`I_2(C)`$,
2. all products $`y_i\ell`$ for those vanishing affine forms $`\ell`$,
3. all $`y_i y_j`$ for edges.

To see completeness, restrict a vanishing polynomial first to no flags, then one, then a pair. Each of these restrictions is available by clearing the remaining flags. Subtract the corresponding contributions in that order. There can be no other terms through degree two. The same argument comparing a compatible pair to its singleton shows that the active space of flag $i$ on its base is precisely

```math
 P_i=L_i+\langle y_j:j\in N_i\rangle .
```

Choose an inclusion-minimal $`L_i`$, breaking ties among equal spaces by minimum vertex degree. This choice is for proof only. If the old search offered no move, take the space $`Q=P_i+\langle y_i\rangle`$ recovered above.

Suppose $`j\in N_i`$ and $`y_j(t)=1`$ for some $`t\in T`$. Contracting $`y_j\wedge p`$ for $`p\in L_j`$ puts $p$ in $Q$, so $`L_j\subseteq L_i`$ and equality follows by minimality. Similarly contraction of every edge at $j$ gives $`N_j\subseteq N_i\cup\{i\}`$. Since $j$ is not its own neighbor and $`\lvert N_j\rvert\ge\lvert N_i\rvert`$, the **closed** neighborhoods coincide. Therefore $`P_j+\langle y_j\rangle=Q`$. The affine bit $`y_j`$ is itself in the atom list.

Let $`T'`$ be the directions remaining after fixing all atom values inside $`a+T`$. By the preceding paragraph every $`y_j`$ with $`j\in N_i\cup\{i\}`$ vanishes on $`T'`$ as a linear form. For any other $j$, the form $`y_j`$ lies outside $Q$. Contracting $`y_j\wedge p`$ into $Q$ shows $`p(T)=0`$ by looking at its $`y_j`$ coordinate. For an edge between two such outside flags both coordinates vanish on $T$ by the same argument. It follows that every product polar in items two and three restricts to zero on $`T'\times T'`$. Only the core polars can survive. After affine elimination there are at most $`\dim I_2(C)\le k`$ independent equations, since a combination with zero polar is affine.

This proves that the reader offers at least one legal move. It may take a different one. The [exchange and induction argument](choosing-affine-retractions-from-mixed-public-equations.md#iteration-without-a-preferred-ordering) applies unchanged. Indeed for any successful $`(g,v)`$, some $i$ has both $`y_i(v)=1`$ and $`g'(b_i)=1`$ where $`b_i`$ is its pure clearing direction. Otherwise the old part would be transverse, and applying the move with all flags initially zero and then clearing all flags would retract $C$. Two mutually transverse moves have affinely isomorphic children by the [three-step exchange](../lean/ChoosingAffineRetractions.lean). Hence this child admits a simultaneous presentation with one fewer flag.

For a retraction, pull any vanishing child polynomial back via the affine map to the child, then restrict its expansion on the parent along the child inclusion. Neither operation increases degree. Consequently the actual restricted rows span the entire low space on the child and the algorithm can repeat. The same argument carries a stronger initial static allowance for all degrees through the full path, if supplied. The algorithm only uses the degree-two instance. This explains why an isomorphism of point sets suffices here.

## Clock and degree

In dimension $n$, `directions` yields at most $`n^2`$ vectors by the sum of layer dimensions and the bound of $n$ images per selected basis vector. There are at most $`n^4`$ sums to test. At each sum the total final eigenspace dimension is at most $`n+1`$. There are at most $`n+1`$ additional target settings per atom. All these bounds hold even when a proposed space is wrong. Elimination only decreases dimension, and the trial indicator uses degree at most $`2k`$. At most $n$ accepted restrictions and the same number of lifts suffice. Along with the previous search, static table of degree $`2+e`$, parsing and direct checks, this is polynomial for fixed $`e,k`$ even on a NO or unsupported input. No lower bound on the fraction of successful trials is needed.

A concrete source of the allowance consists of the products in items two and three with $k$ or fewer arbitrary additional quadratic rows on the old coordinates, assuming the other promises on the old set. For the products alone, drop terms whose flag support contains an edge. For each remaining flag support, its coefficient vanishes wherever all old affine constraints of that support hold. Indeed every subset of those flags is allowed at such an old point, so sum the evaluations over all subsets. For a consistent affine system use independent affine coordinates to express the vanishing coefficient by the linear constraints at its own degree. For an inconsistent system use the linear combination giving one, spending one extra degree. Multiplication back by the flag monomial pays for each product generator. Multiplying a target vanishing polynomial first by the product of the extra zero indicators gives a vanishing polynomial on the product system. The difference from the target is a sum of multiples of the extra rows by telescoping. Thus $`e=2k+1`$ suffices, or $`e=\max(1,2k)`$ for jointly homogeneous old constraints. This sufficient bound can overpay on other presentations.

[ResolvingMixedFlagLabels](../lean/ResolvingMixedFlagLabels.lean) at `8e0dcc1b9` checks the contraction returning the old part to $P$, the nonzero second contraction, constancy from zero mixed difference and the label-based shift. It assumes the displayed contraction or bit hypotheses. The radical, minimum-neighborhood and runtime arguments above are mathematical proofs.

## A growing separation on the same equations

Use $`r\ge 3`$ old pairs $`a_i,b_i`$ and $m$ flags in each group $i$ (here $m$ is per group). Impose

```math
 \sum_i a_i b_i=1,\qquad
 y a_i=y b_i=0,\qquad yy'=0
```

for each local flag $y$ and distinct flags $`y,y'`$ in the same group. In the displayed chart add the parity of the local flags to **both** old bits of each pair. Apply an invertible mixing of the equations. All base products are homogeneous in the hidden coordinates, giving allowance two. The [old quadric argument](choosing-affine-retractions-from-mixed-public-equations.md#a-family-with-dependent-products) gives full span, one old relation and no old move. When one flag is active the remaining $`r-1`$ pairs have full affine span, since any further affine pin leaves positive polar rank on these pairs. Two flags from different groups can coexist. The displayed list therefore spans the entire low space by the singleton and pair argument.

Each group has one assignment contributing one to the old quadratic and $`m+3`$ contributing zero. There are

```math
 \frac{(m+4)^r-(m+2)^r}{2}
```

words. This is exponential even for $m=1$. Sending the form $`a_i`$ to a local flag and everything else to zero is a derivative preserver. For this flag it takes an element of the active space outside, as required to test the new case.

### The old candidates in this chart

The polar span consists of the local wedges with at least one local flag factor and the sum of the old pair wedges. This description is unchanged by the displayed shear. Every derivative preserver acts block by block. In fact differentiating a local flag wedged with another local coordinate rules out all components in other groups for both images, by their independent local factors. The image of a flag has no old component either. Otherwise wedging with an appropriate old coordinate produces a lone old pair wedge, which is absent. The matrices within each group are thus block triangular, preserving the flag forms. The only further condition is equality of the traces on the old two-dimensional quotients, by differentiating the sum of old pairs.

On directions the generated algebra has arbitrary diagonal blocks on each old pair and each group of flags, and arbitrary maps from local flags to the old pair. Indeed all allowed off-diagonal units are already generators, as are the individual flag diagonals. Products of opposite old off-diagonal units supply the missing old diagonal units. The strict rectangular blocks are exactly the radical, being a square-zero ideal with quotient a product of full matrix algebras. The first layer consists of the old directions, the second adds the flags.

In this coordinate presentation the actual `directions` routine gives coordinate directions. Here are implementation details relevant to that conclusion. The preserver equations are equivalent to forbidden entries and diagonal constraints alone, so the echelon nullspace basis consists of individual off-diagonal units and diagonal masks. Independent actual products stay of these types. The layer subspaces are coordinate subspaces, and the commutant on each layer is the product of the local scalars. The successive nullspace bases for these subspaces and eigenvalues therefore use coordinate units. In killing a prior layer, restrictions of individual off-diagonal units are either zero or distinct off-diagonal units. Only diagonal masks need be combined. Images of a coordinate under the resulting basis are zero or coordinate units, and taking the echelon basis preserves this property.

Contraction at a coordinate direction produces all local forms annihilating it, since the sum of old pair wedges supplies the missing local old pair on contraction. The direction space in `pattern_directions` must annihilate these forms. No other group contributes, since a nonzero direction there contracts to some nonzero local form. Thus only that same direction can result. Global periods are zero by the same argument. Yet no coordinate direction works. For an old coordinate, transversality would already force an old move on the all-clear slice. A displayed flag flip changes the corresponding hidden old pair from $00$ to $11$ when clearing that flag, violating parity. In the reverse direction a legal activated flag requires the incoming old pair to be $11$, again changing parity. A transverse affine bit cannot avoid all solutions by full span. This proves failure of `97a65952e` throughout this presentation.

When $`m\ge2`$ even the first enlarged-space routine `b886e6ce6` with shift bound one fails. Contractions of two coordinates from different groups have disjoint spans of dimension $`m+1`$, so the only eligible sums are whole local spaces. Within one such space the possible labels are the four old configurations with flags zero and one configuration per singleton flag. An affine bit on two free old bits cannot select exactly one of their four values. Thus the only atoms are individual flags. The space $T$ is precisely the local direction space. In hidden coordinates, on clearing the tested flag, matching the row values at its label still imposes the local equation $`a_i b_i=0`$ and both old products for every other flag, as well as their mutual exclusions. These equations contain no affine consequence since zero and every unit vector work. The residual rank exceeds one. Fixing all other flags to zero leaves just the old pair product. That is the additional trial in `52b4f3d4b`.

### Why the older pattern approach can stop as well

For $m=1$ and $`r\ge4`$ in the same displayed chart, the earlier `99b0e7bd` method first pins a pattern of local forms annihilating one coordinate and then calls the [binary reader](../experiments/pinning_maximal_classes_of_affinely_hidden_binary_clauses.py). No such pin yields a word through that procedure. To see this, the restriction leaves at most one variable of that group. For a pattern actually offered, the rows are constant along its local line. Indeed `patterns` has a one-dimensional trial space $H$ there. The simultaneous eigenvalue equations in that dimension say exactly that the affine differences along its generator vanish on the chosen values of the contraction forms. If local conditions fail there is no word. Otherwise at most an unused coordinate remains besides $`r-1`$ intact old pairs with prescribed total parity and the other flags.

For either parity on at least three intact pairs the same full-span and low-space proof applies. To isolate a cross coefficient fix the two partners to zero and use another pair for the required parity. For even parity, zero and all two-pair activations give the remaining coefficient constraints. This description persists if any subset of the surviving flags is cleared. In particular saturation cannot add independent rows. In the binary reader's trace test, the scalar identity on any **two** intact old pairs is in the trace radical. It preserves the polars by derivation, and the traces on the two pairs of every preserver agree by comparison of the individual old pair coefficients in the derivative of their sum. The common kernel therefore excludes all old coordinates. An unused coordinate is excluded as well by the maps from that unused form to a used old form. These have zero trace pairing with the preserver space since the used span, the support of the polars, is invariant.

Thus every class selected from that kernel lies in the remaining flag span. No two independent forms in this span have their wedge in the low polars, since there is only one flag per group. The routine `local` assigns zero throughout such a free class. In this chart the untouched flags still have their original signs. This follows also directly from the use of homogeneous nullspace coordinates outside the first pinned group. Restrictions to zero on combinations of flags deserve care. The preserver space on those remaining flag forms contains each individual flag projection, so its common trace kernel within the flags is a coordinate subspace. Its induced matrices have no off-diagonal flag components, as follows by differentiating a flag wedged with its own old coordinate. The commutant split therefore picks one flag at a time. Clearing it restores precisely the preceding situation. Ultimately the trace test either stops earlier or has zero kernel on the old pairs. There are still old equations. This proves refusal for that specific implementation and presentation, without a claim about every ordering, algorithm or sign change.

## Observations and limits

[The check](../experiments/check_public_translations_after_resolving_flag_values.py) at `093da3ec6` used independent evaluation on small cases. Two fully changed charts consist of the old quadric at flag zero and the isolated old zero at flag one. In a chart shifting the old coordinates on the latter slice by any true old point, the flag can be cleared. The direction is unknown to the reader. At seven and nine variables the [exhaustive procedure](../experiments/check_all_affine_moves_against_the_public_directions.py) from `99c82ca05` found respectively 28 and 120 legal moves, each set with a unique normal. The old lists of 18 and 21 directions supplied none. The new reader succeeded, including both signs of 448 and 834 actual clauses. This comparison tests acquisition. Once its singleton is identified, the singleton itself is an easy answer.

In the grouped experiment the one-flag groups with three through seven pairs gave 49, 272, 1,441, 7,448 and 37,969 words. Four pairs with four flags each gave 1,400 words and sixteen restrictions. On the four-pair two-flag control, exhaustive evaluation through all restrictions gave the following counts, before the last word selection.

| Flags left | 8 | 7 | 6 | 5 | 4 | 3 | 2 | 1 | 0 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Words | 520 | 444 | 368 | 312 | 256 | 216 | 176 | 148 | 120 |
| Dimension of the vanishing space through degree two | 21 | 18 | 16 | 13 | 11 | 8 | 6 | 3 | 1 |

The signed versions had 1,975 clauses and 496 names. The two primary returns were 4112 and 4096. The old direction and pattern methods, the [private pair reduction](repairing-private-pairs-over-a-shared-quadratic-space.md) and the initial translation trial all declined on both. **A separate bypass works here.** The [polar-minor split](separating-mixed-quadratic-conditions-on-public-binary-clauses.md) gave mask 2097151. The indexed filter then found 2064 and 2048. The new proof of acquisition does not depend on the base being binary clauses or a successful separation.

For the negative control replace the product of the first local flag with $`a_i`$ by $`(1+y)a_i`$ in each group. Keeping $`yb_i=0`$ implies $`a_i b_i=0`$ by multiplying the two constraints by the opposite old bits and adding. Both 1,959-clause signs rejected at entry. The [odd private block transfer](finding-and-lifting-an-odd-block-in-mixed-quadratic-rows.md) from `c25a07d5c` instead supplies a useful alternative before descent. In the shared comparison, `source(k,(1,2))` mixed with seed 37 at one and two blocks gave 941 and 52512 by that route where the present solver declined. Its initial block procedure declined on the two grouped signed positives. This records separate acquisition conditions.

The [parity and fixed matrix controls](choosing-affine-retractions-from-mixed-public-equations.md#which-earlier-algorithms-suffice) ran unchanged. All 512 directions failed to retract onto central odd parity in the four-triple control despite twelve joint odd words. Each outer parity had two directions. All 2,048 evaluations over 256 fixed-prime center patterns agreed. The matrix alone cannot identify the answers. The 28-word inactive control still removes both flags linearly.

Use the independently appended forced selector bit $y$, even though the returned source bit at name 182 is zero on both signs. Both 1,975-clause assignments passed every signed check and original order-twenty probes on 1,953,704,023 labels. The [half-chain bound](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) at `3743784e` certifies both full calls with deterministic success on every covered YES. The original layout is polynomial at fixed order. Its full traversal is by the theorem. On the separate shortened layout all 3,144,952 equations were checked literally on both endpoints of both signs. The weights were 270,336 and 306,240 or 306,242 against 393,119. In the heavy control the second endpoint declined after three attempts despite returning the same default bit as the verified first call.

### Reproduction

From a clean archive of `8e0dcc1b9` with Python 3.14 and Lean 4.19.0 the following reproduced the transcript and kernel checks. Only `oldPart` used `propext` and `Quot.sound`. The other three declarations reported no axioms.

```sh
python3 -Bu experiments/check_public_translations_after_resolving_flag_values.py
lean --trust=0 -DwarningAsError=true lean/ResolvingMixedFlagLabels.lean
```

A flag that can only be cleared **after** a different flag is outside the simultaneous proof. The old projection of an active slice need not be determined by singleton and pair tests in that situation. The result gives no general algorithm for arbitrary signed triples and no class separation or collapse.
