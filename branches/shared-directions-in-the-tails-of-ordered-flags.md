# Shared directions in the tails of ordered flags

In the [ordered double-guard problem](one-readout-above-two-affine-guards.md), make a plane from the linear parts of the **two requirements on the same flag**. Write $r$ for the least dimension of a space meeting every such plane nontrivially. A test of degree $k$ can be evaluated on a spanning list of actual words in polynomial time at fixed $`k+r`$. If it vanishes, ordinary binary polynomial calculus with reuse can derive it through degree $`k+r+1`$. Both bounds allow unrestricted branching depth. The planes here involve the later bits alone. Making every printed product affine can require linearly many directions even when $`r=2`$.

## Finding the directions and keeping the right information

Use the supplied order. A flag $`x_i`$ can stay zero and requires its one or two given affine forms to equal one when active. Inputs are unrestricted bits at the end or interspersed in this order. Guards only use strictly later variables. As in the [depth bound](one-readout-above-two-affine-guards.md#cost-of-the-activation-polynomial), remove trivial requirements and collapse a contradictory pair to the zero pin. Write $N$ for the total number of bits.

Use the [three-way plane search](affine-selector-fourier-groups.md#recovering-the-groups-without-a-supplied-layout) on the planes above, starting at zero and trying successive dimension caps. For the first plane missed, some one of its three nonzero vectors must belong to the desired extension. Branch on adjoining each. Each step increases dimension, so the search uses $`O(3^r)`$ polynomial-cost steps. A fixed cap gives a polynomial clock on all inputs, reporting outside if no cover is found. Let $U$ be the space returned. For each double requirement $a,b$ select $h$ from

```math
 a,\quad b,\quad 1+a+b
```

with linear part in $U$. Take $g$ to be the remaining requirement in the first two cases and $a$ in the third. Requiring $`g=h=1`$ is equivalent to requiring $`a=b=1`$. The new guarded equation for the third choice is just the sum of the two old ones.

Let $`U_i`$ consist of the forms of $U$ supported on the suffix beginning at $i$. Echelonize by **first** nonzero index. The rows with pivot at or after $i$ form a basis of $`U_i`$. For a double guard at $i$ the linear part of $h$ is in $`U_{i+1}`$. Set

```math
 T=k+r,\qquad r_i=\dim U_i,\qquad d_i=T-r_i .
```

At cut $i$ keep the evaluations of arbitrary functions of the live row values multiplied by ordinary suffix monomials of degree at most $`d_i`$. Nonpivot bits suffice in the monomials, since replacing a pivot by its expression in row values and nonpivots cannot increase the ordinary degree. In particular the space contains all initial tests of degree at most $k$. Denote this test space by $`V_i`$.

Write any such polynomial in multilinear form as $`Q=Q_0+x_i Q_1`$. Then $`Q_0\in V_{i+1}`$ and $`Q_1`$ uses at most $`d_{i+1}-1`$ ordinary factors besides the live suffix rows. Here and below a negative allowance permits only zero.

* At a nonpivot, all live row values remain independent of $`x_i`$. Taking its coefficient removes an ordinary factor.
* At a pivot, just one live row depends on $`x_i`$. Write a function of the rows as $`A+(x_i+R)B`$ where $A,B$ depend only on the remaining rows and $R$ is linear on the suffix. The monomials used no pivot bits. Substituting zero costs at most one ordinary factor, while taking the coefficient costs none. This is exactly the step $`d_{i+1}=d_i+1`$.

If $`C_i`$ is the activation indicator, the multilinearization of $`C_iQ_1`$ belongs to $`V_{i+1}`$. In the double case $h$ is a function of the remaining row values and only $g$ costs an ordinary factor. In all cases $`C_i`$ is zero, one or the relevant guard product.

Start on the empty suffix and proceed backwards. For each retained word try zero and every legal one extension. Keep a basis of evaluations, with actual words. Indeed, if $Q$ vanishes on these candidate extensions then $`Q_0`$ and $`C_iQ_1`$ vanish on the old list and thus on all feasible suffixes. This proves the induction. The code separates the elimination by live values. The number of columns at cut $i$ is at most

```math
 2^{r_i}\sum_{j=0}^{d_i}\binom{N-i-r_i}{j},
```

using zero-based indices. The time beyond the cover search is polynomial in $N$, the largest such bound and the explicit test length. Evaluate the original readouts on the final words, returning an actual hit and checking all its flags. Exhausting a complete list gives a negative answer.

## Deriving the vanishing test

Induct in the opposite proof order as in [R4](readout-frontier.md#r4-a-degree-bound-for-polynomial-calculus-on-the-acyclic-branch). Vanishing implies the two suffix identities from the previous paragraph. Supposing their derivations have already used degree $`T+1`$, reuse only their final lines. All polynomials in $`V_i`$ have ordinary degree at most $T$ because arbitrary functions on $`r_i`$ bits have degree at most $`r_i`$. Furthermore $`Q_1`$ and

```math
 H=\mathrm{ml}(h Q_1)
```

have ordinary degree at most $`T-1`$ by the coefficient budget. Here $`\mathrm{ml}`$ denotes Boolean multilinearization. In the double case put $`B=\mathrm{ml}(gH)`$. The suffix proof gives $B$. Now derive

```math
 x_i B,\qquad x_i(1+g)H,\qquad x_i(1+h)Q_1 .
```

The first line is a variable multiplication. The second and third are monomial-by-monomial multiples of available guards. Every raw product has degree at most $`T+1`$. Reducing powers by the Boolean axioms at that degree and adding leaves $`x_i Q_1`$. Add the other suffix identity to finish. Clearing $h$ first matters. Charging the unreduced product of the two guards with $`x_i Q_1`$ can spend one degree too many. Single and free steps follow by taking $h$ or both values constant one. The constant case $`T=0`$ has no nonzero vanishing test. For incompatible affine readouts apply this to their product and use the ordinary telescoping identity. This charges the original quadratic equations separately. It does not assume a rule allowing arbitrary multiplication at fixed degree.

## What happens at logarithmic rank

There is also a direct decision reduction. Try all $`2^r`$ values of the basis of $U$, charging them as $r$ more affine readouts. In a branch replace each double guard with the zero pin when its $h$ is false and keep just $g$ otherwise. A disabled flag can retain the single requirement constant zero. This is exactly a one-guard ordered problem with $`k+r`$ affine readouts, and every passing word transfers. Conversely the [balanced tree](one-readout-above-two-affine-guards.md#sharp-losses) puts $m$ one-guard readouts under one output at rank at most $`m-1`$, by choosing one tail direction at each double. Remove tautologies, reject contradictory constants or pairs, and discard duplicate tests first. Thus polynomial time for logarithmically many one-guard readouts and polynomial time for a single readout at logarithmic tail rank imply each other. The span clock here can still be quasipolynomial in that regime. The tree also imports a linear worst-case lower bound in the rank for the dynamic proof degree.

A special case avoids the extra readouts. If a found cover uses only free input bits, solve the fixed basis values by affine elimination among those inputs. Put the remaining free parameters last. The guard order persists with just one requirement per bit and affine readouts on the parameters and flags. Use [R1](readout-frontier.md#r1-affine-guards-on-a-directed-acyclic-graph) and back-substitute. Search directly for this type of cover by skipping directions outside the free subspace. This gives polynomial time at logarithmic **free** rank with fixed $k$. For active pivots the substitution could create new dependencies, and that argument no longer applies.

## Two towers

Take two towers, each of depth $`d\ge4`$. Each level $i$ from zero to $`d-1`$ has two flags with lane indices $`e=0,1`$. Write $`p_i`$ for their parity within a tower. Let $`p_d`$ be a separate free bit in each tower. There are three additional bits $`y_0,y_1,y_2`$, each requiring the same free bit $t$ to be one. In either tower the two requirements on lane $e$ are

```math
 g=p_{i+1},\qquad g+L_{i\bmod 2}+e,\qquad
 L_0=y_0+y_2,\quad L_1=y_1+y_2 .
```

Require the parity of the four top bits to be one. Any pair of mode values works. Set $t$ to one, set $`y_2`$ to zero, fill $`y_0,y_1`$ with the modes, and activate the matching lane at every level of one tower with its bottom free bit one. Leave the other tower empty. The example has this direct easy witness. For a negative control replace just the penultimate level in both towers. Require the opposite lane at the last level to be active, using that bit for $g$, and use the last level's mode in the second requirement. The two levels now require opposite values of the same mode if the penultimate flag is active. Backward propagation excludes the root.

On the positive control the two mode directions cover all pairs. Rank one cannot suffice. At any level the two towers' planes intersect just in the mode direction, and the two consecutive mode directions are independent. Neither direction is printed as an individual requirement. Each is supported on guarded bits. The [weight calculation](one-readout-above-two-affine-guards.md#cost-of-the-activation-polynomial) gives root weight $`d+1`$ because the product has the next parity times the mode. The new degree cap is four.

There is no single affine activation at any double flag equivalent on the actual legal suffixes. At a nonterminal level, set the next mode to zero and choose either value of the current mode. Activate the matching lane on all subsequent levels, with $`p_d=1`$. Toggle the zero lane of the next level off. Both suffixes are legal. This toggle changes activation precisely when the current mode matches the tested lane. The same direction thus has different differences. At the last level use the free bottom bit for the toggle. An affine function has a fixed difference in every given direction. Alternation matters. With only one repeated mode, the matching next flag could itself describe the current activation at earlier levels.

Even after imposing **every affine consequence of the pinned YES system**, linearizing all printed products by the [individual factor-plane criterion](affine-selector-fourier-groups.md#the-exact-cost-when-row-characters-and-column-assignments-are-both-available) takes at least $`2\lfloor(d-1)/2\rfloor`$ directions. Every nonroot flag can be toggled alone between two pinned solutions. Let the other tower satisfy the pin, set both modes to the selected lane, start this tower at the chosen level, and compare it with starting one level later. All higher flags in this tower are zero in both words. Thus each such coordinate vector lies in the direction space of the actual solution hull. In each tower take level indices $`1,3,\ldots\le d-2`$. At each such level take the first printed product on lane zero. Its polar has plane spanned by that flag and the parity at the next level. These planes remain in direct sum on the hull by the toggles just proved. A space meeting them all needs at least one dimension per plane. This is a price for making every product affine at once. It does not price a procedure that first reasons about activations or simplifies each conditional branch separately.

## Checks

[Implementation](../experiments/conditioning_ordered_guards_on_shared_directions.py) and [tests](../experiments/check_the_tail_rank_on_two_towers_of_ordered_flags.py) at `f71389584` checked 32 exact minimum ranks, 288 complete suffix spaces and 64 ordinary proof spaces. The four-level system was solved under all four explicit mode settings. The depth-48 positive and negative controls each have 198 bits. On the positive one the largest retained list had 401 words and the largest chart had 788 columns, at rank two versus the lower bound 46 for simultaneous linearization. The checks use actual pinned pairs for the hull and equal toggles for the nonaffinity test. Both suites, including the depth comparator, passed from the signed archive.

[Lean reduction](../lean/SharedFlagDirection.lean) at `440eccb79` verifies the reduced product step `step` and the implicit direction `implicitDirection` for the Boolean proof calculus. Lean 4.19 with trust zero used only `propext` and `Quot.sound`. The live-space invariant supplying its degree hypotheses and the ordinary square reductions are separate arguments.
