# Reading a hidden quadratic test on ordered guard equations

December 14, 2026. Working proof for [the public reader](../experiments/reading_a_quadratic_test_on_mixed_one_guard_equations.py) at `335b8dc06` and `db338a282`. It gets neither the order nor the identity of the test.

## Input and conclusions

Work in the Boolean ring over the binary field. The public quadratic list $F$ of length $m$ is, up to an invertible affine change of its $n$ input bits and an invertible linear mixing of its rows, a list of guards

```math
 t_i=y_i(1+a_i(y_{i+1},\ldots,y_n))
```

and one quadratic $q$, all wanted zero. Each $`a_i`$ is affine. Omitted guards are free variables. Zero and redundant rows may be carried along. The same algorithms work given any spanning list of this row space. Write $T$ for the guard span and $Y$ for its zeros. Call a function a product if it is a product of two affine bits, including constants. The results apply also to [signed triples with the public gate grammar](../experiments/acquiring_a_partial_multiplication_space_from_signed_triples.py) giving such a list, with every returned completion checked against the triples.

* With $T$ separated from $q$, every quadratic test admits deterministic polynomial-time decision and witness extraction. This removes the need for the supplied order in [R1](readout-frontier.md#r1-affine-guards-on-a-directed-acyclic-graph) for a single quadratic. [GC-MOMENT](guarded-cascade-moments.md#gc-moment-composition-from-local-polynomial-test-algorithms) composes evaluations when the requisite components are available.
* With completely mixed rows the same conclusion holds if $`q+T`$ contains **no product**. The hypothesis can itself be tested on the stated input class. There is no bound on the number of words. In particular a rank-two polar can pass.
* On the full class, including product exceptions, degree four in row coefficients decides whether **any specified affine section** of coefficient space contains a product. The public reader can produce such a product or a basis of the span of all product selectors. This last basis need not identify which condition to separate. Cases with a product exception still have polynomial-time decision under the promise. By [R4](readout-frontier.md#r4-a-degree-bound-for-polynomial-calculus-on-the-acyclic-branch), on NO the guards derive $`1+q`$ by degree three, so the mixed equations refute within the same degree. A satisfying point prevents refutation.

## Identify products using two points of the support

For public coefficient bits $c$ write $`f=\sum c_i F_i`$. Write $`D_s f(x)=f(x)+f(x+s)`$ and $`B_f(s,t)=D_s f(0)+D_s f(t)`$. Impose the following cubic equations in $c$.

```math
 B_f(s,t) f(x) f(x+s)=0. \qquad (1)
```

Every product passes. A displacement joining two ones preserves the two affine factors everywhere. Conversely if the polar is zero then $f$ is affine. Otherwise choose $s,t$ with polar one, even among coordinate directions. The test forces $f$ to vanish where $`D_s f=0`$. Translation by $t$ interchanges the two values of that derivative. Hence $`f=(D_s f)(D_t f)`$. The [Lean criterion](../lean/ProductFromRepeatedSupport.lean) proves both implications on arbitrary Boolean coordinate spaces. This is the factorization in `factors`.

Take $x,s$ separately of Hamming weight at most three and $t$ of weight one. Indeed the left side is linear in $t$ and through degree three separately in $s$ and $x$. For the latter write the last two factors as $`f(x)(1+D_s f(x))`$ using Boolean reduction in the coefficient bits too. Evaluation on supports through the degree recovers the entire polynomial by triangular inversion, so all instances lie in the span of the sampled ones. This also allows hidden coordinates and directions in the proof. For fixed $s$ the code uses bases for the polar and the two-value product separately and multiplies those bases, preserving the span.

## Why degree four suffices

Include any affine conditions on $c$. In the proof only, express $f$ in the hidden presentation with guard coefficients $`b_i`$ and readout coefficient $r$, all linear in $c$. Choose a linear section if there are dependencies. Treat each value of $r$ separately, letting $`\rho`$ be its zero-one branch indicator. Maintain linear constraints $`L=0`$ by deriving $`\rho L=0`$. This is available initially, including the specified value of $r$ by Boolean reduction. Whenever the maintained affine system is inconsistent, linear combination gives $`\rho=0`$.

Consider the first remaining variable $`y_i`$ and its direction $s$. For every earlier nonconstant guard we have already fixed its coefficient. Earlier constant activation bits contribute at most a multiple of their own variable. Later guards are independent of $`y_i`$. Thus on this branch $`D_s f`$ is known as an affine function of the point once $`b_i`$ is fixed to either bit $`\beta`$. Call this candidate derivative $D$.

If $D$ is nonconstant, pick $t$ with $`D(0)+D(t)=1`$. Test affine feasibility of the current constraints, $`b_i=\beta`$ and all $`f(x)=0`$ where $`D(x)=0`$. Any feasible selector is a product. Indeed in coordinates taking $D$ as one bit, the terms free of that bit vanish identically, leaving the bit times an affine function. This argument is for completeness only.

If infeasible, set $`e=1+b_i+\beta`$. We claim that $`\rho e=0`$ is derivable. For each such $x$ multiply (1) by $`\rho`$. Use the maintained rows to replace $`B_f(s,t)`$ and $`1+D_s f(x)`$ by their affine representatives in the **one** bit $`b_i`$. Both replacements cost at most degree four, since each difference multiplied by $`\rho`$ is a linear combination of maintained lines and at most two other linear factors remain. The product of the representatives reduces to an affine function of that bit. The resulting equation has degree at most three and multiplying by $e$ therefore fits. Both representatives equal one at the specified bit. This gives

```math
 \rho e f(x)=0.
```

The other constraints multiplied by $`\rho e`$ are already available or immediate. Combine the inconsistent affine equations with this common factor to obtain the claim.

If both values give nonconstant derivatives and no product is possible, this ends the branch. If exactly one does, fix the other bit and continue. If both derivatives are constant the guard activation is constant or the guard is absent, so there is no need to fix that coefficient. At the end any remaining feasible selector has all derivatives constant and is a product. Thus absence of a product derives the vanishing of both branch indicators, giving the unit. Nothing above requires knowing the hidden choices to run the closure.

`selector_space` uses multilinear pivot columns ordered by degree. Multiply every new pivot through degree three by each variable. Every combination through degree three lies in the span of these lower pivots by the leading-column property. This gives full degree-four closure with polynomially many insertions. `product_finder` adds affine pins and tries zero then one per coefficient. Its final product is checked. To build `product_basis`, test one parity-one section for each basis vector orthogonal to the current list and expand the list whenever possible. Failure throughout certifies containment of every product selector in the span.

If $`q+T`$ has no product, already without pins the readout-one branch derives $`r=0`$. This is a nontrivial homogeneous relation on selectors, and it is unique since product selectors span the preimage of $T$, including every dependency. Conversely a product in that coset gives full selector span. Thus `coefficient_mask` can stop at the first linear pivot. The optional [polar minor test](separating-mixed-quadratic-conditions-on-public-binary-clauses.md) at `f00239b6` yields the same relation whenever successful. Take a public row on which the recovered mask is one and use it to clear that mask on every other row. Its value on the zero set of the cleared rows is exactly the wanted test.


## Find a direction that can keep the readout

Use the [paired transport proof](keeping-the-readout-live-through-mixed-affine-restrictions.md#two-covering-sections) at `449ec8a4d` and [view and choose](../experiments/transporting_readouts_under_public_affine_retractions.py) at `b40294c80`. Let $R$ span the full space $`I_2(Y)`$ of quadratic vanishings, initially obtained by one degree-three closure of the guard rows. Let $`w=1+q`$ be wanted one. If $`w\in R`$ the answer is NO. For each proposed nonzero direction $v$, the eligible affine tests $h$ are given by linear conditions

```math
 h'(v)=1,\qquad h D_v f\in R\quad(f\in R).
```

Here the prime denotes linear part. These are exactly the retractions $`x\mapsto x+h(x)v`$ into the zero hyperplane preserving the parent. Among these take one where $`w+hD_v w`$ is nonzero modulo $R$. This requires only a particular test and its translates by a kernel basis, since the image is affine-linear in $h$. Substitute the hyperplane, saving the inverse chart. Restricted rows already give the entire new vanishing space through degree two by composing child vanishings with the retraction. Any accepted retraction preserves the existence of a hidden one-guard representation by the covering-pair theorem cited above. This applies even if the first available $h$ differs from both tests used to prove availability. No static multiplier bound on the original rows is needed.

It remains to supply a polynomial list of directions at **every** stage. If a nonzero affine bit vanishes throughout $Y$, any coordinate direction transverse to it works using that bit as $h$. Otherwise $Y$ spans the full affine space. In a hidden representation take the first flag $z$ with activation $a$ on the suffix. Let $P$ be the span of the linear parts of the suffix equations holding on all suffix solutions with $`a=1`$. Include their actual prescribed values. The two tests

```math
 g=z,\qquad h=z+a
```

retract with the common pure flag direction $u$. Each retains a different section over the active suffix. Their zero sets cover $Y$, so at least one keeps a hit of $w$. We find a direction realizing **both**. The argument needs only one flag with a suffix description.

Write $S$ for the span of alternating polars of $R$. By splitting off the coefficient of $z$, one has $`S=S_0\oplus (z'\wedge P)`$ with $`S_0`$ entirely on the suffix. The two cases concern invariance of $P$ under every form operator $X$ whose induced derivation $`p\wedge l\mapsto Xp\wedge l+p\wedge Xl`$ preserves $S$.

**Invariant case.** Use [the single-flag direction lemma](choosing-affine-retractions-from-mixed-public-equations.md#acquiring-a-direction-from-one-active-flag) at `78f1956a2`. It includes the true $P$ and labels among its trials, handling $`P=0`$ directly by global periods. On the corresponding affine flat with $z$ free, it returns a basis of displacements killing $P$ that preserve each row on the entire flat. The pure direction belongs because $`D_u f`$ is affine and vanishes on the active suffix, so vanishes on its affine span. Some basis element flips $z$. Since $`a'\in P`$, it flips both tests, preserving the rows where either test equals one. Thus `view` succeeds for some proposal in this list.

**Noninvariant case.** Use [the enlarged-space lemma](finding-an-affine-retraction-when-the-active-forms-mix.md#a-polynomial-list-containing-this-space) at `bf6e70acf`. The public procedure `extensions` includes

```math
 Q=P+\langle z'\rangle,\qquad
 H=\{v:\iota_v S\subseteq Q\}.
```

It represents $H$ by equations cutting it out. The [affine label calculation](finding-an-affine-retraction-when-the-active-forms-mix.md#find-the-affine-labels-and-test-a-displacement) finds all affine bits on $Q$ whose ones on $Y$ have just one label on $Q$. Both tests qualify. The one set of $g$ has $`z=a=1`$, and the one set of $h$ has $`z=0,a=1`$, since the alternative $`z=1,a=0`$ is forbidden. Both are nonempty by full span and the allowed reset. They give distinct labels.

Try every pair of labels found, with representatives $b,c$ in the ambient space. The new step `through` solves

```math
 v\in H,\qquad b+v\in c+Q^\perp,\qquad f(b+v)=f(b)\quad(f\in R).
```

Once the affine constraints are solved, the remaining polynomials are affine there. Indeed the polar of every row vanishes on $`(H\cap Q^\perp)^2`$. For the true pair $u$ is feasible. Its derivative on each row is constant throughout a label and zero on an actual solution there. For **any** returned $v$, its derivatives likewise vanish on the entire first label. Translation by $v$ is an involution swapping the two ambient label flats. Thus the same equations hold throughout the other label. The displacement flips both tests and performs both retractions on $Y$. No additional search for the other coordinates is needed. This is where a second label replaces the possibly expensive [single prescribed shift](one-prescribed-translation-on-a-nested-active-slice.md).

At most $n$ substitutions lead to a point. Lift through all charts and verify. With $m$ rows the largest selector table has $`O((m+1)^4)`$ columns, with polynomially many products of sampled evaluation and polar rows. The direction procedures use polynomially many contractions, subspace pairs and binary eigenlabels. At each split the sum of label space dimensions is bounded by the starting dimension, since the two joint kernels have trivial intersection. This bound is enforced by checking independence in the ambient quotient before splitting. Every proposal uses linear elimination and membership on quadratic tables. The parser, candidate search, verification and all refusal paths take polynomial time, including on NO. The guaranteed success probability on each covered YES is one. A product in the exceptional coset gives `outside` at separation, even if a different presentation could work. An arbitrary system outside the promise may also run out of proposals.


## Checks on public instances

The [input-only comparison](../experiments/check_the_public_readout_without_a_supplied_guard_order.py) uses seed 37 for the unknown affine map and row operations. It tests the existing readers unchanged, before supplying any candidate words.

In `dag(k)` take four front flags and $k$ suffix bits. Each front flag requires zero parity on three of the four residue classes of suffix positions together, omitting its own class as indexed by the code. Each suffix flag except the last two requires zero parity of all later bits except the one two places ahead. With front flags $`a,b,c,d`$ take either $`q=1+ab+c`$ or $`q=1+ab+cd`$. All flags cleared fails. On the zero suffix all guards vanish and the first test is a balanced nonlinear function of the front bits, impossible for a product. The second has polar rank four even there. Both exceptional cosets are product-free. For either test choose $`a=b=1`$ with the other front bits zero. In each disjoint interval of sixteen suffix positions, choose independently either no ones or ones at offsets 0, 2, 8 and 10. Each residue class has even total and each first one of a pair cancels its partner in the guard sum. Later pairs contribute even parity. This gives at least $`2^{\lfloor k/16\rfloor}`$ words.

| Primary bits | Support test word | Polar test word | Actual counts in the two systems |
|---|---|---|---|
| 8 | 46 | 98 | 17 and 8 |
| 10 | 23 | 4 | 34 and 15 |
| 12 | 1048 | 775 | 79 and 38 |
| 14 | 8748 | 8748 | 177 and 89 |
| 16 | 51708 | 51708 | 412 and 221 |

The [nested search](choosing-the-first-hyperplane-when-flags-clear-in-order.md), [hidden binary solver](when-the-saturated-polar-graph-suffices-for-hidden-binary-clauses.md), [private pairs](repairing-private-pairs-over-a-shared-quadratic-space.md) and [odd blocks](finding-and-lifting-an-odd-block-in-mixed-quadratic-rows.md) all declined on each displayed polar-test instance and the twelve-bit support instance. On the former the indexed binary filter also missed after the polar split. On the latter polar splitting itself declined. These are comparisons of actual outputs.

The second family consists of implications along a path. Requiring both endpoints one leaves just the all-ones word. Even supplied with this readout, the earlier basis directions gave 60 and 106 at six and eight variables but stopped after one and zero pins at ten and twelve. The paired labels give 724 and 3749 in the latter charts. The mixed `solve` recovered the same answers with masks 320 and 1344. Requiring the first endpoint one and the last zero instead gave `zero` at entry. For example a product in the positive readout coset would have to be one on every path solution except all ones. The path solutions form an affine simplex, so this description alone does not rule out an affine bit. The support calculation used the displayed equations before saturation.

Both signed twelve-bit support inputs had 1,793 clauses. All four older procedures declined on their acquired lists. The recovered mask 1749 gave primary words 1864 and 1352 and both full clause checks passed. Both contradictory path inputs of 1,004 clauses gave `zero` and exhaustive evaluation found no solutions. The [independent coefficient checks](../experiments/check_selector_slices_for_a_product_in_mixed_guard_rows.py) compare the product finder to intersections of truth tables. All 8,192 triangular three-bit presentations with one readout were tested after scrambling. There were 6,126 full product spans and 2,066 separated cases. Another 160 tests through seven variables had 17 full spans, 89 polar splits and 54 additional support splits. The combined 44,896 affine-section tests gave 39,943 hits and 4,953 misses. The tests include empty sections and dependent rows.

The [overlapping parity and prime-host comparison](../experiments/check_the_public_directions_before_restricting_a_mixed_system.py) still has twelve words, no first retraction forcing the central parity and two for each outer parity. It also checks all 2,048 assignments against the 256 centers of the same matrix over the field of order 13. Neither control supplies a guard order.

Use the [half-chain split](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) at `3743784e` after validating the signed word. The selector appends a separately prescribed bit. In these two inputs source name 345 actually took values one then zero while the extra bit took zero then one. Original order-twenty probes at 1,953,701,053 labels checked lead and stitch values. Full success on the large layout follows from the split theorem, with density at most $`649/2^{20}`$, in polynomial time at fixed order. The experiment traversed the two physical verifications on the **shortened** 3,144,952-row controls. Weights were 270336 and 306240 on sign zero, 270336 and 306242 on sign one, all verified. The heavy control returned verified then decline with bit zero twice.

## Replay and limits

A clean archive of `db338a282` gave identical output. Use Python 3.14 and Lean 4.19.0.

```sh
python3 -B experiments/check_the_public_readout_without_a_supplied_guard_order.py
python3 -B experiments/check_selector_slices_for_a_product_in_mixed_guard_rows.py
lean --trust=0 -DwarningAsError=true lean/ProductFromRepeatedSupport.lean
```

The kernel reports `propext` for `product_test`, also `Quot.sound` for `polar_factors`, and also `Classical.choice` for `criterion`. The degree-four derivation, input recovery and complexity bounds are paper arguments. Product exceptions need a further witness step. The next test asks whether the factors themselves permit a safe primary restriction even if deleting a basis row loses the hidden guard presentation. No general SAT witness algorithm or complexity-class consequence follows.
