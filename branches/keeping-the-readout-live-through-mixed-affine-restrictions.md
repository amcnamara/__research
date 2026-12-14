# Keeping the readout live through mixed affine restrictions

Family 947. Synthesis for `finding-a-public-word-when-a-readout-prevents-clearing-the-hidden-guards`. Two separate facts matter. Affine retractions of the unfiltered solution set preserve its description by one affine guard per flag, even after a different first choice from the hidden order. One degree-three closure then suffices for the whole search with a separated quadratic readout. Some useful restrictions admit no such retraction. For these, a bounded-degree representation of the running acceptance indicator can replace the retraction certificate, with a different degree price.

## The information at entry

Let $Y$ be the zeros of Boolean quadratic rows $F$ on an affine binary space. A readout $q$ of degree at most two is wanted **one**. In this note the base rows and readout are separated. The choice of hidden coordinates and order is unknown. An allowed base has a presentation, after an affine change of coordinates and an invertible change of row basis, by equations

```math
 y_i(1+a_i(y_{i+1},\ldots,y_n))=0
```

with each $`a_i`$ affine, including constants. Permit dependent and zero rows. The unfiltered set is nonempty. A semantic promise on the zeros alone will suffice for the geometric claims. For the initial computation we need the displayed equations or derivations supplying the same low-degree consequences in the stated budget.

The ordered [R1 and R4](readout-frontier.md#r4-a-degree-bound-for-polynomial-calculus-on-the-acyclic-branch) at `f5353d939` give a spanning list of actual evaluations and a degree bound respectively. In [GC-MOMENT](guarded-cascade-moments.md#gc-moment-composition-from-local-polynomial-test-algorithms) the ordered component update uses similar affine sections. The presentation here supplies no order for either constructive update. R4 still gives every vanishing polynomial of degree at most $d$ by degree $d+1$ polynomial calculus for $`d\ge1`$. Its derivation survives affine input mixing. A variable multiplier becomes an affine multiplier, realized by linear combinations of single-variable products. Boolean multilinearization does not increase degree. Row mixing for our use at degree three or higher is undone by linear combination.

Write $`I_d(Y)`$ for the space of vanishing polynomials through degree $d$. For $d=2$ the [saturation code](../experiments/pinning_maximal_classes_of_affinely_hidden_binary_clauses.py) at `4adac7e7` retains degree-three intermediates, multiplies newly derived lines of degree at most two, and reads off $`R=I_2(Y)`$. In particular the annihilator of $R$ is exactly the span of the degree-two evaluation vectors on $Y$. Each increasing step adds an independent pivot and there are $`O(n^3)`$ possible pivots. Reuse is important even on ordered inputs by [the static pebbling obstruction](static-pebbling.md). This differs from keeping only multiples of the given generators. The two-extra-degree argument [for hidden binary clauses](extending-public-evaluation-spaces-with-two-extra-degrees.md) uses a different, static hypothesis.

## Two covering sections

A move is a map $`x\mapsto x+g(x)u`$ carrying $Y$ into itself, with $g$ affine and $`g'(u)=1`$ for its linear part. A child is the feasible set in the **whole** ambient hyperplane $g=0$. A covering pair uses the same $u$ with two tests $`g_0,g_1`$ and has

```math
 g_0g_1=0\quad\text{on }Y.
```

The two sections have affinely isomorphic children. Projection along $u$ takes each ambient hyperplane to the other, preserves feasibility by the destination move, and has the reverse projection as inverse.

A nonempty set has a hidden one-guard presentation exactly when it admits covering pairs recursively down to dimension zero. In one direction set the first variable to either zero or its affine permission bit. In the other direction take $`y=g_0`$ as first coordinate and use coordinates modulo $u$ for the tail. The permission bit $`a=g_0+g_1`$ depends only on that tail. Each feasible tail admits both $y=0$ and $y=a$ by the two moves. Coverage permits no other value. Apply the description recursively to the first child. Equal forms encode a forced zero and complementary forms a free bit.

**Heredity.** Every move, including one outside a chosen covering pair, has a child of the same kind. Use induction on ambient dimension. Fix a covering pair as above and a different move $`(h,v)`$. Write $`s=h'(u)`$ and $`t_i=g_i'(v)`$.

* If $`s=t_i=1`$ for either branch, the [mutual crossing argument](choosing-affine-retractions-from-mixed-public-equations.md#two-moves-from-the-same-point-set) identifies the new child with that branch by an affine isomorphism. This branch already has the required presentation.
* Otherwise $`s t_i=0`$ for both branches. On $h=0$ project the pair using the common direction $`u+s v`$. It stays in the new hyperplane and still flips each test. To execute a required move first translate by $u$, then return by $v$ exactly if $s=1$. Both translations are legal. The tests still cover because we only restricted the point set. Inside each old branch $`g_i=0`$, the same argument with the roles reversed makes $`(h,v+t_i u)`$ legal. Its child is precisely the intersection that is the corresponding new branch. By induction each intersection has the required presentation.

This proves heredity without reconstructing the original coordinates. Ordinary confluence of terminal sets would by itself say nothing about the existence of two covering sections at the next step.

[Lean](../lean/CoveringAffineSections.lean) at `a935022f9` checks `projected` and `push_pair` for the common direction in the second case. The prior [exchange and inverse](../lean/ChoosingAffineRetractions.lean) handle the first case. The theorem `inherited` checks the dimension induction on affine isomorphism classes conditional on this local alternative and absence of a move in dimension zero. The identification with guarded presentations and the passage to isomorphism classes are the arguments above. Run `lean --trust=0 -DwarningAsError=true CoveringAffineSections.lean` in `lean/` with Lean 4.19. All three new declarations report no axioms.

## One calculation for a whole path

The routine [view](../experiments/transporting_readouts_under_public_affine_retractions.py) at `b40294c80` takes a direction $v$, the separated readout and the current exact space $R$. For every row $f$ write $`\Delta_v f(x)=f(x+v)+f(x)`$. It is affine. Solve for all affine $h$ with

```math
 h'(v)=1,\qquad h\Delta_v f\in R\quad(f\text{ in a basis of }R).
```

These are linear equations on the coefficients of $h$. They are necessary and sufficient for a legal move because the rows include the equations defining the set in their span. For each resulting form the readout after projection is

```math
 q(x+h(x)v)=q(x)+h(x)\Delta_v q(x).
```

This is quadratic in $x$ and affine in the unknown form. Test membership in $R$ for one particular solution and that solution plus each homogeneous basis element. If every test gives membership then no legal choice for $v$ retains any hit. Otherwise choose a nonmember. Its image contains a feasible point with readout one. It can find a surviving choice even when the first legal fold loses every hit. If a covering pair for this direction exists and any hit exists, one of its branches contains a hit, so this direction must succeed. No enumeration of the forms in an affine space is needed.

Now restrict the rows and readout to the chosen hyperplane in any affine chart. Restriction maps $`I_d(Y)`$ onto the full child space at the same degree. Indeed compose a child vanishing polynomial with the affine projection. This vanishes on $Y$, retains its degree bound and agrees with the child polynomial on the whole hyperplane. Conversely every restricted parent vanishing polynomial works. Dually, the affine image of the parent evaluation span gives the entire child evaluation span. Restricting a polynomial-calculus derivation also does not raise its degree. In particular every call to `choose` needs only **one** initial saturation. Later stages substitute in those rows, retaining dependencies if convenient. There is no multiplication by the earlier readout or by previous decisions.

At most $n$ steps are taken. For any polynomial source of directions this is a polynomial test on all inputs. On promised separated inputs it is complete if the proposed directions include one admitting a covering pair whenever the current dimension is positive. At zero dimension there is just one point. For a genuinely negative readout, membership at the root already proves failure. A missing direction is a refusal. Every positive answer is checked on the original equations. The [receiving implementation](../experiments/reading_a_quadratic_test_on_mixed_one_guard_equations.py) at `335b8dc06` uses `choose` and owns the enlarged direction calculation and the test for a hidden readout. This note assumes the split. The two contributions are counted separately.

For fixed degree $`k\ge2`$ the same reasoning takes the initial $`I_k(Y)`$ at budget $k+1$ by R4. The first difference of a readout of degree $k$ has degree at most $k-1$ and composing with a move preserves its degree bound. The dependence on $h$ is still affine because there are just two translations to choose from at a point. This also handles any fixed number of simultaneous readouts by taking their product of truth indicators with the sum of their degrees as budget. The joint cost is $`n^{O(k+1)}`$ plus the direction source. Only the quadratic case is implemented in `view`.

## When no translation realizes a proposed restriction

For a sequence of affine truth tests $`p_i`$ suppose each prefix product agrees on $Y$ with a polynomial $`b_i`$ of degree at most $w$, starting with $`b_0=1`$. This condition is decidable without the order of guards. At each step reduce $`b_{i-1}p_i`$ modulo $`I_{w+1}(Y)`$ using the high degrees as leading terms and require a result of degree at most $w$. Any choice of representative works at the next step.

The static input to this calculation is just the original equations. With dynamic reuse, degree

```math
 \max\{w+2,d+w+1\}
```

suffices to derive every vanishing polynomial of degree at most $d$ on the branch, at every prefix, from the restricted equations. For each update, R4 derives $`b_i+b_{i-1}p_i`$ at degree at most $w+2$. After substitution into the current pinned chart all previous indicators are one. Adding these restricted lines proves $`b_i=1`$ there. For any child polynomial $f$ vanishing at the feasible pinned points, lift it by an affine left inverse of the embedding of the pinned chart. Its product with $`b_i`$ vanishes on the parent, hence has a derivation at degree at most $d+w+1$ by R4. Restrict the proof and remove the factor using the derived equality, multiplying it by $f$ one monomial at a time within degree $d+w$. A vanishing constant at degree zero needs no derivation on the nonempty parent. Equivalently test the lifted readout times $`b_i`$ directly for nonvanishing on the original parent. This costs the readout degree plus $w$ before R4. One may use any affine extension of a test from a preceding chart because the earlier indicator already vanishes elsewhere on $Y$.

This gives the usual additive cost in the number of unstructured pins by retaining the literal products. Compression gives a bound independent of that number on some paths. Even two independent free bits fail the affine compression test. The hypothesis concerns a proposed path, with no claim that a useful path can always be selected. It needs no prior knowledge of the guard order.

## Controls and an exact loss

The [mixed restriction checks](../experiments/checking_a_mixed_guard_path_without_translations.py) at `fa177dd78` independently generate all one-guard point sets through four bits by extension and closure under elementary binary affine changes. They find 3, 15, 247 and 37,815 nonempty sets. In dimension four all 903,360 legal moves lead to represented children. Every represented set of positive dimension admits a covering pair.

**One initial closure.** Take the implication chain from the first to the last bit and require their product to be one. Only the all-one word passes in the original chart. Mix inputs and guard rows with seed 37. On eight bits, before and after two public choices, the dimensions of the vanishing quadratic spaces are 28, 21, 15. Direct multiples of the original restricted inputs through degree three yield 13, 11, 9. Dynamic closure gives every dimension exactly. The readout has degree two at all three positions. Earlier direction proposals with the new test return 60 and 106 on six and eight bits. On ten bits they stop after one choice, despite complete degree information. The recipient's enlarged proposal with the same test returns 724 and 3749 on ten and twelve bits.

**A sharp missed relation.** Number bits from zero. On seven bits take the following guards and one extra flag $t$.

```math
\begin{aligned}
 x_0(1+x_3+x_4+x_5)&=0,& x_1(1+x_2+x_3+x_4+x_5)&=0,\\[0pt]
 x_2(1+x_4+x_5+x_6)&=0,& x_3x_6=x_4x_5=x_5x_6&=0,\\[0pt]
 t(1+x_0)&=0.
\end{aligned}
```

Want $`q=x_6(1+x_2+x_4)`$ to be one. Mixed with seed 37, first pin $t=0$ by a legal retraction. Next pin $`h=1+x_0+x_1+x_4=0`$ without a certificate. The point counts are 40, 30, 14 and the hit counts are 1, 1, 0. Exact quadratic ranks are 8, 6, 8. Degree-three calculus yields 8, 6, 7 even after reusing the initial closure and reclosing. The missing relation is $q=0$ itself. Degree four gives all eight. Directly adding $`q+1`$ also refutes at degree three here, so the gap concerns recovering the unfiltered vanishing space. The last point set has four individual moves on three directions but **no covering pair** by enumeration. Reusing the one-guard presentation at that point would be unsound.

**Arbitrarily many pins at constant cost.** Start with those seven original bits, omitting $t$. For $`i=1,\ldots,m`$ add sites $`t_i,b_i,c_i,u_i`$. Here the site names are local to the construction. Give $`t_1`$ the equation $`t_1h=0`$, each later site the equation $`t_i(1+t_{i-1})=0`$, and add

```math
 b_i(t_i+u_i)=c_i u_i=0 .
```

This is a one-guard system ordered with the local dependent sites first, the chain in reverse, then the original sites and free bits. Pin successive $`t_i=1`$ and take the positive readout $`t_m u_m`$. It can be met with all chain bits one, all dependent sites zero, and any original feasible point with $h=0$. The all-zero point fails it.

Each proposed pin lacks a retraction by a single translation. With the previous chain bits one and the remaining ones zero, there are five possible local triples on the current off site. When on, only four are legal. A single translation on those triples is injective. Nevertheless every nonempty prefix product agrees with its last bit. Thus $w=1$ suffices and the quadratic space is complete at degree four throughout. Degree three always misses the earlier $q=0$ relation after the first pin. Otherwise set every chain bit to one, all dependent sites to zero, all free local bits to constants and substitute the chart $h=0$. This would derive the missing relation at degree three on the fourteen-point example. The executable tests the supplied mixed pins without using the underlying order for its reductions. On fifteen bits, the successive restricted spaces have 504 and 224 points. Both give rank 26 at degree three and the full 27 at degree four. Through 23 bits the affine prefix test and the failure of degree three persist.

**Boundary checks.** On the [four triangles](choosing-affine-retractions-from-mixed-public-equations.md) take just the negative pairs and a single central odd readout. Each new pair $a,b$ at an existing site $x$ can be represented by $`s=a+b`$ permitted when $x=0$, and $a$ permitted when $s=1$. This realizes exactly the allowed extensions. Start from a single central bit, adding the other two in the same way. Of 54 feasible words the central odd hyperplane admits no direct translation, while the three outer tests admit two each. The new reader returns 274 and 14 on mixed seeds 37 and 13. The joint odd test has twelve words by enumeration. No extrapolation to an unbounded readout count follows.

Clean archive replay used `experiments/readout_frontier.py`, the two new scripts, the receiver's `propose` and all 2,048 [fixed-host checks](../experiments/check_a_fixed_prime_host_on_both_public_signs.py). The signed comparison uses `chain(10,37)`, `encode` with seed 37 and `with_primary=True` for each sign, then `acquire`. Pull the separate readout back to sorted primary names using the printed signed name map. Only the readout is additional input. Both 960-clause instances give the mixed word 724 after ten choices, with recovered primary words 828 and 820 before undoing the signed permutation. All clauses passed. The [address comparison](../experiments/obtaining_public_pins_for_linked_six_bit_quadrics.py) sampled original rows and checked both shortened signs at 3,144,952 rows with weights 270336 and 306240 or 306242. The sampled check is separate from the full-layout argument. No general public witness guarantee follows from the separated-input test.
