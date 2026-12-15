# Which earlier polynomial answers survive the last request

December 15, 2026 · Family 947 · FIND · `r1854`

A solver sees the original signed program, with all its prescribed swaps. It can obtain [exact earlier answers and verified witnesses](routing-polynomial-questions-about-the-original-signed-word.md) on this program. When checking the continuation it can also **reuse all the rejections as equations**. Does that make the [false target](when-every-small-view-of-a-false-trial-still-extends.md) disappear?

For the following inference rule the answer is no. A witness for the next request must still be selected by some further operation. This restriction concerns reuse by the specified proof rules. An algorithm may of course inspect the source clauses or perform other computations on the witnesses.

## Rule and cost

Fix the new trial $`Z=0,T=\tau`$, even with $`F(\tau)=0`$. Use $F$ on Boolean targets only. A target with a two is also a false trial. An earlier query can impose **any** affine conditions on the measured trits over $`\mathbb F_3`$ that hold at this trial. Write $r$ for their rank on the $Z$ columns. It can also ask for $j$ original bits and simultaneous vanishing of polynomials $`f_i`$ on the original bits with sum of degrees $D$. Write $J$ for the product of the requested literal indicators. When the earlier query is empty, import the equation

```math
                  J\prod_i(1-f_i^2)=0
                  \qquad\text{over }\mathbb F_3 .
```

Allow this for **every** such rejection with $`j+r+2D\lt L`$. Each earlier problem uses its own conditions, with no requirement that a single word satisfy different queries. The measured conditions are already known at the new trial. Earlier tests can read all program and private names in the common input. Any pad names added just to state a later measured choice are outside that earlier input.

More generally grant any equation $`p=0`$ in this field, of degree $b$ with $`b+r\lt L`$, valid on all earlier words obeying those measured conditions. It suffices that it hold on their nonzero-release part for the survival calculation. For use as a sound inference take validity on the whole indicated fibre. The displayed consequence has degree at most $`j+2D`$. The import is the part that had no justification from the earlier witness algorithm alone.

Keep [the local budgets and rules](when-every-small-view-of-a-false-trial-still-extends.md) for pins, tables, polynomial calculus and communication. In particular any imported line used in calculus has degree at most $d$. Add the following size allowance for imports of degree at most $b$, using the largest such $b$.

```math
 q=45(a+2b),\qquad H\ge250q,\qquad
      B_0=\lfloor H/(2L)\rfloor\gt10q .
```

Here $a$ counts the further pins along one path. For example take logarithmic $L$ and $`b=L-1`$. One may still take $a$ proportional to $`H/L`$ with sufficiently small constant, and unbounded degree and table budgets proportional to $H$ with sufficiently small constants for subsequent inferences. Each earlier oracle call with bounded $D$ is polynomial in the explicit instance length. The survival statement does not require enumerating all calls.

**Conclusion.** Under these allowances the trial still has the common supports, moments and signed tables. Every imported equation has zero vector in the ternary calculus, so repeated multiplication and local exchange still work on those supports. The conclusion is simultaneous even for adaptive choices of the earlier questions.

## A true extension for each local query

For a generating closure $`U=W_A`$ with $`|A|\le q`$, the graph on vertices outside $`F_A`$ with edges outside $U$ is connected. Otherwise let $R$ be the smaller side of a disconnection, taking at most half the vertices. Every edge of $`I(R)\setminus U`$ then has two ends in $R$, so

```math
            2|I(R)\setminus U|\le 9|R|.
```

The [score bound](../lean/SurvivingReleaseWindows.lean) gives $`2|U|\le47|A|`$. From expansion, $`(2/5)|R|\le 2|I(R)|-9|R|\le 2|U|`$. Thus $`|R|+|F_A|\le(235/2+5)|A|\le H/2`$. Adding $R$ contradicts strict increase. This is `SurvivingReleaseWindows.outside` with the interpretation that fresh edges on a disconnected side are internal.

As a first application, consider $j$ raw values in the retained support, with $`j+r\lt L`$. Use the size allowance with $`b\ge j`$. Fix a legal preimage on their generating closure, including any already held sites. Freeze the at most $`2j`$ guards read by those $j$ names. Choose a nonempty subset of the others preserving the measured conditions by the [Boolean zero-sum argument](when-one-more-request-restores-an-arbitrary-formula.md#an-earlier-completion-algorithm). One activated guard has more copies than the number of fully present vertices. Keep the closure labels. Complete the rest by a spanning tree rooted at an activated copy outside, with divergence one everywhere else. Payments remain one. Use the same deterministic section from labels to the original word. This gives an **actual earlier satisfying word** with these $j$ values. Only requested earlier bits count as values to be preserved through the guard change. The false trial itself need not have an extension.

This argument by itself does not cover one dense polynomial. Its different monomials might need different trees and different roots.

## A common projection for a dense line

Use the signed integer kernels of the previous note reduced modulo three. Each arithmetic label has a unit singleton weight. Fix the current base, including a legal preimage for all further supported pins. For each monomial of $p$ use the generator for the base sites and its own sites. Take any component tag $X$ occurring in the decomposition of any of these monomials, and any legal assignment $x$ on $X$ extending the base. The tag is inside one generator. For each other monomial $m$, let $`U_m`$ be the generator on the **union of the two original site sets**, including the base sites just once. This costs at most $q$. It contains $X$ and the domain of $m$. It has at most $`w_0=5q`$ fully present vertex tests.

For a Boolean guard setting $c$ keep all payments one and $`T=\tau`$. Given a full labeling use the section in the previous note with those guards, including its fixed fallback on a failed row. Denote the resulting function for term $m$ by $`m_c`$. For fixed labels each raw bit is a function of at most two guards. This holds even on the fallback, since its selection depends on the enabled values only. Form

```math
             h(c)=\sum_m p_m\, (P_{X,U_m}m_c)(x).
```

All the kernels here enforce **all** present vertex tests, even when an active guard would allow one to fail. The function $h$ has Boolean polynomial degree at most $`2b`$ in the guards. By the projection and intersection identities, $`h(0)`$ is the sum evaluated at $x$ of the pulled-back components on tags contained in $X$. Thus if $`h(0)=0`$ for every such tag and point, induction from the smallest tag gives the zero vector for $p$. Using all legal points avoids any inference from a vanishing signed mass.

## First interpolation, over the copies of one guard

Fix a nonzero $c$ satisfying the earlier measured conditions at $`T=\tau`$. Choose $`B_0`$ vertices carrying one of its active guards, calling this set $C$. For each subset $`D'\subseteq C`$ of size at most $`w_0`$, keep the tests on $`D'`$ and omit the tests on $`C\setminus D'`$. Keep all vertices outside $C$ tested. On **all** edge labels extending $x$ use the product

```math
 \prod_{e\notin X} w_e(y_e)
 \prod_{v\notin E(X)\cup(C\setminus D')} R_v(y),
 \qquad
 R_v(y)=\frac{Q_v(y|_{I(\{v\})})}{\prod_{e\in I(\{v\})}w_e(y_e)} .
```

There is no quotient by the weight of $x$. Every nonzero term is supported on legal earlier words. All payments are one, the omitted vertices have an active guard and the fixed vertices in $`E(X)`$ were legal. Therefore the weighted sum of $p$ is zero.

For each $m$ the marginal of this product on $`U_m`$ is the **same formula restricted to that domain**, with the vertex factors restricted to $`E(U_m)`$. To see this, more than $`w_0`$ tests are omitted, so at least one omitted vertex lies outside $`E(U_m)`$. In the connected remainder outside $`U_m`$, choose such a vertex as root. Sum out checked vertices in order of increasing tree distance from the root. Each has a parent edge outside $`U_m`$ used by no remaining factor except its own vertex factor and singleton. The eight-port marginal removes that factor. Omitted vertices require no step. All remaining unobserved singleton weights sum to one. This works for each term of the **same** full weighted sum.

Now treat the indicators $`t_v`$ of membership in $`D'`$ as Boolean variables. In each restricted formula replace the optional factor at $`v\in C\cap(E(U_m)\setminus E(X))`$ by

```math
                              1+t_v(R_v-1).
```

Sum the resulting restricted terms with their coefficients. This defines a polynomial $g$ of degree at most $`w_0`$ on the copies. Evaluate on **all** labelings of the restricted domains extending $x$, using the fallback where necessary. No omitted vertex factor is required to vanish. We have just proved that $g$ vanishes on every subset of size at most $`w_0`$. Multilinear interpolation gives $`g(1)=0`$. For example, if the value on a smallest counterexample were nonzero, the alternating sum on its subsets would be nonzero even though every monomial omits a coordinate there. At all ones the full local kernels are restored, giving exactly $`h(c)=0`$.

A single missing check could have landed inside a monomial domain. The resulting global law need not have its anticipated marginal. The margin of more than twice the local test count supplies an omitted vertex **outside each domain** during every interpolation evaluation.

## Second interpolation, over the guards

At fixed $`T=\tau`$ the measured conditions reduce to $r$ homogeneous linear forms $`\ell_i`$ on the guards, since they hold at zero and each measured release is a sum of two guards. The polynomial

```math
                 h(c)\prod_{i=1}^{r}(1-\ell_i(c)^2)
```

vanishes on every nonzero Boolean vector. Its degree is at most $`2b+2r\lt2L`$. Thus its alternating sum on the cube vanishes, which gives $`h(0)=0`$. Both uses of interpolation, including the masking of the ternary reports, are in [ReturningEarlierEquations.restore](../lean/ReturningEarlierEquations.lean) at `05a55e01b`. This proves the claimed zero vector. The [dynamic multiplication proof](when-every-small-view-of-a-false-trial-still-extends.md#linear-combinations-and-multiplication) applies with the new equations added. Further supported pins can be handled by the same argument with the enlarged base.

If the earlier measurements just fix $r$ zero releases and the targets, freeze their $`2r`$ guards and use the alternating sum on the remaining guards. Then an equation valid over **any** field there works in that field under $`b+r\lt L`$. The general affine masking argument above concerns characteristic three. An equality in one field cannot be exported as an arbitrary dense equality in another.

## Where the argument stops

At $`j+r+2D=L`$, the [paired zero tests](routing-polynomial-questions-about-the-original-signed-word.md) isolate all zero releases. With the complete false target already given, the reader can evaluate the original formula and reject the joint question. The learned equation would contradict the measured trial directly, within degree $L$ when that budget is available. With the target still to be chosen this same threshold contains arbitrary SAT. Thus the difference between the two tasks already matters on known Boolean words.

The restriction on reuse is mathematical. No lower bound is asserted against arbitrary code inspecting an earlier witness, or against unbounded branching and learning or the global integer sum. The [unrestricted selector implication](when-one-more-request-restores-an-arbitrary-formula.md#where-selection-is-left) still applies to any total polynomial program, whatever earlier information it computes.

## Checks and aliases

* [The direct replay](../experiments/restoring_earlier_equations_after_a_false_ternary_trial.py) at `3541c5b54` independently multiplies whole-ring transfer matrices. In the small analogue, nine vertices have two incident labels each, with allowed divergence one or two modulo nineteen. With five copies and two local tests, sixteen retained subsets suffice. Both the signed and positive calculations recover all 61,731 projected entries. On every position a single omission inside the projection instead changes entries. The all-tested full ring has no support. This analogue checks the interpolation operation. The nine-port graph uses the connected-remainder proof above.
* Seventy guard comparisons used arbitrary two-guard truth tables. `ReturningEarlierEquations` checks alternating cancellation, the low layers, the origin and both steps together in Lean 4.19.0 at trust zero with Mathlib `c44e0c8ee`. Reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The theorem assumes the existence and degree of each copy polynomial and its zeros on the low layers. Constructing those polynomials from the graph, passing to raw clauses and the dynamic proof are handwritten.
* The relevant operations for reuse are low-degree interpolation on a Boolean down-set, omission of coordinates, tagged conditional marginals and polynomial calculus with learned identities. The first interpolation works prime by prime without inverting any number of copies. It does not infer pointwise validity from a single moment.
