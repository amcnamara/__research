# Which crossing affine tests survive an interleaving

December 14, 2026. Family 947. Synthesis for `recovering-many-independent-polar-components-under-one-affine-mix`. Assume the direct summands and one admissible polar order per summand have already been obtained. The [receiver](../experiments/recovering_independent_polar_components_from_mixed_rows.py) at `57fd05735` owns acquisition. The [merging procedure](../experiments/interleaving_polar_components_with_crossing_affine_equations.py) at `249e7492f` prices a joint order. A rank bound on crossing relations is sufficient. The actual cost can be much smaller.

## Exact cost of a shuffle

Use the [unary insertion formula](how-many-affine-tests-remain-after-inserting-unary-guards.md#the-optimum-at-a-fixed-order) at `39c7663ac`. A row means a multilinear Boolean quadratic wanted zero. Write $F$ for the input row span, $A$ for all linear parts of affine rows in $F$, and $`\epsilon=[1\in F]`$. Assume the polar image is a direct sum of spaces supported on independent subspaces $`U_i`$ of the linear forms. Use the actual supports, spanned by the images of the polar maps in each summand. In particular

```math
 U=\bigoplus_i U_i,\qquad A_i=A\cap U_i,\qquad
 r=\dim(A\cap U)-\sum_i\dim A_i.
```

This charges rank modulo every local affine direction. Affine directions outside $U$ can be taken as unary guards after the planes. The single constant contradiction is accounted for globally. Even when it belongs to every local row space, include it only once.

Take one local ordered basis of polar planes in each summand, each allowing product lifts in $F$. A shuffle means an interleaving preserving those local orders, processed suffix first. It is legal before accounting for the affine rows, since every local increase remains an increase in the direct sum. Conversely any product polar belongs to just one summand because ranks add and every nonzero alternating rank is at least two. Its two factors have linear parts in that summand. Thus a global admissible order restricts to local admissible orders with the same lifts.

At a prefix let $`W_i\subseteq U_i`$ denote the local span of normals already used, $`W=\bigoplus_i W_i`$, and

```math
 R(W)=\dim(A\cap W)-\sum_i\dim(A_i\cap W_i).
```

This is monotone. The space $`A\cap W`$ maps into $`(A\cap U)/\bigoplus_i A_i`$, and its kernel is exactly the direct sum of the local intersections. Adding one plane, let $c$ denote the increment of $`R(W)`$, and let $q$ be the increase in dimension of $`A_i+W_i`$ in its own summand. The increase in dimension of $`A+W`$ is $`q-c`$ by subtraction. In particular $`0\le c\le q\le2`$.

Let $`k_i`$ count the local steps with $`q=0`$. Let $k$ count the supplementary tests after a single use of `fill` on the global order. Then

```math
 k=\epsilon+\sum_i k_i+\sum_{\text{steps}}[0\lt q=c],
 \qquad
 \epsilon+\sum_i k_i\ \le k\le\ \epsilon+\sum_i k_i+r .
```

Every locally lost increment is still lost. An extra loss occurs only when the crossing increment consumes the entire positive local increase. In particular locally optimized lists at `45c85f8e8` and **any** interleaving give an additive error at most $r$ compared with the globally best chart. No upper bound on the total number of two-dimensional increases is needed for this statement.

## Exact optimization for fixed lists

Use a vector of prefix lengths as the state. Its aggregate span is independent of the path to that state. A move removes the last remaining plane of one local list. Its cost is one if that plane is contained in the span of all other remaining planes plus $A$, and zero otherwise. This is the insertion formula read backwards. The [usual linear-extension recurrence](https://ijcai.org/proceedings/2016/92) uses the same lattice of prefixes for counting. Here the recurrence minimizes the sum of these binary edge costs.

If any terminal plane costs zero, remove it immediately. Move it to the end of any optimal shuffle. Local order is preserved. The plane is still free there. Each intervening plane sees a weakly smaller earlier span, so its price cannot increase. This proves the greedy exchange, including ties. [Lean](../lean/ExposedTerminalPlaneShuffle.lean) at `4115fa141` verifies the list argument for any nonnegative price increasing with inclusion of earlier steps. The exposure test and the preservation of the component orders are supplied by the preceding argument.

The implementation forms a column list of a basis of $A$ and two normals per remaining plane. A final plane is contained in the other span exactly when the space of column relations projects onto both of its slots jointly. Indeed one can cancel each slot independently using the other columns. This permits checking all terminal candidates with one elimination.

If no final plane is free, spend one and branch on every component with steps left. Keep a least-cost success. For $s$ lists of respective lengths $`m_i`$, unrestricted memoization has at most $`\prod_i(1+m_i)`$ states. With a cap $b$ on paid steps, suppress the forced free moves inside each call. The search has at most $`1+s+\cdots+s^b`$ calls before memoization, each with polynomial work. Thus either a bounded component count or a bounded paid allowance gives a polynomial clock for this stage. A logarithmic paid allowance alone does not give that clock by this analysis. The constant $`\epsilon`$ is added after the search. Every success is verified as an original-row chart. A refusal at a cap applies to the supplied lists.

## Sharp crossing prices

For $`s\ge2`$ use a pair product $`a_i b_i`$ per component, the $`s-1`$ rows $`a_i+a_1`$ for $`i\gt1`$, and the row $`1+\sum_i b_i`$. Crossing rank is $s$. In the quotient all first normals coincide and only the last second normal is dependent. Thus every order leaves exactly one test. Removing the last row leaves none. No initial displacement has rank one on the full row space. Moving multiple planes gives independent nonconstant differences. Moving a single plane cannot annihilate every affine row.

Conversely take the two local products $`ab,(1+b)c`$ on each of two three-bit components. Join the components by the single affine relation $`a+c+a'+c'`$, using primes for the second component. The sum of two local polars cannot lift to a product because its tail contains $c$ outside $`\langle a+c,b\rangle`$ and no local affine correction is available. Thus every admissible local list uses both displayed planes. The link first enters the accumulated span when both lists are complete. This last step adds only one direction locally and loses it in the quotient. All 24 interleavings with either local order leave one test. Disjoint copies force the whole crossing rank. For a single component the only nonzero displacement with proportional nonzero rank-one differences on both products would have to flip both $a$ and $c$ while fixing $b$, giving the different affine labels $b$ and $`1+b`$. A flip acting on just one product changes the crossing relation. This also excludes rank one in the disjoint repetition.

## A strict price for keeping components together

The [control and direct enumeration](../experiments/checking_the_cost_of_every_small_polar_shuffle.py) at `3de785e63` use the same pair as the receiving [public grouping experiment](../experiments/check_recovery_of_polar_components_and_affine_links.py). Take two copies, numbered 1 and 2, of the following component in displayed suffix-first order.

```math
 ab,\qquad (1+b)c,\qquad de,\qquad (c+d)f .
```

Write the crossing rows as

```math
 a_1+c_1+d_2,\qquad a_2+c_2+d_1.
```

There is no local affine direction. Of the fifteen nonzero polar combinations just the four listed and the sum of the first two have rank two, as direct elimination verifies. The latter sum fails the lift as above. Each component is indecomposable. The first two planes share $b$, so must lie in the same summand. The last plane contains $`c+d`$, whose two summands are already supported by the second and third planes. Independence across summands forces all four together.

Each component has 18 valid orders, all with zero local charge. If one component is taken in full before the other, quotienting the second by the completed component imposes $`a+c=0`$ and $`d=0`$ on normals. Only the plane of $de$ has one-dimensional image. Any order with no charged step would have to grow by exactly one at each of the four steps. After $de$ every other plane would still add two, which rules this out. The direct count gives 324 admissible concatenations per orientation, each costing one. The remaining 252 orders per orientation fail normal growth.

Instead take the first two planes on both sides before either third plane. The crossing relations spend one dimension each on those two-normal third steps. The fourth planes still add their private $f$ directions. No test remains. Among the 70 shuffles preserving the displayed local orders, the counts at costs zero and one are respectively 70 and 0 without links, 53 and 17 with the first link alone, and 36 and 34 with both.

Over all 22,680 shuffles of the admissible pairs of orders, there are 1,024, 9,720 and 11,936 at costs zero, one and two respectively. A second computation intersected literal annihilators on the twelve-bit cube and checked every minimum against the recurrence. Of 324 locally optimal order pairs, 112 admit a free shuffle and 212 need one test. For example, on both sides put $de$ first and keep the other three in their former order. Whichever side finishes the first two original planes last then loses its new $c$ direction. Ten shuffles cost one, the other sixty cost two.

## Growing difference and scope

Repeat the pair on $t$ disjoint sets of coordinates, with both links per pair. Add one global row

```math
 1+\sum_{i=1}^{2t}(e_i+f_i).
```

Crossing rank is $`2t+1`$. Before this last row each pair evolves independently of the others. An additional affine row can only decrease the projected increments. Thus every concatenation of whole components costs at least $t$ tests, regardless of component order or local choices. For the adverse local orders starting with $de$, even an arbitrary shuffle costs at least $`t+1`$, since the last private $f$ direction also disappears. Taking those whole components in order attains that bound. In contrast the displayed orders with the free shuffles above cost one in total. The private $f$ directions allow the new row to enter only at the final step.

This example survives the rank-one preliminary test. A shift acting on two components gives nonzero differences with independent linear parts. For one component a rank-one candidate would have to kill all affine rows, forcing $`\Delta d=0`$, $`\Delta a=\Delta c`$ and $`\Delta e=\Delta f`$. A change in $b$ gives independent linear parts on the first two products. Changing $a$ and $c$ together with $b$ fixed gives the distinct differences $b$ and $`1+b`$. The remaining simultaneous change in $e$ and $f$ gives $d$ and $`c+d`$. This excludes rank one and, in particular, an entirely free shuffle after the global row. A completely ordered nonzero system would admit a rank-one direction by flipping the first active flag.

The test transported the local polar lists through the input mixing and mixed the output rows independently. At 12, 24, 36 and 96 variables the selected order needed one charged step. At 96 there were 64 visited prefixes. The checked [ordered trial](one-affine-guard-per-bit-with-logarithmically-many-readouts.md) at seed 36 returned primary integer 71179844073552597177309359710. A single high $e$ already solves the unmixed display. The example separates ordering costs. It is not a hard SAT instance.

The receiver used this fixture to challenge the public acquisition of pairs and adopted global unary insertion before charging. At 36 variables its blind grouping step reduced four outputs to one. The receiver owns the signed comparison at `7a312e237`. Here the supplied lists are essential. With fixed shuffle budget or fixed component count and a logarithmic cap on actual outputs, the subsequent randomized trial has polynomial cost on both signs, at least three quarters success on every covered YES and no false hit. We do not obtain an unrestricted decision procedure.

A clean archive of `3de785e63` reproduced the shuffles, mixed tests, three axiom-free Lean 4.19 declarations, parity and the fixed-host checks on 2,048 assignments.

```sh
python3 -B experiments/checking_the_cost_of_every_small_polar_shuffle.py
lean --trust=0 -DwarningAsError=true lean/ExposedTerminalPlaneShuffle.lean
```
