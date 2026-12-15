# Choosing ternary lines without listing the square covers

December 15, 2026. Family 947.

**Decision.** On all three prescribed readings of the [eleven squares and their series expansions](choosing-ternary-square-readings-across-two-edge-cuts.md#how-many-lines-must-change), probe one line at a time by polynomial calculus over $`\mathbb F_3`$. The first line of either type which survives at degree four can be kept. This works in **any order**, including in the original expanded system, with no decomposition into series required by the algorithm. Every final choice lifts to a checked signed SAT word. The constant four is sharp for an order-independent guarantee on the square boundary equations across this family. On the unexpanded core keeping the internal colour variables lowers that guarantee to three.

[Solver](../experiments/choosing_a_square_line_by_successive_ternary_probes.py) · [Minimal failures and matrices](../experiments/checking_all_first_dead_ternary_line_probes.py) · [Signed replays](../experiments/testing_successive_square_probes_on_signed_words.py) · [Formal products](../lean/PassingTernaryProductsAcrossAChain.lean).

## What a probe costs

Start with the signed clauses and one rare literal specifying an exterior arc colour. Use the [recovered transport and square frames](when-two-square-partitions-give-different-ternary-choices.md). Local terminal colours $`x,y,z,t`$ satisfy the following exact system.

```math
 z+t=x+y+1,\qquad p=y-x-1,\qquad q=z-t-1,\qquad pq=0.
```

The two lines mean $p=0$ and $q=0$. Include the affine edge transports and request, and the field equations $`u^3=u`$. After identifying the edge readings there are two arc variables per square. Add one trial line and compute the full space of polynomial calculus at the chosen degree, allowing multiplication again after a degree fall. Reject the trial if the span contains one. Otherwise retain the line and move to the next square. If the first choice is rejected, try the second. Once every cell has a selected line, solve linearly and invert the checked local relations. Outside the guarantee, failure to reach a word is a refusal. In particular, two refutations after a tentative prefix only rule out that prefix.

To price this test on the earlier charts, use the [formal degree transfer](what-it-costs-to-read-a-ternary-slope-on-a-signed-cover.md) and translate each extra line by the same affine maps. In slope coordinates the reading is offset plus slope times port number. In incidence coordinates it is the sum of option bits weighted by their local labels. To check the boundary product, let $h$ be the internal top-left colour before its unit shift. After solving the sums the four slope squares equal one for the differences

```math
 h-z,\qquad -x-h-1-t,\qquad h+1-x,\qquad -z-h-y .
```

With field equations, the [local calculation](../experiments/checking_all_first_dead_ternary_line_probes.py) derives $pq$ at degree three and misses at two. The ranks at degree two and three are 4 of 15 and 21 of 35. Direct incidence ranks give 24 of 45 and 150 of 165, with the same first successful degree. Affine elimination is reversible at these caps by rewriting one factor at a time. A field cube of a linear reading follows by additivity of cubing and the local field equations, including the Boolean squares in incidence coordinates. Thus a boundary refutation at cap $d$ lifts at $`\max(3,d)`$ in both charts. At the original SAT source use the signed degree-four entrance, including any four forcing clauses. The new probe equations are hypotheses on the rare bits, with affine expansion charged. A probe is not an unconditional proof of the retained line.

For $n$ variables at constant cap $d$ there are $`M=\binom{n+d}{d}`$ monomials before any affine elimination. The [formal closure](../experiments/ternary_cubic_closure_after_the_signed_choice_totals.py) needs at most $nM$ new variable products of independent rows, plus the initial rows. Ordinary dense elimination costs $`O(nM^3)`$ field operations per trial on these bounded-degree systems. There are at most two trials per cell. All stages, including public parsing and checking the returned assignment, are deterministic and polynomial. Failed recognition or a missing rank certificate in an optional acceleration can be treated as a refusal.

## Which orders matter at eleven cells

Use `hard(1)` in the [signed generator](../experiments/a_prescribed_colour_requiring_many_changes_of_square_line.py). In the public recovered order write zero for choosing the input line. The third reading has a simultaneous centre, so every sequence works on the base. For the other two each independent selection gives only the centre and hence misses the request. Here are actual cubic probe words, represented by their choices before linear solution.

| Seed | Two noncentral requests | Central | Noncentral choices | Cells with three changed ports |
| ---: | --- | ---: | --- | ---: |
| 37 | $`-366,-559`$ | $`-160`$ | `00000101100` | 6 |
| 38 | $`-572,-148`$ | 329 | `00001000101` | 4 |

The [two-junction search](following-opposite-pairs-to-a-prescribed-ternary-witness.md) succeeds on all these inputs. It produces a different word on every noncentral request. Quadratic boundary probes on seed 37 first retain an impossible prefix after six successive input lines. The first five do extend. On seed 38 quadratic probes already find the displayed words.

For the finite order check fix the first noncentral request at seed 37. The 234 feasible complete line selections have 95,302 distinct restrictions. Among choices of at most one line per cell, count an impossible set as minimal if dropping any of its members makes it feasible. The numbers by size from two through eight are

```math
 1,\quad 12,\quad 53,\quad 55,\quad 50,\quad 24,\quad 18 .
```

There are no others. Twelve of the 53 four-line sets survive cubic boundary closure. For example take output at zero-based cells 0, 1, 2 and input at cell 9, trying those sides first. The algorithm keeps all four, and no completion is possible. **Each** of the twelve has exact degree three in both the slope and incidence descriptions. The calculation saturates both at degree two, then checks the slope refutation at three and uses the affine incidence simulation. The six-input prefix already refutes at two on each of those charts. These degree-two successes still have consistent affine rows. Every other minimal failure refutes at most cubically on the boundary rows, so also cubically with internal variables retained. Larger infeasible partial selections contain a minimal one. This proves the order guarantee on the base with those variables, and the twelve examples show why two cannot suffice.

## A rank test for all further affine restrictions

Grant [Laurent and Mourrain, Theorem 1.5](https://arxiv.org/pdf/0812.2563#page=4) with a supplied functional and its flat Hankel rank. The current input supplies equations. Equal successive dimensions of a truncated quotient alone can be misleading. The false six-line prefix has dimension three both at degree two and on restriction to the lower columns, yet one pair of multiplication matrices fails to commute and two matrices violate $`A^3=A`$. Compare the [border basis criterion in Theorem 1.6](https://arxiv.org/pdf/0812.2563#page=5) for a monomial set connected to one and the [earlier common eigenspace method](one-public-selector-before-completing-the-multiplication-table.md). Here is the exact test and its proof cost over the ternary field.

Let $V$ be the vector space of polynomials through degree $d$ modulo the computed calculus space, using the nonpivot columns as basis. Require it to be nonzero with every basis monomial below degree $d$. Reduce products of each basis vector by each variable to obtain $`A_i`$. For every polynomial $g$ below degree $d$, multiplying its class by this matrix gives the class of $`X_i g`$. The reduced representative still has degree below the cap, so the difference can be multiplied within it. Check explicitly

```math
 A_iA_j=A_jA_i,\qquad A_i^3=A_i.
```

The operators have a simultaneous eigenbasis since the field polynomial splits into distinct linear factors. The vector of one generates $V$, as follows by multiplying up each monomial through degree $d$. Thus every joint eigenspace is one-dimensional and the projection of one onto it is nonzero. The original equations kill one on evaluation at the operators, so the joint eigenvalues solve the equations. Conversely any true point gives a joint left eigenvector by evaluation.

For new affine equations $`L_j=0`$ accept exactly when

```math
 \dim\biggl(\sum_j L_j(A)V\biggr)\lt \dim V .
```

Indeed the sum contains precisely the eigenspaces on which at least one of the new equations fails. If it is the whole space, express one as a sum of images. Lift each preimage to a linear combination of basis monomials of degree at most $d-1$. Multiply each new equation by these terms, then add the known calculus rows to obtain one. All operations fit cap $d$. [The Lean check](../lean/PassingTernaryProductsAcrossAChain.lean) gives the formal low-degree multiplication and the corresponding removal of an individual point.

On the noncentral trial the cubic quotient has dimension 146 with only 54 visible one degree lower. At four the ranks are 937 of 1,001 and 222 of 286 below, leaving the same 64. All ten multiplication matrices pass both checks. This certificate handles **arbitrary additional affine equations**, including imposing both lines on one square. The algorithm can use the matrix test without diagonalizing or listing any available words. A separate replay by the [evaluation split](how-far-a-cubic-pair-exclusion-travels-on-ternary-covers.md#recover-the-table-from-the-same-calculation) lists 64 actual boundary points in 930 child tests. The counts with zero, one, two and three cells satisfying both lines are 8, 21, 24 and 11.

Negating every centred reading swaps the two noncentral requests, and signing and public relabelling induce affine permutations of the readings. The base square partition is unique. On a square each of the two planes contains nine points. Any other plane would meet each in at most three points, so could not be contained in their union. Thus reorienting the square preserves this pair of alternatives up to permutation and nonzero factors modulo conservation. The calculation applies in every such chart.

## Why length adds no degree

Use centred coordinates $`(X,Y,Z,T)=(x,y-1,z,t-2)`$. Then $`X+Y=Z+T`$, $`p=Y-X`$ and $`q=Z-T`$. An inserted series connects consecutive cells by adding $`(1,-1)`$ to the two outgoing readings. Consequently

```math
 p_iq_i=0,\qquad p_{i+1}=1-q_i .
```

For $`i\le j`$ derive $`p_i q_j=0`$ at cap three, by induction with

```math
 p_i q_j=(p_i q_{j-1})q_j+p_i\bigl((1-q_{j-1})q_j\bigr).
```

[Formal induction](../lean/PassingTernaryProductsAcrossAChain.lean). Any forced input line implies all earlier input lines. Any forced output line implies all later output lines. An output before an input contradicts the intervening shift. Otherwise, for a chain of length $k$, transfer every input choice to $`p_1=0`$ and every output choice to $`q_k=0`$. The compressed product has just been derived. Conservation telescopes. Every compressed solution extends. Use all input or all output lines if only one type is required, choosing a true line if neither is required. With both types required, take the inputs first, then outputs, switching between the two prescribed sets. Each internal pair has fixed sum, and its difference can be chosen to make the selected line hold since two is invertible. At the switch the difference is free.

The compressed affine rejection at degree four now lifts to the expanded equations at degree four. The endpoint variables are actual readings, and once an endpoint product is derived its actual degree is at most two. Its extra history does not increase the price of multiplying it. For a central request the all-zero centred **compressed** solution always works unless the order in a chain is already contradictory. This proves completeness for the stated line probes. It does not assert completeness for arbitrary extra affine conditions on internal seams.

In particular, after any surviving prefix at least one next line extends. Either trial rejected by the algebra is genuinely impossible, and either one retained at cap four has a completion. This proves the algorithm by induction. The declared series chart in [the prior construction](choosing-ternary-square-readings-across-two-edge-cuts.md#how-many-lines-must-change) is publicly recoverable. The argument permits any labelling and order of its lines.

### Compare direct contraction and whole-layer reduction

The direct series contraction is already enough to return to a constant-size base. As an acceleration, the code matches pairs of affine factors which differ by scaling and a **nonzero** translation modulo unpinned conservation. Normalize each such seam so its two factors are $u$ and $1-u$ up to nonzero multiples. Check that the links are paths and that the internal coordinates have full independent rank over the endpoint forms even after the request. This last condition supplies exactly the freedom used in the extension. Repeated probes can then use just the compressed rows. The signed tests use two probing orders through 7,920 clauses. On each noncentral expanded request the matrix version returns the same word as the compressed quartic test in the second order. Dense closure on the entire large expansion is justified by the degree argument and was not run.

Whole-layer reduction can fail even here. Fix a base noncentral point with three ties and use $`k\ge2`$. At each of the three tied cells take a switch inside its series. Vary just that seam difference freely, independently at all three cells. All boundary readings on the expanded square system restrict to affine forms on $`\mathbb F_3^3`$. Each of the three parameters is itself a linear difference of these readings. For every degree from one to six a monomial of that degree with individual powers at most two cannot agree with a lower-degree function there, by interpolation. Thus even degree four cannot reduce its entire top layer on the expanded boundary system. This obstruction concerns those variables specifically.

On the [separate four-cell rings](../experiments/forcing_both_lines_and_branching_on_one_ternary_arc.py) of 1,080, 1,440 and 2,160 clauses, both signs at the reflected joint pass even the quadratic greedy run. The two-junction and earlier cactus tests decline. [One affine replacement](../experiments/reading_a_prescribed_arc_with_one_affine_four_terminal_piece.py) already works there. Those finite runs give no all-orders guarantee on such rings. The result on the eleven cells changes how to choose a word on a restricted public family. It gives no algorithm for general SAT and uses no quantum premise.
