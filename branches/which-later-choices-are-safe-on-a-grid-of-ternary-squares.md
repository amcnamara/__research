# Which later choices are safe on a grid of ternary squares

December 15, 2026. Family 947.

**Decision.** On the [ring with a grid attachment](one-affine-piece-suffices-for-a-prescribed-ternary-arc.md#adding-a-grid), fix the forward reading one at the reflected joint. Allow an arbitrary list of further prescribed link colours on the old ring, including the two senders into the grid. There is a simultaneous choice of lines off triangles, readable from the signed input. After that choice, full degree-three polynomial calculus on the square boundaries decides every later prefix in any order. Keeping the first surviving option at each step produces a checked witness whenever one exists. Degree two can accept the first impossible option even with just one further request. Instead of a list, a single further request may be anywhere on a link of the attached grid.

[Public algorithm](../experiments/choosing_two_ternary_arcs_before_any_greedy_line_order.py) · [Local proof spaces](../experiments/checking_every_affine_restriction_of_three_ternary_cells.py) · [Signed choices](../experiments/probing_the_grid_attachment_on_both_signed_choices.py) · [Lean checks](../lean/ThreeReadingsAfterACutGrid.lean).

The earlier [affine replacement](one-affine-piece-suffices-for-a-prescribed-ternary-arc.md#using-one-replacement) already constructs a word for the first request by finding one piece with a full boundary and choosing independent representatives elsewhere. Its rank estimate pays for one prescribed reading. Here the algorithm uses triangle membership and cycles of port pairs. It needs neither the four-cell partition nor any tests of independent representatives. The proof uses the construction of the family. Here a link is external to its two cells, and an old link excludes the two new returns from the grid. No conclusion is drawn for a general chart with one affine replacement.

## Public rule

Use the [signed recovery and bounded-degree probes](choosing-ternary-lines-without-listing-the-square-covers.md#what-a-probe-costs). The input consists of signed clauses and signed literals selecting rare choices on external arcs of square cells. The underlying contracted graph is simple. A square in the expanded cubic graph crossing cells would have to use two of the disjoint external links, requiring parallel arcs between the same cells. Thus the cells are unambiguous. Coordinates, port order and reversal of all arrows may vary. Equality of a port pair in centred coordinates is the corresponding line in the recovered frame. Indeed the two planes are intrinsic, and each has a distinguished pair of proportional port directions on its homogeneous kernel.

Work over $`\mathbb F_3`$. In the construction subtract $`(0,1,0,2)`$ from the four readings of a cell. Its equations in these coordinates are

```math
X+Y=Z+T,\qquad (X-Y)(Z-T)=0.
```

Keep the field equations $`u^3=u`$, transports, all requested readings and every line already selected. Build a graph with one vertex for each of the two port pairs per cell. Its edges are the external links. Each pair has degree two. Mark the whole cycle of every pair belonging to a cell on a triangle of the contracted graph. In each cell outside the triangles, impose equality on the unmarked pair if just one pair is marked. If neither is marked, choose either equality. The case of two marked pairs at such a cell does not arise here.

For the remaining cells try either equality first, appending the row if the degree-three space does not contain one. Otherwise try the other equality. A complete choice leaves linear equations over the field. Solve, lift through the local table, and check the original signed clauses and every literal. The test on any prefix uses repeated multiplication of all available lower-degree consequences, including after cancellation. On $n$ cells there are at most $`2n`$ terminal variables and $`\binom{2n+3}{3}`$ monomial columns. Gaussian elimination with repeated saturation is polynomial, with at most $`2n`$ trial calls plus an optional initial check. Outside the promise a stall is a refusal.

## Why all initial choices are safe

Use $`k\ge3`$ pieces and torus side $`r\ge4`$. In construction coordinates write an intact piece as

```math
(x,a,f,d),\quad (b,y,a,c),\quad (c,d,e,t),\quad (e,f,z,b).
```

Conservation gives $`x-t=z-y`$. Link $z$ to the next $x$ and $y$ to the next $t$, except that the last $y$ is minus the first $t$. On piece zero, send $e,f$ into the missing-vertex torus instead of directly into the fourth cell. The two returns feed that cell. Their sum remains $`e+f`$ by summing **all** grid conservation rows. Thus the same difference propagates. The closing relation forces the first $t$ to be zero since two is invertible. The prescribed first $x$ is one, so all differences are one. All these consequences are linear.

The intact cells and the first three cells of piece zero lie on triangles. The other cells do not. Indeed each intact piece is complete, the first three cells still form a triangle, and the two connections between adjacent pieces have distinct ends on each piece. A triangle across three pieces would need a cell meeting both neighbouring pieces. The punctured torus has no triangle and the four reconnections add none.

The output pair of the modified fourth cell touches a triangle by its link $b$. Its input pair lies on the cycle from the last diagonal level of the torus to level zero, with no triangular cell on that cycle. Thus the two grid returns must be equal. Number the torus levels by the sum of grid coordinates modulo $r$. The pair cycle between levels zero and one includes the two senders into the gap. More precisely, in the complete torus the outputs of one level and the inputs of the next form a single cycle, since alternating through the two directions advances one position within a level. Cutting out the original vertex cuts this cycle at its output pair, with the two ends now joined to the two senders. Every pair on this path is marked. All other cycles wholly within the grid are unmarked, including the return cycle completed by the input pair of the fourth cell. In particular no grid cell has two marked pairs.

For **every** pair $`e,f`$ put $`h=-e-f`$. On links from level zero to level one, use $e$ along the first direction and $f$ along the second, including the two new entries. On every other grid link use $h$. Affected cells see $`(h,h,e,f)`$ or $`(e,f,h,h)`$, and satisfy the chosen line because $`2h=e+f`$. The remaining cells admit both lines. The modified fourth cell sees $`(h,h,z,b)`$ with $`2h=z+b`$ by the first three conservation equations. Hence all original link choices on the ring up to and including the two senders are preserved. Conversely the first three cells are necessary in every completion. This permits simply dropping the fourth product and all grid products in the negative proof for these requests.

If the **only** extra request is inside the grid, the construction uses one of $`e,f,h`$ there. Each can take any prescribed value in the first three cells, as checked in Lean. Every remaining intact piece can realize any increment, so the ring can close. For later prefix tests keep the entire linear system of the already selected grid lines and the fourth line. Eliminating it gives affine constraints on the first piece, perhaps inconsistent. No claim about preserving arbitrary lists of interior grid requests is needed.

## A cubic certificate for every later prefix

Subtract the current $t$ from the ten entries of a piece. Denote the normalized variables again by their old letters. Then $`t=0`$, $`x=1`$, $`z=y+1`$ and $y$ is the increment to the next incoming value. In the last piece the increment returns to zero. Eliminate by

```math
c=b+y-a,\qquad e=c+d,\qquad f=1+a-d.
```

The four free coordinates in this description are $`(a,b,y,d)`$. Use the first three products below on the modified piece and all four on intact ones.

```math
(1-a)(f-d),\quad (b-y)(a-c),\quad (c-d)e,\quad (e-f)(1+y-b).
```

For $`A\subseteq\mathbb F_3`$ represent a proper possible set of a reading $v$ by the equation

```math
\prod_{\alpha\in A}(v-\alpha)=0.
```

The empty product refutes. A full set needs no equation. We show by induction that the exact possible set of the next incoming reading is available in this form within degree three.

**Modified piece.** The incoming value is already zero. Any line prefix, link requests and retained linear grid constraints restrict its four coordinates to an affine flat. The [finite check](../experiments/checking_every_affine_restriction_of_three_ternary_cells.py) visits every nonempty affine flat by enumerating reduced row echelon systems with a constant column. There are $`1+120+1170+1080+81=2452`$ of them. Evaluate the three products on all $`3^4`$ points, leaving twelve before restriction. For each flat take the actual image of $y$ and check membership of the displayed polynomial in the full proof space. Inconsistent affine systems end at linear elimination. Counts for the other systems are below. A row counted at two may already follow linearly.

| Image size | By degree two | First at three | No row needed |
|---|---:|---:|---:|
| 0 | 910 | 56 | 0 |
| 1 | 765 | 241 | 0 |
| 2 | 162 | 164 | 0 |
| 3 | 0 | 0 | 154 |

**Intact piece.** The local degree-three space on 35 columns reaches rank 30. Quadratics and lower terms evaluate with rank five on the five actual points. By soundness this proves that every polynomial through degree three vanishing there is available. It also proves that any further equations of degree at most two restrict these points exactly at the same cap. Indeed, multiply an added row by one coordinate and replace the result by a quadratic with the same values. The difference is in the available space. Iterate, obtaining all products as quadratic representatives. Point indicators are polynomials in the coordinates, so every function supported on discarded points can be derived, including any required unary image polynomial. This is the step that uses dynamic degree rather than a single matrix fill.

If a local link is prescribed, its value is the incoming reading plus an affine function of the four normalized coordinates. Solve for the incoming reading. Substitute into its previous unary row and every local request. These rows have degree at most two. The outgoing reading is now affine too, so the intact calculation gives the required next row.

Without a local link request, line choices depend only on the four normalized coordinates. Their exact allowed increments are available by the same calculation. The outgoing set is the sum of the incoming and increment sets because either normalized choice translates by every possible incoming value. If either set is a singleton, shift the other polynomial using that linear consequence. If both contain at least two values, their sum is the entire field by the elementary three-element calculation checked in Lean. Empty sets already refute.

At the end, impose return to zero. The induction carries exact images because the shared incoming scalar specifies both connecting readings once the difference is one. A missing zero gives a constant contradiction. If zero survives, concatenate realizing choices and lift the exterior. This proves the prefix test, including a false initial list. It also proves by induction on the greedy steps that a first surviving option always extends when the initial instance is feasible.

## What reaches the print

[Atserias and Ochremiak, Lemma 7](https://arxiv.org/pdf/1711.07320v2#page=21) requires bounded unit-coefficient substitutions and implications on Boolean evaluations. The long conserved sum and ternary coordinate changes require a direct degree check here. A local proof over affine forms expands each multiplication as a linear combination of variable multiplications and the original row. A polynomial of degree $d$ differs from its affine elimination by linear equations times terms of degree at most $`d-1`$. This follows by substituting one pivot at a time and factoring the difference of powers. Field equations of affine forms follow by the Frobenius identity. Thus none of the eliminations, translations or substitutions in the induction raises the cap. The local calculations use no extra names as extension axioms.

Apply the [cubic recovery of the boundary products](choosing-ternary-lines-without-listing-the-square-covers.md#what-a-probe-costs) and the [degree-four entrance from the signed clauses](what-it-costs-to-read-a-ternary-slope-on-a-signed-cover.md). Each request is a selected incidence, yielding its affine reading by the local conflicts. Hence native incidence refutations cost at most three, and raw refutations at most four. For trial lines the corresponding affine rows are trial premises. For impossible original lists outside the grid interior even the simultaneous choices need not be premises, by the dropped-product argument above. The quadratic failures below are measured on the boundary system. They give no lower bound for a proof retaining the interior names.

## Checks on actual signs

Use [the generator](../experiments/forcing_both_lines_and_branching_on_one_ternary_arc.py) at $`k=4`$, $`r=4`$ and signing seeds 37 and 38. The original 2,790-clause hits are $`-1064,-1190`$. For each trial use 60 deterministic orders by shuffling the cells after choosing a preferred side at each. The table counts verified quadratic hits in the two signs.

| Extra demand | Original order rule with shuffled preferences | Simultaneous choice first |
|---|---:|---:|
| None | 57, 57 | 60, 60 |
| $a=0$ | 55, 50 | 56, 50 |
| $e=0$ | 56, 57 | 59, 60 |

With $a=0$, the extra literals are $`1168,-1631`$. Including the 16 simultaneous choices, the first impossible lines occur at steps 21 and 23 for order seeds 5 and 2 respectively. In the two residual affine charts there are ten and eight variables. Degree two leaves quotient dimensions 29 and 7. Degree three and degree four both refute. The cubic search agrees through the preceding line, chooses the opposite option and lifts a word in each signing. Separately the two requests $a=2$ and $e=1$ each extend, but their conjunction fails already at the quadratic root. The signed pairs are $`(423,843)`$ and $`(783,-674)`$.

The [replay](../experiments/probing_the_grid_attachment_on_both_signed_choices.py) also tests both signs on 3,600 and 7,110 clauses. For all three sizes it realizes all three values of each of $a,e$ and one simultaneous list of 30 link requests per signing. Lean 4.19 at trust zero reports only `propext` for the four local lemmas. The proof-space ranks and signed lifts are checked in Python. This is a restricted search and proof comparison. It changes neither the unconditional class goal nor the conditional objective.
