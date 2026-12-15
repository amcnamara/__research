# One link option or two interior colours on a ternary tour

December 15, 2026. Family 947.

**Result.** In a growing family with one alternating circuit and only singleton four-edge cuts, a false request after a fixed prefix survives cubic polynomial calculus on the exterior readings even with **any one internal colour** retained. Exactly thirteen pairs of cells permit a cubic refutation. A single option bit on an exterior link suffices at exactly three links. Their positions can be found from the signed input. The original clauses have refutation degree four. Both other readings extend, with a polynomial-time public word construction on this family.

The prefix fixes two links in the base case and four in the larger cases. The distinction matters. The proof gives no example of a false single reading without a prefix on this class.

[Signed tests and exact elimination](../experiments/one_link_or_two_interior_colours_on_a_single_tour.py) · [Formal indicator transfer](../lean/OneColourAtATernaryLink.lean) · [Earlier one-product test](one-ternary-product-or-a-split-at-six-crossing-links.md).

## What counts as one name

Work over $`\mathbb F_3`$ with formal polynomial calculus, allowing reuse after cancellation. Charge multiplication before adding other lines. Scalars have field equations $`x^3=x`$, bits have Boolean equations. In each [normalized square](one-ternary-product-or-a-split-at-six-crossing-links.md#the-interior-square-and-its-replacement) the two input and two output values, after centring, are

```math
(X,Y,Z,T)=(h-p,h+p,h-q,h+q).
```

The projection retains conservation, the connecting affine equations, the requests and $`pq=0`$. Each allowed tuple lifts uniquely. The three comparisons add the following information.

1. Keep any one internal **reading** of a cell. Its affine coordinate together with the boundary determines all four internal readings by the vertex sums. Equivalently retain $`D=q^2-p^2`$ as one variable with its quadratic definition. The four internal slopes require $`(D+1\pm p)^2=(D-1\pm q)^2=1`$. As shown in the earlier test, these squares derive the definition at degree two and $`pq=0`$ at three. Conversely the product, field equations and definition derive all four squares at three.
2. Keep a single **option** on a link of reading $x$, say $`t=1-(x-c)^2`$. Affine reparametrization gives exactly one square name $`z=x^2`$ at the same cap, since the lower terms are affine and the leading coefficient is nonzero. This holds for any of the three choices of $c$. The name comes with a definition, without imposing a value on it.
3. Split at one cell, trying $`p=0`$ and $`q=0`$ in separate proofs. Both must fail for a rejection. No such branching is included in the first two tests.

For the option test put $`u=x-c`$. Multiplying $`t+u^2-1=0`$ by $u$ and using $`u^3=u`$ gives $`ut=0`$. Multiplying the original line by $t$ and cancelling with this lowered equation gives $`t^2=t`$ at three. Conversely, on native indicators $`t,y,z`$ for the chosen, next and previous option, $`u=y-z`$. The total and pair equations give $`t+(y-z)^2=1`$ at two. These calculations are formalized as `recoverOption` and `importOption`. The second test also checks the square gate using $`(x-z)(x+z)=z(z-1)=x(z-1)=0`$ for $`z=x^2`$. The first two imply the definition by addition, and the three follow by the same calculation with $`t=1-z`$.

[Atserias and Ochremiak, version two, Lemma 7](https://arxiv.org/pdf/1711.07320v2#page=21) assumes Boolean evaluations and bounded substitutions with unit coefficients. The signed scalar calculations here require the specific degree bounds. Apply [affine proof substitution](../lean/AffineSubstitutionInPolynomialCalculus.lean) by distributing each multiplication over an affine form. To eliminate linear equations one may successively replace variables by their affine expressions. The difference on each monomial follows from the linear rows times products of one lower degree. Field equations for affine forms follow by Frobenius.

## Two actual trials

Use the [printed construction](../experiments/separating_two_arcs_by_a_centred_ternary_change.py) `neg` with arrival permutation $A$. Output $j$ arrives at position $`A^{-1}(j)`$. Input and output positions $`2i,2i+1`$ belong to cell $i$. Link $`g=A_0`$ reverses sign in centred readings and all other links transmit the same value. Summing the conservation rows forces $`2g=0`$, writing $g$ also for its reading. Hence the two ends of this link may both be set to zero. The signed generator uses shuffles 37 and 38.

The first comparison uses the [thirteen-cell circuit](../experiments/checking_the_actual_prefixes_on_a_single_alternating_tour.py) with 1,170 clauses. Link 23 fixed to one admits 92 covers, including all nine ordered pairs at links 10 and 11. Add link 5 fixed to one. Link 13 now admits zero and two but excludes one. In signed coordinates the excluded triples are $`(-622,321,-10)`$ and $`(-651,480,-592)`$. Cubic projection survives with quotient dimensions 22 through degree three and 20 on the induced filtration through two. Nine of thirteen single interior readings suffice. The two live alternatives are verified on both signs.

The stronger test has eleven cells and 990 clauses. Take

```math
A=(8,11,14,17,20,1,12,15,10,13,18,21,0,3,16,19,4,7,2,5,6,9).
```

Fix links 2 and 16 to one and ask for link 21. Before the prefix there are 215 covers. With the prefix the three successive counts are $`(0,5,5)`$. Here and above these count covers before any free private padding bits. Enumeration chooses an equality per cell, solves the resulting linear equations and takes the union of the point sets. It is used on the two fixed sizes.

| Seed | Prefix | Excluded | Verified alternatives |
|---|---|---|---|
| 37 | $`(394,341)`$ | $`-241`$ | $`-464,381`$ |
| 38 | $`(117,-86)`$ | $500$ | $`23,-461`$ |

The following counts are for the excluded reading zero.

- The projected affine chart has eight free coordinates. The cubic quotient dimensions are 58 through three and 34 through two. Quartic closure refutes. Number the split rows by $`2i`$ for $p_i=0$ and $`2i+1`$ for $q_i=0$. Exactly rows $`0,3,4,5,9,10,14,17,18,19`$ give contradictory cubic children. A split at either cell 2 or cell 9 works.
- All eleven single interior tests survive. The successful pairs are every pair containing 9, and $`(1,5),(2,5),(5,10)`$. Check all 55 using the slope squares and repeat the thirteen successes with just the two gate definitions.
- Exactly links $`12,18,19`$ work in the option test. An additional check allows an arbitrary local quadratic. Discard affine terms by translating the new name, discard $`pq`$ by the old generator, and normalize the first nonzero coefficient in $`(p^2,q^2,hp,hq,h^2)`$ to one. Among the 121 formal directions per cell the success counts in order are $`(0,0,0,1,0,27,1,27,0,27,0)`$. The count is before identifying directions that become equal after the prefix.

For reproducibility the computation uses ordered monomials including the constant. Echelonize by highest degree, multiply every pivot row below the cap by every variable, and include every new lower pivot in that queue. The lower pivots span the whole intersection with the next lower degree, so exhaustion is a certificate of stability under reuse. The program checks link successes by both the factored rows and direct definitions. Direct incidence calculations give quadratic rank 568 in 903 columns here and 1,115 in 1,275 on the first test. Neither derives one. Both slope systems derive one at three. By [the two substitutions](what-it-costs-to-read-a-ternary-slope-on-a-signed-cover.md#both-directions-of-the-ternary-change-of-variables), native and slope refutation degrees are exactly three. The translation of each requested option to its reading costs at most two.

## Growing the distinction with four fixed readings

For $`k\ge2`$ use copies numbered cyclically from zero. In the list $A$ for receiver copy $s$ take the sources of links $`2,16,21`$ from copy $s+1$ instead. All other links stay internal. Only the reversed arrival in copy zero remains negative. For each of 2 and 16 fix the outgoing values in copies zero and one to one. Request the outgoing 21 in copy zero.

The incoming 21 of copy zero equals that request by summing conservation over copy zero after the global cancellation of the reversal. Hence the entire eleven-cell trial is available by linear elimination. For the other direction fix the request to zero. Every other copy can be given a genuine completion with values $`(1,1,0)`$ on those three wires. In the original list choose a point with $`(1,1,2)`$ and apply $`x\mapsto 2-x`$ throughout. This works in a copy with no negative edge, since equality and conservation survive. The fixed wires between copies carry exactly the required values.

Thus any proof on the enlarged false instance restricts back to copy zero. Substitute these constants on every other copy, including any imported product, and identify the incoming and outgoing copies of the three cut wires with their prescribed values. On native incidences the requested unit plus the conflicts fixes every other option on that edge at degree two. Equivalently eliminate all three readings on the cut first. Every substituted row is then a local row or follows by the prescribed constants. This proves the same lower bounds through arbitrary reuse. The upper bounds use just copy zero after the linear equalities. For the native upper bound first pass to scalar readings and slopes at cap three. For projected gates use the same linear equalities before adjoining their definitions.

Consequently of $`\binom{11k}{2}`$ pairs of interior readings exactly the same thirteen work, and of $`22k`$ link positions only those three work. To realize either live request, repeat any of its original five words in every copy. The original reversal carries zero. Removing it in the other copies preserves every reading. The decision on this family reduces to a constant-size core after linear elimination.

### Why the topology persists

In the base tour, forward links occur in order $`0,2,\ldots,20`$ and their returning partners are $`3,5,\ldots,21,1`$. Each pair of steps follows the other arrival at the receiver, then the other departure at the sender. Exactly two shifted edges go forward and one returns, so one lap changes the copy by a unit. There is a single tour for every $k$.

The simple base graph has only trivial cuts of size at most four, verified on the finite list. Removing the three shifted edges leaves an edge connectivity of at least three. Indeed they form a matching, and the original nonsingleton cuts have size at least six. For a cut upstairs let $`m_v`$ count its chosen copies over each base vertex. Each base edge $`uv`$ charges at least $`|m_u-m_v|`$ crossing edges. Summing these differences counts the base cuts of the successive nonconstant level sets. Within budget four either all counts agree or there is a single exceptional vertex differing by one.

In the equal case, distinct subsets of copy indices of equal size differ in at least two places. Connectivity three on the unshifted edges forces the same subset everywhere. A nonempty proper subset differs from its cyclic successor in at least two places, so the three shifted edges cost at least six. In the exceptional case the entire budget has been used by the level set. Away from the exceptional vertex the unshifted graph is connected, since two components after deleting one vertex would need six edges into a vertex of degree at most four. The common subset there agrees with its successor on a shifted edge avoiding the exceptional vertex. It is empty or full, leaving only a singleton cut. Six-edge cuts around copies are still visible.

## From the printed input

With $`n=11k`$ cells the normalized graph has $`4n`$ cubic vertices, $`6n`$ edges, $`18n`$ option bits, $`12n`$ pure totals and $`6n`$ edge totals. The signed file has $`54n`$ names and $`90n`$ clauses. Each requested unit including the trial can instead use two fresh names and four clauses, whose violation sum is the unit. The [fourth-degree entrance](what-it-costs-to-read-a-ternary-slope-on-a-signed-cover.md#the-fourth-degree-suffices-on-every-table) supplies all totals. The [exterior-cube lower bound](before-counting-a-signed-colour-once.md#what-cap-three-misses-on-the-existing-signs) still applies. Fixed links form a matching on the expanded cubic vertices, so no pure row loses more than one option to these fixings. Emptying one more untouched edge leaves at least one available option in every such row. The same alternating cube separates each omitted violation while killing all degree-two parents. The check uses all 252 and 300 cubes on the two respective negative base files for each signing. Thus the raw degree is exactly four with units or their four-clause realizations.

The reader starts with the signed file and the signed literals. Use [square recovery](when-two-square-partitions-give-different-ternary-choices.md), then remove links constant under affine elimination to locate eleven-cell components. The anchored component stays connected by the edge bound above, even after removing the reversed link. In fact the remaining edges are on cycles, so none is newly constant. On each such component scan the link squares at cap three, keeping their joint affine coordinates with the boundary products. A refutation already follows if any such subset of the rows is inconsistent. The program keeps a basis of the columns of their linear part so that it preserves exactly the affine image, including the link being squared.

For the live alternatives the program uses the known family but receives no ordering. Try the two repeated line patterns from base solutions around the recovered circuit in both directions and all rotations. Require the pairing of visits at each cell to agree, solve the resulting affine equations on the actual chart and lift the result through the local tables. The generating alignment is among these trials. In the expanded graph an external edge connects distinct cells and no two external edges join the same pair of cells. A four-cycle leaving a cell would have to alternate internal and external edges and would require such a parallel pair. Consequently the recovered square partition is the original one. Normalization preserves the two equality alternatives up to permutation, since the two maximal affine planes in the local relation are intrinsic. Check every old clause and every padded request. Failure to find a word gives no negative certificate. There are linearly many alignments and bounded local closure dimensions, with polynomial linear algebra and parsing under the stated promise.

Both signs passed at 990, 1,980, 2,970, 3,960 and 10,890 clauses before padding. The first successful link took between two and thirteen trials. A signed archive reproduced all checks. Lean 4.19 at trust zero checked both indicator lemmas using `propext`, `Classical.choice` and `Quot.sound` with mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The finite ranks are Python calculations and the lift is a mathematical proof. This separates presentations at a fixed proof degree, without a lower bound on general witness search.
