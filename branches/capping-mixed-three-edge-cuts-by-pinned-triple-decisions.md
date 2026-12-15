# Capping mixed three-edge cuts by pinned triple decisions

December 15, 2026. Family 947. Synthesis for [the coherent false pin](a-false-colour-with-signed-and-nonnegative-pair-weights.md). Grant the source examples and the cubic calculation there. This extends [the fixed replacement test](which-prescribed-girth-covers-survive-in-the-signed-print.md) to nested cuts of unknown sizes.

## Result and boundary

In a cubic three-dimensional matching instance each option is a triple with one element of each of three shores. Every element occurs three times. Choose triples covering each element once. Permit arbitrary prescribed truth values on the choices. Assume the incidence graph is simple and three-edge-connected. Call a three-edge cut trivial when one side is a single vertex.

Finding a cover or reporting infeasibility reduces deterministically in polynomial time to **decision with pins on ordinary instances having only trivial three-edge cuts**. One can keep the maximum query size linear in the largest capped piece. This remains true when the cut at one end tests equality and a later cut tests exactly one. Here the pins on new names really matter. Even arbitrary positive exact-one rows on three distinct variables per row compile into this residual class with fixed zeros, a constant expansion and one extension per assignment on the used variables.

Use [Nadara, Radecki, Smulewicz and Sokołowski, ESA 2021, Theorem 12 and Lemma 17](https://drops.dagstuhl.de/storage/00lipics/lipics-vol204-esa2021/LIPIcs.ESA.2021.71/LIPIcs.ESA.2021.71.pdf#page=11) for the cut tree and its construction given the list of cuts. Our implementation instead repeats a polynomial [fundamental cycle calculation](recovering-three-edge-attachments-of-numbered-prism-matchings.md). The issue beyond finding cuts is what to ask of the two capped pieces. The [edge-colouring cap](three-edge-cuts-and-girth-five-in-pinned-cubic-completions.md) alone does not prescribe the exact-one equations.

## Which edge values cross a cut?

Give each incidence edge the colour of its element. On the triple side a vertex of type $E$ sees all three colours and equates the bits on its incident edges. On the element side a vertex of type $S$ sees a single colour and requires exactly one incident bit. Keep the graph cubic and bipartite but allow either type on **either** side after capping. Pins live on named edges.

Take a cut of size three, and work on one side $U$. In the bipartition put signs $+1$ and $-1$ on the vertices. Summing signed degrees in $U$ cancels all internal edges. The sum of three signs on the boundary must be divisible by three, hence they agree. Orient the bipartition so those signs are positive. For colour $c$ let $`m_c`$ count outgoing edges and $`n_c`$ count outgoing ones. Let $a$ sum the signs on the equality vertices in $U$, $e$ sum those signs times their common local bits, and $`b_c`$ sum the signs on exact-one vertices of colour $c$ in $U$. Counting again by colour gives

```math
m_c=a+3b_c,\qquad n_c=e+b_c,\qquad
\sum_c m_c=3,\qquad 0\le n_c\le m_c .
```

The three counts agree modulo three. If all are one, all three $`b_c`$ agree, hence the bits agree. Otherwise one count is three, the other two zero. The active colour's signed count exceeds the others by one, hence exactly one active edge carries a one. [ThreePortColourBalance.states](../lean/ThreePortColourBalance.lean) verifies this arithmetic from the displayed hypotheses. It assumes the graph counting step. Running `cd lean && ~/.elan/bin/lean -t 0 ThreePortColourBalance.lean` under Lean 4.19.0 reports `propext`, `Classical.choice` and `Quot.sound`.

Cap a side by a vertex representing the omitted shore of the cut, keeping all three edge identities. Use type $E$ in the distinct-colour case and type $S$ in the monochromatic case. The endpoints lie on one bipartition class, so this preserves bipartiteness. Neither type depends on the class occupied by the new vertex. The two sides glue exactly when they agree on the three labelled edge values. A nontrivial minimum cut has disjoint edges, since moving any endpoint incident to two would give a smaller nonempty cut. Both sides are connected by minimality, and a smaller cut after capping would lift by expanding the cap. Thus the new graphs remain simple and three-edge-connected.

For an implementation, columns of the fundamental cycle matrix are nonzero and distinct precisely when a connected graph has no cuts of size one or two. Three columns sum to zero exactly for a three-edge cut under that hypothesis. Peel a smallest nontrivial side globally. Its capped graph has only trivial cuts, as any nontrivial smaller split there has a side avoiding the new cap, which would have been a smaller nontrivial side in the parent. Try the at most three legal patterns in this piece, testing all inherited pins and saving one complete assignment for each feasible pattern.

The feasible sublist passes to the remaining piece by pins alone. Stop on an empty list. Among two equal patterns one bit suffices to select either. Among three singleton patterns set exactly the forbidden positions to zero. These instructions preserve every surviving choice. Repeat and then lift in reverse, consulting the saved table by original edge identities. Every split preserves the sum of the vertex counts minus two per piece, and each final piece has at least four vertices. Thus total capped size is linear.

## Compiling a mixed piece back to ordinary incidence

When the types already agree with a bipartition and give distinct triples, send that piece directly. Otherwise identify all edge names required equal. Reject conflicting pins. At a repeated-variable exact-one row, three equal names are impossible, and a double name must be zero with the remaining name one. Record these pins and remove such rows. Set isolated names to their prescribed value or arbitrarily if free. This last step is for search, with two possibilities per free isolate if counting. If no rows remain, we are done.

Here is the [prism compilation](../experiments/pinned_one_in_three_on_an_irreducible_cubic_prism.py) of the remaining $m$ positive rows. Let $`h=3m`$ count occurrences, $`N=2h`$. Give each occurrence $i$ three copies $`X_{c,i}`$, indexed by colours modulo three. Make a copy of each old row in each colour with that colour's copies. Add variables $`Y_j,Z_j`$ for indices modulo $N$, pin every $`Z_j`$ to zero, and transfer each old pin to the colour-zero copy at the first occurrence. In colour $k$ create one additional row per $j$ with entries

```math
Y_j,\quad Z_{j+s_k},\quad \text{one copy of an old occurrence},
\qquad (s_0,s_1,s_2)=(0,1,-1).
```

Group the occurrences of each old name into an interval of length $d$ starting at $b$ in the first half of the index set. If occurrence $i$ is at offset $r$, put $`X_{c,i}`$ in the following two new rows, shown as colour and index.

```math
(c+1,\ b+r),\qquad
(c+2,\ h+b+((r+[c=0])\bmod d)).
```

Each row fills once and every new variable now appears once in each colour. Within an interval, the identity and cyclic shift between the two halves connect all the $Y$ names of one old variable through its $X$ copies. The pinned zeros imply that the $Y$ values are the complement of that variable. This gives exactly one extension per old solution, with $`7h=21m`$ triples and $`7m`$ elements per shore. No pair occurs twice. The indices of the two $Y$ neighbours of a given $X$ have cyclic distance at least $`h-d+1\ge 2m+1`$, so even after shifts the two $Z$ names differ. Projecting on colours zero and one gives a connected graph since their $Y,Z$ edges form a single cycle and every $X$ touches at least one such edge subdivision.

Suppress the fresh rows temporarily, keeping only their $Y,Z$ endpoints. The resulting cubic graph is a prism on two cycles of even length $N$. The shifts by one trace the two cycles, alternating $Y$ and $Z$, and the zero shifts give rungs. A cut splitting both rails costs at least four. Separating entire rails costs $N$. Splitting just one rail costs at least two rail edges plus the number of mismatched rungs, so cost at most three isolates one vertex.

Restore each prism edge as a subdivided path. Outside these paths, each copied old row forms a star with three $X$ leaves, attached to six distinct subdivision vertices. If a cut of size at most three splits the prism vertices, the singleton case consumes all three cut edges on its incident paths. No other subdivision can lie on that singleton side, and no star can join it as all six attachments would have to follow it. Thus even in the full graph only the singleton can be there. If all prism vertices are on one side, the other side induces a forest of stars with subdivision leaves. A nonempty such set $W$ with $t$ components has boundary size $`|W|+2t`$ by cubicity. This too permits only a singleton. This argument counts edges **before** eliminating the zeros.

For a pinned decision oracle ask first for feasibility and then for each unassigned triple whether it can be chosen under earlier answers. Retain the triple and all incidence rows even when forcing zero. Each positive step preserves a completion and a negative answer forces the other bit. Read the resulting assignment, undo the identifications and verify all edges. With $n$ original vertices this uses $`O(n)`$ calls and at most $`O(n^2\log n)`$ bits of total query printing in the usual numbered representation. Each piece contributes at most three searches of linear local size. This argument supplies no polynomial bound for the decision procedure itself.

## Checking the coherent false pin

For [the 117 options on 39 elements per shore](../experiments/signed_and_rational_pairs_on_the_same_false_triple.py) the native false request is index one. Use the exact same incidence scopes as positive rows. The prism has 2,457 options, 702 fixed zeros and the requested one. [Direct integer checks](../experiments/carrying_the_coherent_false_pin_through_the_prism.py) find no nontrivial three-edge cut. They transport the common nonnegative table of mass 65,529, its supported signed integral mate of mass one, and the 111 compatible conditional integer vectors.

Indeed replace names by the corresponding literals or zero on both axes of each homogeneous pair table. A complement is the sum of the other two choices in any one incident exact-one row. Thus every new entry is a sum of old entries, preserving nonnegativity and forcing a zero in the signed mate wherever the first table vanishes. Diagonals, row sums and exclusions follow by the same substitution. For a positive new conditioning event choose one positive summand. Its old conditional vector, extended by literals and zeros, works for the new event. A forbidden entry stays zero even on that summand, and a full entry stays full by applying the same argument to its complement. This also covers negative literals in the extension. There are 227 positive literal types and 1,695 positive option positions.

Binary polynomial calculus on the native rows still has minimum refutation degree three under the pin. Pulling a proof back by this affine literal map uses only old equations and Boolean reductions through degree two for every new axiom. Conversely use the zero pins and row sums to derive all copy equalities linearly, then replace both factors of an exclusion using multiples of these equalities through degree two. This transfers the old proof at its original degree. The lower and upper bounds on the source are those of [the degree calculation](a-false-colour-with-signed-and-nonnegative-pair-weights.md#the-degree-statement-and-its-limits). This concerns the native exact-one system. Dropping the pinned zero names immediately exposes binary rows and recovers the old system by substitution.

## Signed trials with different nested sides

[The nested test](../experiments/checking_nested_three_port_choices_on_the_original_signs.py) starts separately from the 117 and 144 option lists. Replace the first element on the third shore by three elements, one for each old incident option, in original list order. Add six choices numbered locally from zero. The first two new partitions are

```math
\{\{0,1,2\},\{3,4,5\}\},
\qquad \{\{0,3,4\},\{1,2,5\}\}.
```

Attach pairs $`(0,1),(2,3),(4,5)`$ to the three new elements respectively. The possible selected internal pairs are $`(0,5),(1,3),(1,4),(2,4)`$, requiring external option $`1,2,1,0`$ respectively. Replace internal choice zero by [the 49-name girth-eight instance](../experiments/testing_unique_matching_extensions_at_girth_eight_and_ten.py). Replace its last new third-shore element by another six choices as above. The three successive graphs have one, two and three nontrivial three-edge cuts respectively. The equality cap of the middle piece is at the end where a bipartition alone would prescribe an element.

After shuffling and complementing with seeds 37 and 38, [the compact source](../experiments/rainbow_matchings_in_the_compact_sat_source.py) initially declines all four prints because its two-shore projection is disconnected. Allowing each component its own bipartite orientation preserves every actual exact-one scope. The option is local to the new caller. [The public solver](../experiments/passing_three_port_choices_through_mixed_cubic_cuts.py) accepts pins on signed rare literals. It sees neither the replacement indices nor a specified copy size. The two originals give 885 and 1,020 clauses. Forcing either of the first two replacement ports in the middle piece fails. On the first such request it peels sides of orders 13, 97 and 13, with three, one and one feasible patterns left. This passes the false old option to the 117 or 144 option root. Setting that port to zero and selecting internal choice one instead forces old option two and gives a verified word. Explicitly pinning the three old options in separate calls gives success, failure, success. Testing the successful word against four fresh clauses forcing the wrong bit loses exactly one clause.

The default executable uses the [cubic reader](which-colour-survives-the-cubic-equations-on-a-signed-choice.md) on the ordinary root and direct search on at most 62 remaining names in each mixed piece. A failed promise raises an exception. Negative answers here require actual empty tables or the complete root calculation. The decision interface was exercised separately on a nine-option Latin square with one expanded element. Three search calls made 592 decision calls of size 168 and 16 of size nine. All 729 ternary pin patterns on six positions agree with direct search. The compiler alone also passed 999 pin patterns on small row sets.

From a clean archive of `e7bb5de03` run the compilation, coherent transfer and signed tests with Python 3.14, adding `experiments` to `PYTHONPATH` and using the dependencies of the parent cases. The two 885-clause signs also passed the original verification probes. The shortened 3,144,952 calls gave 270,336 with 306,240 and 306,242 respectively, and the heavy case declined. Odd parity and the 2,048-assignment control passed. The reduction addresses decision and one witness. Counting through arbitrary cuts or proving an unconditional polynomial bound for irreducible roots is outside this result.
