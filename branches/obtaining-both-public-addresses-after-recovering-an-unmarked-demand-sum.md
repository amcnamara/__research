# Both public addresses after recovering an unmarked demand sum

**The shuffled source clauses alone suffice on the two fixed charge printers.** In polynomial time one can construct the first satisfying assignment, count all assignments and retrieve the assignment at any specified rank. For either public forcing sign, different source witnesses give different ordered pairs under the canonical half-chain split. This counts one specified family of passing pairs. The number of all passing pairs could be larger.

## Input and comparison

Take the [two tori](../experiments/shared_demand_sites_in_two_cubic_charge_graphs.py) with thirteen sites or the free fourteen-site variant, or the [growing injection printer](../experiments/two_injections_for_growing_cubic_charge_demands.py) with $`k>0`$ a multiple of fifteen and $n=2k+13$ sites. Use $k=0$ in the first two cases. Either offset $`\kappa`$ is allowed. Optionally force the **copy** of the source marker by one extra clause with two false pads. Permit a permutation of variable names, an arbitrary independent complementation at each name, and permutations of rows and of literals. Input consists of the resulting signed triples only.

The [old projection](one-bounded-integer-from-the-numbered-cubic-syndrome.md#what-the-input-determines) at `8fa4a090` decides a marked question even from a numbered syndrome. Its [assignment check](../experiments/check_the_same_integer_on_two_numbered_charge_graphs.py) uses the forest, renaming, mark and proposed sites. The [two literal eliminations](one-numbered-demand-support-in-two-independent-eliminations.md#recovering-the-two-rows) at `c0ed6528` recover the fields on thirteen and fourteen sites. We grant those computations. Here the input is a public formula. The extra tasks are to find the controls under arbitrary sign changes, separate and pay for every token, choose the actual sites and complete the full public pair.

## Acquisition

[Unmarked](../experiments/a_first_public_pair_by_completing_an_unmarked_demand_sum.py) at `1d012bbc` first recovers the three pads by their seven distinct forbidden corners. Orient their surviving values to zero. Set aside rows containing any pad. Among the remaining **distinct** clauses, count each signed pair.

* Across two incident field groups each pair of negative indicators occurs with $q-1$ forbidden third letters, where $q$ is three or five. No other signed pair repeats. For the shift from input $i$ to output $i$ or $i-1$ the signs of the control differ, and each fixed control sign uses a permutation between those alphabets. Local positive and prefix triples each use a new pair. The torus is simple. Thus every indicator is found, including each shifted copy, and its repeated literal fixes the negative orientation.
* In the remaining unpadded triples, two already positive group entries with an unknown third literal occur only at an OR gate of the five-letter group. Orient that third literal negative. Three passes suffice. Restrict the input to the pad definition and the clauses touching the recovered indicators or their prefixes. The token rows cannot enter the Latin tables.
* Run the old `reader`. Equal negative-neighbor sets identify the groups. Indeed a group belongs to one or two endpoint equations and has two or four neighboring groups respectively. Two groups in the same equation distinguish themselves by adjacency. Two different single endpoints cannot have two other edges in common. For two disjoint pairs of endpoints to have the same four other edges all four would have to run between the pairs. Together with the two original edges this would be a four-vertex cubic component, impossible here. Splitting an edge into shifted and unshifted groups can only remove such coincidences.

Swapping one fixed coordinate of a field table while holding another fixed induces a nonzero translation on the remaining alphabet. This orders each alphabet up to an affine change. The old finite checks verify the one-hot extensions and fit all ternary relations including the shift to field equations. Eliminate alphabet columns first. Each shift has a unit output coefficient, so substituting these variables leaves the connected incidence matrix with one demand per source. A spanning tree has rank $`|V|-1`$ over either prime by leaf removal. Summing rows gives its only dependence. Consequently the residual is one row per prime with support the same $n+2$ control variables, and the free alphabet count per field is $`f=|E|-|V|+1`$.

Divide both residuals by their coefficient at the same least control. For raw bits $`x_i`$ each resulting coefficient is $`(-1)^{r_i}`$ with the same reversal $`r_i`$ in both fields. Writing $`c_q`$ for the divided constant, the two tests now read

```math
             t_i=x_i\oplus r_i,\qquad
             \sum_i t_i \equiv \sum_i r_i-c_q \pmod q .
```

This convention may complement **all** intended controls. It has no effect on feasibility. Among padded rows with one control and one further nonpad name, the only control with exactly two opposite implications is the marker tied to its copy. Each site has zero or $2k$ token links instead. Every link uses a separate leaf. Propagate from the pads outside the field tables. The unique fixed control other than the possible marker is the offset. The other $n$ controls are the sites.

## Tokens and the exact fiber

Delete the pads, field names, controls and marker copy from the set of variables. Join private names in each all-private triple. Also join private pairs seen in at least two distinct signed combinations in rows with exactly two private names. The prefix triples of one token connect its first $n-1$ leaves and all $n-2$ prefixes. The remaining leaf joins through its exclusive choice with the final prefix. Distinct tokens meet only in a single excluded corner for each conflicting pair. Thus each nonsingleton component is exactly one token. Isolated names are the $u$ free dummy bits, each in a clause already satisfied by a pad.

For a wire with literals $(d,l)$ after removing the false pad, the event that the leaf literal $l$ is false selects the site and requires that $d$ be true. Hence the token's side in normalized coordinates is $`[d>0]\oplus r_{|d|}`$. Each component has the same side on every site and offers all $n$ sites. There are $k$ components on each side. Choosing one leaf per token forces the prefixes uniquely. Same-side tokens must choose distinct sites. Opposite sides already need opposite site values. This step uses the complete exclusions of the printer in addition to the connectivity of its private graph.

Try the raw marker bit $b$ if consistent with the copy and the normalized weight $w$ from $k$ through $n-k$. Retain the pair if adding the normalized marker and offset passes both field tests. For each such sector the exact number of assignments is

```math
       \binom{n}{w}(w)_k(n-w)_k\, 2^u 15^f ,
       \qquad (a)_k=a(a-1)\cdots(a-k+1).
```

Choose the subset by its lexicographic rank. In a fixed component order choose unused leaves on each side by successive digits in the available set sizes. Assign the free alphabet columns by base-three and base-five digits, solving the stored pivot rows in increasing order of their leading group. Take the remaining binary digits on the dummies. Propagate the unique prefixes and copy, undo all flips, and check every signed input row. Each choice was necessary in the corresponding projection. This proves bijection and gives `lift` for one sector or `unrank` for the full list. No sampling or conditioning is required to get rank zero.

As a check in the original orientation, $`b+\kappa+w`$ must vanish modulo fifteen. At thirteen the only choices of $(b,w)$ are $(0,0)$ for offset zero and $(1,13)$ for offset one. At fourteen add $(1,14)$ and $(0,14)$ respectively. For positive $k$ the interval has fourteen possible weights and only $`b=\kappa`$ works, at $`w=k+13\kappa`$. Its subset and injection factor is $`n!/13!`$ on either signing. A forced opposite copy therefore yields zero words on the thirteen-site and growing inputs while the fourteen-site control survives.

This is combinatorial unranking, followed by triangular back substitution over the prime fields. All loops through the tables have polynomial cost in the explicit formula. The alphabet tests have at most eight local Boolean variables, elimination is cubic in the total number of columns and rows, and the count fits in one more bit than the number of variables. All ranks in the tests have that bound too. There is no search through permutations. On inconsistent promised instances the empty list terminates on the same clock. Outside the promise `public` may decline and its checked positive words still suffice for the next step. We use no completeness or count guarantee there.

## The two verifier calls and the first rows

For each public forcing sign, `addresses` calls the [fixed row encoder](../experiments/compressed_public_address_on_a_verified_sat_assignment.py) on the recovered word with its original names and clause order. The appended forced input is a fresh variable, distinct from the marker that was tied to the copy. Use the zero pigeon subsystem and the canonical split auxiliary and clause records. For every dense chain use its exact bit, putting ones in the first half only when the bit is one. The first address is the syndrome of that half. Its lead and middle stitch pairs both equal $(a,b)$ if the orbit's three bits are $`(a,b,a\oplus b)`$. Add the public shift to get the mate. The two addresses are on the **same** print.

Apply the [incident verifier twice](verifying-a-public-pair-without-a-supplied-lift.md#which-verifier-to-run) with no word supplied. By the [exact-support split](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance), for $`B=Q^{80}`$ dense bits and chain length $K=B^2$ both costs in half-chain units are at most $`649B/2^{20}`$, strictly below the incident threshold. The physical weights are bounded by $`649KB/2^{21}+D`$ including the overhead, less than $(KB+8D)/8$. The two statuses are verified. Full explicit generation and the public verifier's clock are polynomial in the formula size since $Q$ is linear up to rounding in the label length and the exponents are fixed. This is a very large polynomial. The small invocation below separately exercises the two actual calls.

There is also a converse on the generated family. Let $P$ be the selector polynomial in coefficient order. Its constant coefficient is the zero indicator of the first guard, hence one. For each field element $z$, use the line starting at nineteen copies of $(0,1)$ followed by $z$, with direction zero and hash zero. The first nineteen tests are true, so the field value before the last binary mask is $P(z)$. Each nonzero mask belongs to one orbit of the rotation $R$ on two-bit blocks with $R^2=I+R$. From the two lead bits at the orbit minimum recover the third bit by XOR. In particular the coordinate masks recover $P(z)$. Degree below $Q$ now determines all coefficients and therefore every source bit. The [Lean check](../lean/PublicPairLeads.lean) at `8fc04b4e` proves the implication from orbit coverage, separation and the cyclic identity to equality of the polynomials. Lean 4.19 at trust zero reports `propext`, `Classical.choice` and `Quot.sound`. The encoder hypotheses and the counting argument are separate. To reproduce, run `lean --trust=0 -DwarningAsError=true PublicPairLeads.lean` in the Mathlib environment at `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

## Signed controls

Run [the checker](../experiments/check_complete_ranked_public_words_from_shuffled_demand_clauses.py) at `647cbbbf` with Python 3 and arguments `small`, `negative`, `large`, `physical`, `prior` and `propagation` in separate processes. Seed 1322 permutes all names, flips independent signs, and shuffles rows and literal positions. Only the final scorer sees the generator objects. It reconstructs the actual token choices, checks conservation at every vertex on both graphs and compares every helper, alphabet and free bit to a fresh completion.

| Sites | Variables | Clauses | Flipped | Recovered marker | $f$ | $u$ | Bits in the count |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 13 | 3964 | 33151 | 1980 | 789 | 101 | 480 | 875 |
| 14 | 3976 | 33195 | 1988 | 1504 | 101 | 480 | 876 or 879 |
| 43 | 15100 | 122315 | 7571 | 14353 | 325 | 1344 | 2757 |
| 73 | 41532 | 378649 | 20745 | 10807 | 901 | 2288 | 6127 |

Both offsets were tested through 43 sites, offset zero at 73. The small controls exercised all nineteen choices of sites and markers across both signs and sizes. At 43 the recovered weights were 28 and 15, the complements of the generator weights. Both large runs checked first, last, interior and invalid ranks. With offset one, forcing the copy to zero gave zero counts at 13 and 43 and a checked fourteen-site word of weight fourteen.

On the identical offset-one positives through 43, the old [integral affine step](../experiments/local_prime_equations_for_a_first_public_prism_pair.py) over two or three fixed only four bits. It left 32654, 32698 and 120954 rows respectively. The [frequency-first propagation](../experiments/check_interleaved_public_pivots_and_the_ternary_charge.py) encountered a contradiction after greedy choices in all three runs. These are comparisons at one ordering. The charging test was already available to a reader with the source decomposition.

For 43 sites, each full print has 1955658671 labels and $`Q=2^{38}`$. The following values of $P(2)$ were reconstructed from the actual lead coordinates. Each row of the table also checked a varying line with hash seven and a nonzero orbit at both ranks.

| Offset | Public sign | First | Last |
|---:|---:|---:|---:|
| 0 | 0 | 228908925700 | 95395917088 |
| 0 | 1 | 47382210985 | 173714442125 |
| 1 | 0 | 185560958047 | 106064141711 |
| 1 | 1 | 92080811762 | 167332837154 |

The full pairs use the preceding proof. The [shortened hub test](../experiments/check_odd_prefixes_before_generating_a_public_pair.py) projected the two recovered raw marker values to its allowed triples and ran the original two decoders on each sign and value. All eight statuses were verified on 3144952 rows per call, with limit 393119. The two first weights were 327680 and 270336. Their mates had weights 371202 and 306240 on one layout and 371200 and 306242 on the other. This last check concerns the projection only. The general problem of finding a first verified pair for every satisfiable public source remains open.
