# Which three-arc sums disappear when the two negative heads are rejoined?

[Two changes](../experiments/testing_the_sum_of_three_rejoined_ternary_arcs.py) · [Cycle reader](../experiments/reading_a_ternary_sum_along_a_cycle_of_short_and_long_links.py) · [Finite census](../experiments/counting_unseen_arc_sums_on_simple_alternating_tours.cpp) · [Signed checks](../experiments/comparing_three_arc_sums_to_actual_crossed_choices.py) · [Lean](../lean/TwoStepsOnATernaryCycle.lean)

On eight cells, the first-visit sweep can separate every pair of arcs while missing four attainable sums of three arcs. This changes a single requested literal in the actual two-reversal problem. Rotating the tour and changing up to two first tests suffices for every such request on simple single tours through thirteen cells, by finite computation. On the cycle with steps one and two there is an exact linear-time test at every length. Both claims concern one linear request. General signed formulas and larger arbitrary tours remain open.

## Why three entries matter

Use the [public reader](../experiments/reading_a_ternary_arc_when_two_negative_links_cancel.py) at `c0d308003` for the frame changes, acquisition and original word. On the [centred square chart](one-ternary-equation-per-square-in-a-signed-cover.md), readings are in $`\mathbb F_3`$. Incoming and outgoing sums agree at each cell. Either the incoming readings coincide or the outgoing ones do, possibly both. In a frame with two negative arcs $`g,h`$ the sum of all conservation equations forces $`X_g+X_h=0`$ on their tail readings. Rejoin positively by swapping the two heads. With that equation imposed, the two head readings are unchanged.

For any positive solution $x$, translate all entries by $`t=x_g+x_h`$. This makes the sum at the two tails zero, and it makes the reading at the requested arc $e$ equal to

```math
L(x)=x_e+x_g+x_h.
```

Translation preserves the two local rules. Conversely every solution with the tail sum zero already gives this formula. All-zero readings work for target zero. For either nonzero target, scale a word with nonzero $L$ to the requested value. The argument allows $e$ to coincide with either marked arc. In particular, a span of actual words suffices for deciding this test. If $L$ is nonzero on the span, choose *one generator* on which it is nonzero. Arbitrary sums of the generators can violate both local equalities at one cell.

[Traldi, Theorem 5](https://arxiv.org/pdf/1607.04233#page=5) concerns real cycle spaces of touch-graphs given circuit partitions. [The signed group-connectivity theorem, Theorem 2](https://arxiv.org/pdf/2306.04151#page=2) assumes among other things a group of order at least six, excluding seven. Neither supplies a ternary generating family satisfying the extra equality. Grant the [first-visit calculation](when-a-chord-minor-loses-the-requested-ternary-reading.md) and the separate [active-interval test](one-sign-per-active-interval-of-a-ternary-tour.md).

Pair incoming ends with each other and outgoing ends with each other. When they trace one tour, start with preceding arc value zero by translation and alternate signs on successive arc values. Conservation says the two increments at a cell cancel. With preceding signed prefix $y$, at the first visit to cell $i$ choose increment $`d_i=y+z_i`$. The sum of the old and new signed prefixes is $`z_i`$, so zero gives equality of the actual two readings. On return subtract $`d_i`$. If $`z_i\ne0`$, require the prefix just before returning to be $`-d_i`$ for the second equality. For every initial arc and direction, try one or two nonzero $`z_i`$, normalizing the first to one and trying either sign on the second. These are the impulses counted below. The reader forms all arc responses as linear forms once per start and checks the relevant return tests and the requested sum on each candidate.

## The crossed inputs

A list gives the two incoming arc names per cell. Cell $i$ sends $`2i,2i+1`$. The lists below are the positive rejoinings in the [earlier comparison](../experiments/checking_the_actual_prefixes_on_a_single_alternating_tour.py).

```text
SMALL  12 15 10 13 14 1 2 5 0 3 6 9 4 7 8 11
B      20 23 22 1 12 15 2 5 4 7 18 21 8 11 10 13 0 3 14 17 16 19 6 9
```

With arc zero fixed at zero for counting, the 28 nonzero one-impulse words on `SMALL` have rank seven and separate every pair. Their common invisible triples are exactly

```math
(0,1,14),\quad (0,4,5),\quad (8,11,12),\quad (12,14,15).
```

Enumerating all conserved choices gives 33 words of rank eight. Each of these four sums has distribution $`31,1,1`$ at $`0,1,2`$. On `B` the 60 nonzero one-impulse words have rank nine and miss twenty sums. The 483 actual words have rank twelve and miss none. Two impulses recover all twenty-four missing tests across the two drawings.

For the signed experiment interchange the selected heads, negate their arcs, and print and scramble the entire input with seeds 37 and 38. Enumerating all vertex switches modulo common reversal gives minimum frustration two on both simple crossed graphs, with minimum nontrivial cut six. The reader was given only the clauses and requested literal.

| Positive list | $`(e,g,h)`$ | Clauses | Literals | Minimum pairs | Words with sum one by $`x_g-x_h=0,1,2`$ |
| --- | --- | ---: | --- | ---: | --- |
| `SMALL` | $`(0,1,14)`$ | 720 | $`80,-120`$ | 2 | 0, 0, 1 |
| `B` | $`(3,0,14)`$ | 1,080 | $`-212,-548`$ | 1 | 6, 12, 59 |

On `SMALL` the displayed pair shares a head. In that frame the nonzero hit needs distinct tails. Switching that head gives the other pair, arcs four and five, and the same instance admits a hit with both of these readings zero. The need for different tails depends on the frame. The one-impulse search fails across **both** pairs. On `B` the crossing uses four distinct endpoints. The request at arc three shares its positive head with arc zero. On all four prints the default solver at `c0d308003` and the one-impulse callback decline. The two-impulse callback produces original words satisfying every clause and the request. These are new crossings, distinct from the older 720-clause single negative and the three simultaneously fixed readings on the earlier positive tour.

## Short and long links

Suppose the rejoined cells are indexed cyclically, $`n\ge5`$, with arc $`a_i`$ to $`i+1`$ and $`b_i`$ to $`i+2`$. Identify an arc with its reading. This family is recognizable from the oriented pairs alone. Of the two heads reached from any cell, only the successor has an arc to the other. Read off the successor, check that it gives one spanning cycle, and check both outgoing arcs. Reversing the entire orientation just reverses the indexing. Alternating between outgoing and incoming pairs traces one tour, with successive outgoing visits at $i$ and $`i+1`$ separated by the incoming visit at $`i+2`$.

The underlying simple graph has only trivial cuts of size four and no smaller cut. For a set with at least two cells on either side, a boundary of two short links means a run of length at least two on each side, hence four more long links. Four short links force at least two long links, since otherwise membership would have period two and a proper such cut would use every short link. Short boundaries are even. Thus switching either of the two negatives cannot reduce the frustration below two when both negatives leave the same cell. Crossing their heads retains the underlying graph in this case.

Conservation is exactly constancy of

```math
T=a_i+b_i+b_{i-1}.
```

Indeed, subtract the previous such row. Conversely choose any $T$ and any $b$, and put $`a_i=T-b_i-b_{i-1}`$. For the two equalities at cell $`j+1`$ one now needs

```math
b_j-b_{j-1}=T\quad\text{or}\quad b_j-b_{j+1}=T.
```

When $`T\ne0`$, point each position to a neighbour whose value is smaller by $T$ in the field. The same edge cannot be chosen in both directions. Every position points somewhere, so the entire cycle must be directed consistently. The resulting ramp closes precisely if $`3\mid n`$, and either ramp works then. [The Lean check](../lean/TwoStepsOnATernaryCycle.lean) verifies the local identities, the propagation and the periodicity obstruction.

When $`T=0`$, each value must agree with a neighbour. This allows exponentially many choices. For example, take arbitrary constant pairs with one block enlarged to three if the length is odd. In particular the indicators of runs of length two and three work. Subtracting two such vectors with the same right endpoint gives a unit vector, so these indicators span all $b$. For a linear test on the arcs,

```math
\sum_i(\alpha_i a_i+\beta_i b_i)
= T\sum_i\alpha_i + \sum_i(\beta_i-\alpha_i-\alpha_{i+1})b_i.
```

Any nonzero coefficient in the last sum gives one of two interval indicators on which the test succeeds. If all coefficients there vanish, check the coefficient of $T$ and whether the length is divisible by three. This is a linear scan after recognition. Relative to the conserved space the span of actual solutions loses exactly one dimension when $`3\nmid n`$, and none otherwise.

For a test with coefficient one on three distinct arcs the only way the last sum vanishes identically is the triple $`\{a_i,b_i,b_{i-1}\}`$. Adjacent selected short links would demand coefficient two on a long link. Nonadjacent short links each demand two disjoint long links, so exactly one short link is selected. Thus each such triple has a nonzero answer precisely at lengths divisible by three. All other triples allow either nonzero answer. The linear formula covers multiplicities as well.

For the actual crossed experiment use arc names $`a_i=2i`$, $`b_i=2i+1`$, cross zero and one, and ask on $`2n-1`$. In these names the request is `K[18*n-8]`. Swapping the two heads back tests $T$. Direct enumeration checked 4,180 rows, including every distinct triple at lengths five through ten and 160 further random translation-invariant rows per length. Both scramblings at lengths 5, 6, 7, 8, 9, 31, 33, 127 and 129 recover the predicted answer. At 11,430 clauses the two literals $`3231,1004`$ are impossible. At 11,610 clauses $`922,3894`$ have verified assignments. The same prints always allow another hit at `K[4]`. Here a failed request follows directly from recovered equations and divisibility.

## How far the finite comparison goes

The C++ check uses the [prior permutation enumeration](when-a-chord-minor-loses-the-requested-ternary-reading.md). Relabel the cells in order of the even visits. The intervening visits $`p_i`$ form a permutation and add edges from $i$ and $`i+1`$ to $`p_i`$. Exclude loops and repeated undirected edges. Write $`d=p_i-i\bmod n`$ with $`0\le d\lt n`$. The two distances between visits to $`p_i`$ are $`2d-1`$ and $`2n+1-2d`$. Rotate to a shortest chord and reverse if necessary so that the odd visit at position one is followed in the shorter direction by its even mate. The generator requires $`2p_0\le n+1`$ and both distances elsewhere to be at least the first. This covers every simple single tour, allowing duplicates under symmetry.

Adjoin the constant column for translation. The space of conserved words has dimension $`n+1`$ by connectedness. If the impulse rank reaches this, we are done. Otherwise count the invisible triples on the computed basis. At any deficiency after the second pass, an independent depth-first check branches on each opening increment, records whether equality held, subtracts the same increment at closure, and checks the other equality there if needed. Its initial value may be fixed to zero because translation is included. It thus spans every feasible word, with early termination allowed at full conserved rank. Equality of ranks proves equality of spans since every impulse retained is itself feasible.

There is no uncounted invisible triple at full rank in this range. A vector annihilating all circulations is a gradient. Delete its three nonzero edges and contract the components left. The resulting graph is loopless since a gradient vanishes within each component. It is connected with even degrees and three edges, hence a triangle. Each component of size $m$ would have $`2m-1`$ internal edges. In a simple graph this requires $`m\ge5`$, so at least fifteen cells in total.

In the table, *partial* counts retained permutations below full conserved rank, *sums* counts invisible unordered distinct triples across them and *strict* counts permutations with an invisible triple and every nontrivial cut at least six. The two passes include translation and the second keeps the first.

| Cells | Retained | Partial at one | Sums | Strict | Partial at two | Sums | Strict |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 1 | 1 | 5 | 1 | 1 | 5 | 1 |
| 6 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| 7 | 12 | 1 | 7 | 1 | 1 | 7 | 1 |
| 8 | 75 | 4 | 20 | 4 | 1 | 8 | 1 |
| 9 | 656 | 1 | 0 | 0 | 0 | 0 | 0 |
| 10 | 6,078 | 15 | 193 | 1 | 15 | 193 | 1 |
| 11 | 61,909 | 130 | 1,188 | 7 | 119 | 1,146 | 1 |
| 12 | 693,508 | 1,018 | 7,548 | 4 | 978 | 7,500 | 0 |
| 13 | 8,454,971 | 8,459 | 61,083 | 10 | 8,251 | 59,738 | 1 |

Every partial second pass has exactly the rank of the true span. In the strict column at two, each surviving permutation has $`p_i=i+2`$ modulo the length, with exactly the short-and-long obstruction above. This last check concerns triples. The rank comparison also applies to other linear rows. Beyond the census, outside the recognized cycle family, a missed sum gives no negative certificate from the two-impulse test.

## Replay

At `67ef24fef` keep assertions enabled. The Python program includes the original selector and field checks on the 720 signs, parity and host regressions, both shortened calls and the heavy refusal. Lean checks the finite-field and periodicity steps. The census and the lifting to the literal are computational checks outside Lean.

```sh
clang++ -std=c++17 -O3 -Wall -Wextra -pedantic experiments/counting_unseen_arc_sums_on_simple_alternating_tours.cpp -o /tmp/three-sums
/tmp/three-sums
PYTHONPATH=experiments python3.14 -B experiments/comparing_three_arc_sums_to_actual_crossed_choices.py
(cd lean && lean -t 0 TwoStepsOnATernaryCycle.lean)
```
