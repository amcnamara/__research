# When a chord minor loses the requested ternary reading

[First visits](../experiments/sweeping_the_first_chord_visits_for_a_prescribed_arc.py) · [Two changes](../experiments/testing_two_first_visits_on_a_single_tour.py) · [Simple tour census](../experiments/enumerating_single_tours_before_and_after_a_chord_impulse.cpp) · [Public checks](../experiments/checking_the_actual_prefixes_on_a_single_alternating_tour.py) · [Lean](../lean/AlternatingChordPrefixes.lean)

**Decision.** Changing which end of each chord must satisfy an equality calls for a principal submatrix of the *response* to the first equalities. The principal signed interlacement matrix alone can give a completely disjoint set of successful choices. On a single alternating tour, rotating the starting wire and changing one first visit solves all pairs of the 1,170-clause example. The first feasible miss among simple drawings occurs on twelve cells, even with no nontrivial four-cut. Two changes suffice through twelve by finite exhaustion.

## Which matrix applies

Start with [the recovered positive problem](separating-two-arcs-with-one-transitive-diamond.md). In centred coordinates a single negative link $g$ must have zero change by summing conservation, and hence may be made positive. On the positive chart we may translate all readings by a common value and multiply them by a nonzero scalar. For a requested nonzero change on link $e$, we need exactly that $`x_e-x_g`$ can be nonzero. Translation then sets $`x_g=0`$ and scaling attains either nonzero difference.

At a cell the sum of the two incoming readings equals the sum of the two outgoing ones, and either pair has equal entries, possibly both. Pair the incoming ends with each other and the outgoing ends with each other. Suppose these pairings make one tour. Each cell appears once at each parity of the visits. Grant the [Hamiltonian switch determinant](counting-seed-exchanges.md) for disjoint flips. [Traldi, Theorem 5](https://arxiv.org/pdf/1607.04233#page=5) concerns a real cycle space of a circuit partition. [Barabash and coauthors, Lemma 69](https://arxiv.org/pdf/2611.06776#page=78) concerns binary cut ranks. None makes a chosen equality between readings into a circuit reconnection. Here the two visits are the two ends of the chord of that cell.

Number visits from zero and write $`x_j`$ for the arc after visit $j$ in tour order. Start by translating the preceding arc to zero. Put

```math
y_j=(-1)^j x_j,\qquad y_{-1}=0.
```

Here and below arc names such as $e$ refer to their positions when used as subscripts. The alternating sum rule means the increments of $y$ at the two ends of a chord are negatives of each other. Thus a conserved assignment modulo translation is parametrized freely by the $n$ opening increments $`d_i`$. The sum of all increments vanishes, so the tour closes. An equality at visit $j$ is $`y_{j-1}+y_j=0`$.

Write $`F,L`$ for the matrices of the first and last tests, respectively, in increments. For endpoints $`a_i\lt b_i`$ put

```math
K_{ih}=[a_i\lt a_h\lt b_i\lt b_h]-[a_h\lt a_i\lt b_h\lt b_i].
```

Taking the difference between the two tests cancels the prefix before the first visit and the contribution of the chord's own increment. The strict interior contributes twice its total increment. Hence $`L=F+2K`$. The two matrices of tests are unitriangular when ordered by the first and last visits respectively. Indeed the first row value at a cell is twice the preceding prefix plus its opening increment. The last is the opening increment plus twice the sum of the other still open increments. In particular, both are invertible.

If a nonzero assignment had $`K[S]d_S=0`$ for the set $S$ of **nonzero increments**, each active chord would have both tests equal to zero as one must vanish and their difference vanishes. At every visit $y$ would then either stay fixed or change sign. Starting at zero that gives only zero. This already rules out using that principal kernel for the actual active values.

For the different choice of $S$ as the cells where we impose the **last test**, put $`z=Fd`$. Set

```math
R=LF^{-1}=I+2KF^{-1},\qquad q=pF^{-1},
```

where $`pd=x_e-x_g`$. The remaining test is precisely

```math
z_{\bar S}=0,\qquad R[S,S]z_S=0,\qquad q_S z_S\ne0.
```

This is a rank increase upon appending the requested row. It is the [visible kernel calculation](which-independent-ternary-choices-survive-the-last-check.md) with the basis now supplied directly by the visit order. Every completion has some such set, by choosing either available test at each chord. Distinct sets may produce the same word.

## A discrepancy on the actual marked tour

Take the permutation `A` in the public checks and start at wire 22 toward 13. The 26 visits, labelled by the cells, are

```text
0 6 5 3 2 5 4 8 12 4 11 1 10 0 1 2 7 12 3 10 9 7 6 9 8 11
```

At the request comparing 23 with 22 the singleton sets containing cell zero or cell three give the same one-by-one chord matrix, zero. Both give zero as the restricted increment prefix and two as the restricted transformed prefix. Yet the corresponding diagonal entries of $R$ are one and zero, respectively. Only the latter separates. This excludes even a test supplied with both restricted prefixes in addition to the signed principal block.

The precise raw prediction below accepts $S$ when adjoining $`p_S`$ raises the rank of $`K[S,S]`$. The check compares all 8,191 nonempty choices to direct elimination of the two endpoint forms and the target on the full vector of increments. It verifies the corrected rank rule on each.

| Compare with 22 | Both accept | Only raw accepts | Only actual accepts | Neither |
|---|---:|---:|---:|---:|
| 23 | 0 | 2,032 | 998 | 5,161 |
| 20 | 1,001 | 2,341 | 1,350 | 3,499 |

## Sweeping one change

At a first visit with incoming prefix $y$ the increment giving desired first-test value $`z_i`$ is $`y+z_i`$ since $`3y=0`$. Store it. At a last visit subtract the stored increment. For a single changed chord set just its $`z_i`$ to one. The only remaining check is that the incoming prefix at that chord's last visit is the negative of its stored increment. Also check the target difference is nonzero. Both sign choices follow by scaling. The executable carries the response to all unit inputs simultaneously as ternary rows. Rotate the starting wire and try both directions. This takes $`O(n^3)`$ scalar operations. For support two try both possible nonzero ratios using the same rows. Both tests are sufficient at any size.

The signed solver uses the [frame and polarity reconstruction](separating-two-arcs-with-one-transitive-diamond.md) before this step. It replays each hit on all original clauses. At 1,170 clauses the two lifts at `K[208]` verify $`-622,-651`$ after zero and one origin shifts respectively. Moving to `K[184]` gives $`282,339`$ at the original origins. One pulse is enough for each. On four sampled simple tours of orders 24, 48, 96 and 144 the unit solutions span all conserved changes modulo translation after 26, 40, 97 and 131 starts, respectively. Full span is a sufficient test that every nonconstant difference on the conserved space has a unit solution, since some generator must witness it.

On the eight-cell order from the odd positions `4 3 6 5 7 1 0 2`, with the even positions labelled in order, 28 nonzero sweep words have rank seven modulo translations. All 33 normalized assignments have rank eight. Every pair is separated in the sweep, yet it misses the simultaneous requirement $`x_0=x_1\ne x_{14}`$ in the wire numbering of `SMALL`. The [separate interval algorithm](../experiments/checking_translated_intervals_on_the_old_ternary_readings.py) of 13ec on the same source recovers witnesses for `K[130]`, `K[1]` and `K[16]` together. These 720-clause inputs differ from the earlier [720-clause exclusions](one-ternary-product-or-a-split-at-six-crossing-links.md). The 1,080-clause pressure below concerns one external request.

## First failure for a single pair

The census treats one alternating tour on a simple graph, with no promise about the nontrivial cuts. Every chord has one even and one odd end. Relabel the even visits in order. At odd position $`2i+1`$ put $`p_i`$, a permutation. The graph edges at this position join $`p_i`$ to $i$ and to $`i+1`$ cyclically. Enforce simplicity when inserting these two edges. To reduce repetition, start at a shortest chord, putting its initial end at the first odd position and traversing in the shorter direction. Indeed if $`p_i=i+d`$ modulo $n$, the two circular distances are $`2d-1`$ and $`2n+1-2d`$ for $`2\le d\lt n`$. Reversing or rotating the tour preserves the entire sweep and the possibility of separation. Swapping all incoming and outgoing pairs preserves the local relation. Thus the generation includes a representative of every case. Counts are of retained words, possibly with repeated symmetries.

For each word, run all scalar pulses until every pair has been separated or the sweep ends. For every remaining pair independently recurse through the visits. Try all three possible increments at an opening, record whether the first equality held, subtract the stored increment at the close and require the last equality if needed. Prune an equal pair once its two values are available. Conservation parametrizes all possibilities, so this decides actual viability. The C++ replay also counts surviving words where every nontrivial cut has size at least six.

| Cells | Retained words | Words with a missed pair | Of these, strict cuts | Missed pairs over all words | Viable misses |
|---:|---:|---:|---:|---:|---:|
| 5 | 1 | 0 | 0 | 0 | 0 |
| 6 | 2 | 0 | 0 | 0 | 0 |
| 7 | 12 | 0 | 0 | 0 | 0 |
| 8 | 75 | 0 | 0 | 0 | 0 |
| 9 | 656 | 0 | 0 | 0 | 0 |
| 10 | 6,078 | 14 | 0 | 14 | 0 |
| 11 | 61,909 | 118 | 0 | 188 | 0 |
| 12 | 693,508 | 1,088 | 2 | 1,610 | 4 |

In order twelve the four viable misses are the following pairs of **positions** in the cyclic sequence of wires immediately after visits.

| Odd visits | Pairs |
|---|---|
| `2 3 10 5 6 1 8 9 4 11 0 7` | `0,12` and `6,18` |
| `2 9 4 5 0 7 8 3 10 11 6 1` | `4,16` and `10,22` |

The Python comparison makes the independent two-pulse check on all four and recovers each. Hence failure of both sweeps is a certificate on a positive single tour with a simple graph through twelve cells. On larger graphs the program declines if neither succeeds. The two strict graphs were rechecked by [directed small-cut detection](which-ternary-response-cuts-compress-the-drawing.md). An initial auxiliary counter had stopped after five crossing links and misclassified the cut condition. The archived C++ test counts the whole cut, and the two checks agree.

On the first word, rename the cells by subtracting two cyclically to obtain `B`. Wires 20 and 8 always agree on the 60 nonzero normalized unit solutions, which span dimension nine. The full enumeration by conserved sums gives 483 normalized configurations of rank twelve. Of these 267 give difference zero and 108 give each nonzero difference. The independent double test obtains verified original words at `K[76]` on both 1,080-clause files, $`548,640`$. The previous [rank solver](which-independent-ternary-choices-survive-the-last-check.md) with a different starting basis already succeeds with one change. The separate two-interval lift on 13ec's receiving ticket `choosing-a-prescribed-arc-on-one-alternating-euler-circuit` also succeeds. On `CLOSED`, a ten-cell example with a nontrivial four-cut, all 121 configurations agree on wires 16 and 6. Both 900-clause files reject `K[58]`, $`-336,-365`$.

Run the C++ census with `clang++ -std=c++17 -O3` and assertions enabled. The signed Python and C++ checks passed from a clean archive, including the original probes, two shortened 3,144,952 calls, heavy refusal, parity and the 2,048-assignment host. Lean 4.19 at trust zero checks the endpoint difference, impulse and closing arithmetic, scaling, zero propagation and the mask equivalence with standard axioms. The generation argument and finite classification use the proof and executable checks above. This supplies no unrestricted complexity bound.
