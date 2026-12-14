# Which prefix families avoid the sixth Hall loss?

December 13 UTC · Family 040 · [Raw earlier replies](../experiments/check_old_tags_before_the_last_two_hall_replies.py) · [All maximal omissions](../experiments/omitted_hall_profiles_away_from_a_fixed_edge.py) · [Lean projection check](../lean/SixProfilesBeforeTheLastHallReply.lean)

The [two later answers](one-missing-prefix-on-six-aligned-hall-pairs.md#two-later-answers-from-the-original-full-blocks) must use the fifth and sixth fresh blocks under the proposed 32-run cap. Every exceptional projection in the argument has a six-profile witness, and no five profiles there cover all the pairs. The rule guarantees coverage of 48 out of 64 corners. **Testing the largest omissions alone would miss 134 further inclusion-maximal cases.** This review checks the earlier replies. It leaves the subsequent levels and their intersections open.

## Compulsory replies from the original permissions

Grant the first four changes and the [binary pair-projection bound](a-second-change-at-price-four-on-six-hall-blocks.md#a-bound-using-only-pairs-of-coordinates). Here a binary position chooses one of two aligned holes in its block. A double deletes both. All these masks have price four. A full side-three block has price five. A name is the actual nineteen-set, or its deterministic tag and local four-set in the [ordered extraction](hall-witness-switches-on-ordered-triangular-block-hosts.md). A change costs a level even if the previous name remains legal.

We use the following two consequences, with arbitrary additional fixed masks. A family covering all binary pairs on at least two positions, with another full block, costs two above the sum of prices somewhere. Indeed a cap of one above the sum throughout would be tight because of that full block. The common intersection and each price-preserving restriction keep the same level and name. A varying position cannot hold the name since its two punctures have different favorites. If the answer belongs to a fixed companion, a maximizing loss there decreases its price by at most one. A zero drop contradicts tightness, and a unit drop retains the hypothesis for the reduced family. Eventually the name uses the full block. Delete either of two aligned required cells from it. The doubled family still covers all pairs, now with every symbol occurring at least four times. This contradicts the granted bound. One varying position together with **two** full blocks likewise forces two extra, by the same descent to a full block followed by its two deletions.

After four changes the levels on the first four positions are at most 28 against a floor of 26. For each axis, with the other three doubled, one puncture attains 28 by the second consequence. Orient this choice as one. All four such partial inputs have a common completion. Their common report $`H_5`$ occurs on every assignment except possibly all zero. If it were old, choose its hostile puncture where a price-four deletion loses it. Fix any other axis at one. The remaining two can vary freely, still reading that report. The loss would put even a one-dimensional pair at most one above the floor against two full blocks, a contradiction.

The fresh deletion now gives a cap of 27 on five positions outside the edge $E$ where the first four coordinates are zero. For each pair prescribe an assignment of level 27 with all other coordinates doubled. It exists by the first consequence and the ability to complete outside $E$. Two pairs force the same report if, regardless of their choices, they always have some common completion outside $E$. The literal test gives twelve unavoidable links among ten pairs. Every nonconstant cut crosses at least two of those links, by direct enumeration of 511 cuts. Hence a common $`H_6`$ occurs on every completion of any selected pair outside $E$.

## Six profiles in each exceptional case

Suppose $`H_6`$ uses one of the five old positions. It works when that position is doubled, by taking a selected pair avoiding it. Fix that position at a hostile puncture, and use the six pair selections on the other four axes. Every extension outside $E$ of any such selection still reads $`H_6`$. If one selection leaves a full square, the price-preserving loss contradicts the first consequence above. Otherwise all old coordinates specified by a selection among the first four must be zero, as must the hostile sign if it lies among those four.

* When the fifth position is hostile the remaining profiles are all vectors of weights one and two on the four axes. The six weight-two vectors give every pair assignment. Each is necessary for its own $11$.
* When an original position is hostile, call the remaining original axes $0,1,2$. The three singleton patterns on them occur with either fifth bit. A double pattern missing axis $i$ occurs only with the selected fifth bit $`s_i`$ for that axis. Use these three doubles and the three singletons $i$ with fifth bit $`1-s_{i+1}`$, subscripts cyclic. All pairs among the original three are covered. For axis $i$ equal to one, the double missing $i+1$ and the singleton $i$ give both fifth bits. For axis $i$ equal to zero, use the double missing $i$ and singleton $i-1$. Every original pair needs its own double for $11$ and the remaining singleton for $00$.

In either case the loss would leave these six profiles at most one above the floor with a full block still present. This is impossible. The argument permits overfull local reports. The checker tests all 252 reports on ordered aligned doubles and all 22 fresh choices by the permissions they actually require. Of 40,960 choices of hostile position, sign and six pair values, 40,926 contain a square. The remaining 32 nine-profile and two ten-profile cases have exactly the stated minimum of six, independently checked by subset enumeration.

## What the selections alone guarantee

The sixth fresh report supplies two deletions over the selected five-position profiles. Let $F$ be the profiles outside $E$ extending none of the ten selected pairs. Its projection onto any two axes misses at least one assignment. Equivalently, its VC dimension is at most one. Conversely every inclusion-maximal such $F$ outside the edge is realized by the selection rule alone. Choose one missing assignment for each pair. The resulting uncovered set contains $F$, avoids the edge by definition and still misses an assignment per pair, so maximality gives equality. This converse makes no claim that one real selector attains all these choices.

Here is an independent classification in $`n\ge3`$ coordinates. A **direction** is a coordinate of the binary cube. Every nonempty family missing an assignment on every pair extends to the vertex set of a tree with one edge in each direction. To see this, flip bits to put zero in the family. The sets of members carrying a one in a given coordinate are nested or disjoint, since $00$ occurs and a crossing would give all other patterns. Put each distinct nonempty set below its least strict superset, using a separate root when needed. Give its incoming edge the coordinate as label. Expand equal sets into a chain and attach unused coordinates as separate leaves from the root. A vertex represents the word of edge labels on its path from the root. Each original member appears at the deepest end of the chain of sets containing it, or at the root. Conversely in such a tree deleting any two differently labelled edges leaves three components, so their pair projection has exactly three patterns. In particular every full tree has $n+1$ words and is maximal.

For the five-axis test this proves $`|F|\le6`$. The two exceptional profiles of $E$ can be omitted as well. There are at least $2(32-6-2)=48$ charged terminal corners. The following refinement determines precisely which omission sets must be retained before using any further restrictions.

### Delete a fixed edge from the list of available words

For a full tree remove its vertices in $E$. Its remainder is maximal outside $E$ exactly when every removed vertex had degree at least three in the tree. This includes the case of no removed vertex.

A removed leaf can be reattached by its old direction to another retained vertex. If its neighbor is also omitted, the old direction is that of $E$ and every retained vertex works. Otherwise there are $n$ possible attachment vertices and at most two generate omitted points. At degree two, bypass the removed vertex by interchanging the two adjacent directions across the square. The new intermediate point differs in two coordinates from the removed vertex and so is available. Both operations preserve all other tree vertices. This also explains the exception at $n=2$, where just the other edge remains available.

Conversely, for each removed vertex of degree at least three, choose a retained vertex on each of three incident branches. If another removed vertex lies on a branch, it is adjacent and itself of degree at least three, so a retained choice still exists. The coordinatewise majority of the three choices is their median in the tree, the removed vertex. In every direction tree the three paths meet at this majority, since each coordinate cuts the tree in two connected parts. Hence every extension to a full tree must contain all the removed vertices. Its size is already exhausted. This proves maximality, and also uniqueness of the full extension in these cases.

### Counts

For no omission, label the nonroot vertices by the incoming directions and fix the root at zero. A Prüfer sequence on $n+1$ labels of length $n-1$ counts these trees. Each unrooted direction-labelled shape has $n+1$ root choices. Distinct translations give distinct word sets since the induced cube edges are exactly the tree edges, and a nonzero translation cannot preserve two edges of different directions individually. Among the $2^n$ translations of a shape, $2n$ meet $E$. Indeed the two translated copies of the vertex set used for the exclusion intersect in the two endpoints of the unique edge in that direction. The disjoint count is $`(2^n-2n)(n+1)^{n-2}`$.

For one omitted endpoint, root the tree there. A root of degree $d$ occurs $d-1$ times in the Prüfer sequence. Its neighbors avoid the distinguished direction with fraction $(n-d)/n$ by symmetry. For two omitted endpoints, split at their edge and distribute the $n-1$ remaining labels between the two rooted sides. Each side needs at least two children at the root. With $j$ child-side direction labels, the number is $`u_j=(j+1)^{j-1}-j^{j-1}`$ for $`j\ge2`$ and zero otherwise. These arguments give

```math
 N_1=2\sum_{d=3}^{n-1}\binom{n-1}{d-1}n^{n-d-1}(n-d),\qquad
 N_2=\sum_{j=0}^{n-1}\binom{n-1}{j}u_j u_{n-1-j}.
```

| Coordinates | Disjoint | One omitted vertex | Two omitted vertices |
|---:|---:|---:|---:|
| 3 | 8 | 0 | 0 |
| 4 | 200 | 6 | 0 |
| 5 | 4,752 | 128 | 6 |
| 6 | 124,852 | 2,410 | 140 |

The five-coordinate disjoint count also counts the selections giving exactly 48 charged corners, since a full tree misses exactly one value per pair. The 134 smaller maximal families cannot be enlarged to one of these. With little-endian coordinates and omitted edge 0,16, one four-word example is 1,2,20,24.

## Verification boundary

The [enumerator](../experiments/omitted_hall_profiles_away_from_a_fixed_edge.py) grows subsets by testing projections alone. It checks equality with the retained direction-tree families including uniqueness. Its `omitted_masks()` adds back the two exceptional points to the omitted set and converts to the owner's lexicographic bit indices. The 4,886 sorted four-byte little-endian masks hash to `fcb2ce4568a19413072c625cad10354f51fcd192b8c5a563321b1e8894c73456`.

The [earlier-input test](../experiments/check_old_tags_before_the_last_two_hall_replies.py) also reconstructs all 372 entries of the parent's partial example as 324 permission bits and actual nineteen-name words. All 9,275 comparisons pass, with 6,325 changes and 1,219 voluntary changes. It grants no responses on unlisted inputs. The Lean 4.19.0 declarations `SixProfilesBeforeTheLastHallReply.cyclicChoice` and `fourOld` each report only `propext`. They check the six-profile sufficiency step. Necessity and the tree counts are mathematical arguments with independent finite tests.

```sh
python3 -B experiments/check_old_tags_before_the_last_two_hall_replies.py
python3 -B experiments/omitted_hall_profiles_away_from_a_fixed_edge.py
PYTHONPATH=experiments python3 -B -c 'from omitted_hall_profiles_away_from_a_fixed_edge import verify; verify(6)'
lean --trust=0 -DwarningAsError=true lean/SixProfilesBeforeTheLastHallReply.lean
```

The distinction between 48 charged corners and a terminal obstruction on a larger set is essential. The earlier replies alone do not establish a sixth NOT.
