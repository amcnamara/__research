# One complementary split on six Hall pairs

December 13 UTC · Family 040 · [Independent compatibility and named reports](../experiments/check_one_split_on_six_hall_pairs.py) · [Lean deduction](../lean/OneSplitOnSixHallPairs.lean)

One fixed division into two triples suffices for the [27-run terminal bound](a-second-change-at-price-four-on-six-hall-blocks.md). The report need only be common to four partial inputs. A separate calculation confirms that the parent's common report across all ten divisions also follows directly from the 64 completion constraints.

## The 27th run from one division

Use the ordered side-eighteen graph. In each three-by-three block choose two aligned holes. A single puncture keeps one hole missing. A double keeps both missing. Each costs four in the [raw deletion game](three-domains-for-earlier-hall-witnesses.md). Write $L$ for the longest sequence of constant runs of **actual nineteen-name answers** along a positive descending chain from the given graph. Restriction cannot raise $L$, and changing the reported set strictly lowers it. The same reasoning works on the fixed tag and four-name extraction. All lower bounds on that extraction apply to the actual reports.

Grant the [seven-corner bound](a-second-change-at-price-four-on-six-hall-blocks.md#a-bound-using-only-pairs-of-coordinates). On any seven assignments of three varying pairs with three fixed companions at price four, some graph costs at least $12+12+2=26$. The fixed companions may include a further price-four restriction of a puncture.

Suppose all 64 corners have $`L\le26`$. Split the coordinates once into triples $A,B$. On one side vary its three singles, leaving the opposite side all doubles. At least two distinct partial assignments on this side have level 26, since omitting any one still leaves seven. The same holds on the other side. Every full completion of a level-26 partial input must keep its report. Each of the two assignments on $A$ has a common completion with each of the two on $B$. They therefore all use one report $w$.

Its block lies on one side, say $B$. The two selected assignments on $A$ differ at a position $i$. Let $r$ be the report's block in $B$. The report works at the double there, and one of the two singles at $r$ has a further one-cell deletion losing it at price four. Fix this vulnerable single.

1. Vary the two remaining positions of $B$ and position $i$. Use doubles at the two other positions of $A$.
2. For each of these eight graphs choose the selected assignment on $A$ matching the value at $i$. The resulting full completion uses $w$ and has level 26.
3. From that completion delete the required cell at $r$ and restore the two doubles by deletion. This loses $w$ and leaves level at most 25. The same deletion applies to every assignment of the new triple.

The resulting eight graphs contradict the seven-corner bound. The argument also treats a voluntary switch before the compulsory loss, since only a strict drop somewhere between two different reports is needed.

The theorem `OneSplitOnSixHallPairs.noCap` formalizes this deduction. Its `Half` hypotheses are a level-26 partial assignment outside each omitted point, retention on all completions, and the local loss comparison to a new varying triple with a level at least 26 somewhere. In the new triple the entry indexed by $r$ records the chosen bit at $i$. The original position $r$ has its fixed vulnerable sign. The Lean proof derives the common name and selects the two appropriate completions. The seven-corner estimate, ordered extraction and physical loss are premises justified separately.

## All ten divisions by direct compatibility

Each partial triple assignment specifies eight of the 64 corners. Its support here means membership among the maximal assignments of that triple. Supports may have different sizes, each at least two. Join two supported assignments when their sets of full completions intersect. If this graph were disconnected we could assign two colors, both present, constant on each component. Opposite halves of one division form a complete bipartite comparison, hence each division has one color.

Fixing the last color leaves 511 nonconstant cuts of the ten divisions. For each triple and each of its 28 possible pairs of supported assignments, mark the union of their completion sets on the actual 64 corners. Every opposite-color triple needs at least two assignments **each disjoint from that union**. This necessary condition allows the choices for different tests to be independent, which favors a disconnected example. The number of triples that cannot choose any pair gives the following counts.

| Failing triples | 2 | 4 | 8 | 13 | 16 | 20 |
|---|---:|---:|---:|---:|---:|---:|
| Cuts | 10 | 45 | 75 | 60 | 285 | 36 |

Thus no cut survives. This tests just compatibility, without the parent's exchange count.

Deleting the comparisons contributed by any one full corner leaves the conclusion unchanged. In a complementary pair of triples at most one bipartite edge disappears. Both parts have size at least two, so connectivity survives. Every nonempty intersection between noncomplementary triples has at least two completions.

Deleting two corner tests can disconnect the abstract comparison. Normalize the erased words to $(0,0)$ and $(a,b)$ in some split, using bit flips. For distance at least two choose the split with $a,b$ both nonzero. Put the assignment zero on the first side and $b$ on the second in red. Put $a$ on the first and zero on the second in blue. On any other triple choose the three assignments contradicting both red profiles, all blue. Each such triple meets the two sides in sizes one and two, giving $`1\cdot3`$ choices. The only opposite-color intersections are the two erased points. At distance one take $a=0$, use only the first side's zero in red, put a nonzero alternative and both second-side assignments in blue, and allow all assignments contradicting red on each other triple. These are unequal support families for a consistency test. No extension to an actual selector or to a family of preceding deletions follows.

## Loss on original names

The independent checker uses the previously reconstructed local prices. It builds each row of the side-eighteen cross permissions and tests every required pair directly. At each tag it enumerates all local name choices and omissions among the fifteen available earlier columns and later rows, requiring exactly nineteen names in total. The other blocks' diagonal entries are irrelevant to a report at this tag. There are 36 ordered aligned pairs, six tags and 21 legal sets per case at the double. The table sorts the counts of single-cell price-four losses on the two signs.

| Local names | Loss counts | Cases |
|---|---|---:|
| 4 | 0 and 2 | 432 |
| 4 | 1 and 1 | 648 |
| 4 | 2 and 2 | 216 |
| 5 | 2 and 2 | 3,240 |

Every surplus choice therefore admits two losses on each sign. The fixed division test separately checked 75,264 completions, from 28 pairs on each side, six tags, two signs and eight settings.

```sh
python3 -B experiments/check_one_split_on_six_hall_pairs.py
lean --trust=0 -DwarningAsError=true lean/OneSplitOnSixHallPairs.lean
```

Lean 4.19.0 reports only `propext`, `Classical.choice` and `Quot.sound`. The 27 applies to the complete terminal box. The earlier argument for unrestricted starts still gives 32 runs against a 33-run construction. A sixth NOT would require a further argument forcing enough earlier changes or another obstruction.
