# Choosing the first token list to protect every opposite row

**A check on the signed clauses permits interactions between every pair of opposite tokens.** It guarantees a deterministic completion of every admissible marker and site pattern. The test applies to all patterns at once. It can succeed in only one direction, so test both before committing to an order. On the two printed examples the earlier one-partner construction fails 1980 clauses on its first word. Even after the site bits are fixed, every eligible hit occurs in a new exclusion.

## Public input and the uniform test

Use [the paired public generator](two-public-addresses-when-token-choices-interfere.md#the-promised-source-and-the-older-procedures) with $k=15m$ rows per side, $`m\ge3`$, and $n=2k+13$ sites. Each row omits two sites. Omitted sets on one side are disjoint. Keep the same shifts and group reversals, list gates, collisions, marker copy, optional pin, offset and two charge systems per group. The variable names, signs, clause order and literal positions can all be scrambled as before.

Replace the one-partner exclusions by any set of padded negative-hit pairs at distinct sites on opposite sides. Use [the same signed extraction](four-token-pairs-can-repair-a-forbidden-public-choice.md#what-the-formula-supplies). This still works because no new unpadded triple enters a field, no new clause joins a site and a leaf, and the two leaves of a new clause have only one excluded signed corner. Lists and the common orientation up to reversal are already known when the reader reaches these clauses. Grouping hits with the same omissions has no privileged status in the new proof. It is useful for computing a bound.

For each order of the sides, write $(i,x,j,y)$ for a conflict between a sender in row $i$ at site $x$ and a receiver in row $j$ at site $y$. Deduplicate before computing

```math
 A_{ixy}=\sum_j [(i,x,j,y)\text{ is a conflict}],\qquad
 M=\max_{i,x,y} A_{ixy},\qquad
 D=\left\lfloor\frac{\max_y\sum_{i,x} A_{ixy}}{k}\right\rfloor.
```

Let $s$ be the least positive integer with $`(k-1)s^2\ge\sum_{i,x,y} A_{ixy}^2`$. Finally, $B$ must upper bound how many distinct sites can be lost to conflicts in any one receiving row after **any** legal injection of the senders. The routine `bound` in [the receiver](../experiments/permutation_loads_for_interacting_public_token_lists.py) at `4393724e` uses this elementary estimate.

* In a receiving row $j$, at most one sender omits the same two sites. For this sender charge the maximum number of forbidden $y$ over one choice of $x$.
* On the remaining conflicts in $j$, pay one for a most frequent $y$, then discard its entries. For each $x$ take the largest number of remaining blocked $y$ from one sender there. Sum over $x$, since at most one sender can occupy $x$. Cap this entire second charge by the number of distinct targets in the remaining group before the discard. An empty group costs zero.
* Sum the two charges for each $j$ and take the largest sum.

Require the following in at least one order.

```math
 B+D+s+2M+3\le k.
```

Everything here uses the full set of sites, including those that may turn out to have the wrong sign. A failed inequality is inconclusive.

## Bound all columns simultaneously

Take any marker and site pattern allowed by the local charge equations and the total interval $`[k,k+13]`$. Select any $k$ sending slots $X$ and $k$ receiving slots $Y$ with the required signs. Start with a uniform permutation $p$ assigning $X$ to the sending rows, temporarily permitting hits at omitted sites. Define

```math
 L_y=\sum_i A_{i,p(i),y},\qquad
 \mu_y=\frac{1}{k}\sum_i\sum_{x\in X}A_{ixy},\qquad
 H=\sum_i [p(i)\text{ is omitted in row }i].
```

Every slot is omitted in at most one row, so $`\mathbb E H\le1`$. For each $y$, restrict $A$ to its $k$ by $k$ matrix and subtract row means and column means, adding back the grand mean. Call the resulting matrix $C$. The sum along $p$ in $C$ equals $`L_y-\mu_y`$. Double centering removes an orthogonal row-plus-column function, hence cannot increase the sum of squares.

For completeness, when expanding the square of the sum along $p$, the same-row terms contribute $`\sum C_{ix}^2/k`$. The ordered different-row terms contribute $`\sum C_{ix}^2/(k(k-1))`$ because the sum of entries outside both the row and the column of one cell equals that cell. This is the permutation variance identity in [Barbour and Janson, section 1](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/download/709/709-2420-1-PB.pdf#page=2). Only the exact finite identity is used. Thus

```math
 \Phi=\sum_{y\in Y}(L_y-\mu_y)^2+4MsH,\qquad
 \mathbb E\Phi\le s^2+4Ms .
```

The hole charge allows the method to use unrestricted permutation moments. It pays for the actual repair below.

## Choosing the permutation

Commit to one sending row at a time, trying all remaining slots and keeping a least conditional expectation. Every prefix has a uniform permutation on the remaining square. To compute its contribution for a fixed $y$, let $r$ be the side length, $T$ its entry sum, $V$ its sum of squared entries, and $`R_i,C_x'`$ its row and column sums. For the still unassigned part $Z$ of $`L_y`$,

```math
 \mathbb E Z=T/r,\qquad
 \mathbb E Z^2= V/r+
 \frac{T^2-\sum_i R_i^2-\sum_x (C_x')^2+V}{r(r-1)} .
```

The second term removes repeated rows and columns from all ordered pairs. It vanishes for $r=1$. There is no random contribution for $r=0$. Include the fixed part of $`L_y-\mu_y`$ when taking the square. Unseen holes contribute their count divided by $r$. The code uses integers after multiplying by $k^2$ and the remaining denominator. It checks the average of the child scores against the parent at every step. A dense implementation costs $O(k^5)$ arithmetic operations after reading the tables, using polynomially bounded integers for these scores.

Write $`d=|L_y-\mu_y|`$ at the resulting permutation, so $`d^2+4MsH\le s^2+4Ms`$. Since $`2sd\le s^2+d^2`$ and $`s>0`$,

```math
 d+2MH\le s+2M .
```

If an assigned slot is omitted by its recipient, every other row can take it. Choose another holder of an eligible slot and swap. This fixes at least one hole without introducing any. There are at most $H$ swaps, each increasing any $`L_y`$ by at most $2M$. Every column now loses at most $`\lfloor\mu_y\rfloor+s+2M\le D+s+2M`$ receivers to conflicts, using integrality. There is at most one further loss to an omission. Each receiving row retains at least $k-B-2$ neighbors, as many as the largest number of missing neighbors at any column.

The [parent insertion](../experiments/public_addresses_from_disconnected_demands_with_paired_exclusions.py) works with these degrees. If the arriving row has no free neighbor, choose any vacancy. That column is forbidden to the arriving row itself. Fewer than its number of neighbors can hold one of those neighbors and be forbidden there too. Move a suitable holder to the vacancy and insert the arriving row at the vacated slot.

[TokenPermutationPenalty](../lean/TokenPermutationPenalty.lean) verifies the tangent estimate, the simultaneous charge and the final comparison of degrees. In `afterRepair` scale $d,s,M$ by $k$ to clear the column means. Lean 4.19 at trust zero reports `propext` and `Quot.sound` on `afterRepair` and `vacancy`. The variance calculation, extraction and construction are separate arguments.

## How much can be chosen before reading the conflicts?

Fix the pattern, the order and the two sets of slots. Only the sending proposal is blind. Conflict checks and the receiving placement are still charged. There is a uniform polynomial list of legal proposals with a successful member on every certified table. Conversely, for a tight receiving side, an arbitrary prescribed list of $`q\le k-\lceil\sqrt k\rceil-6`$ proposals can be made to fail. These claims allow a different successful proposal on each input.

For the upper bound use the feature vector of each permutation consisting of a constant one, all assignment indicators and all products of two assignment indicators. It has dimension $O(k^4)$. The cost $`\Phi`$ is linear in these features. Produce a small weighted list attaining all their uniform expectations as follows.

1. Grow an ordinary uniform shuffle. At step $r$, swap position $r$ with a uniform one of the first $r$ positions. Start from the identity. The resulting order on the first $r$ is uniform by deleting its last inserted symbol to recover the previous shuffle and the swap. A fixed swap merely reindexes the features.
2. After each step eliminate linear dependences among the current feature vectors. For a dependence with integer coefficients $`c_i`$, change the weights $`p_i`$ to $`p_i-\lambda c_i`$, using the smallest $`p_i/c_i`$ among positive $`c_i`$. Both signs occur by the constant coordinate. Delete the zeros and repeat. This preserves every feature mean and leaves at most the dimension many permutations. Subsequent swaps use only these same means.
3. Each expanded list has polynomial length. Integer kernel vectors from minors have polynomial bit size by the determinant expansion. With a common denominator for all weights, one elimination need multiply it only by the positive coefficient attaining the minimum. A shuffle step multiplies it by at most $k$. Polynomially many such operations preserve polynomial bit length.

At least one member satisfies the potential bound. Apply the hole repairs to **each** member using only its omissions. The successful one's repaired permutation admits the receiving placement. Enumeration is deterministic, and even a uniform proposal from the list would have inverse-polynomial success with a subsequent receiving check. One can take a power-of-two sample space and map unused indices to its first entry. Trying both orders costs only a factor two.

For the lower bound label the tokens on the two sides so equal indices omit equal pairs. Take a pattern with exactly $k$ receiving sites, hence every such site must be filled. The $q$ proposed legal first injections $`p_c`$ can use the entire sending side. For $`1\le c\le q`$ choose distinct receiving sites $`y_c`$. For every receiver $j$ eligible there, set $`i=j-c\bmod k`$ and exclude $`(i,p_c(i),j,y_c)`$. This is an actual allowed padded clause. Under $`p_c`$ no receiver can use $`y_c`$. Every attack is between rows with different omissions. Yet $`B\le q`$, $`M\le1`$, $`D\le1`$ and $`s\le\lceil\sqrt k\rceil`$, so the uniform test still passes. The list can depend on the whole site pattern and all row domains. It precedes the conflict choices. This argument does not limit procedures changing their first proposals after examining those choices.

[The separate placement test](../experiments/check_a_blind_sending_list_for_public_token_placements.py) at `25f69fd3` retained 12 and 36 positive permutations for sizes four and five using exact rational arithmetic. At $k=45$, one list of 32 overlapping injections lost all its choices with 1408 clauses. Another used all 44 nonidentity shifts where each row $i$ omits the two slots indexed by $i$, one per side. Now a receiver $j$ is attacked only through sending slot $j$ and each sender there blocks at most one target for it. The true row loss is at most one and the general routine charged two. All 44 shifts failed with 1936 clauses. Fresh placement succeeded on both instances. These are tests of the extracted assignment problem.

## A growing separation from the paired procedure

Start with [the two bad frozen orders](four-token-pairs-can-repair-a-forbidden-public-choice.md#why-neither-frozen-side-suffices), including the old permutation exclusions. On the first pattern record the successful paired repair $`(x_i,y_i)`$ in the index order of equal omissions. Make disjoint buckets $`X_i,Y_i`$ containing those sites and distribute the thirteen spare sites on the longer side to different buckets, one each. The buckets here partition the full sides.

For every $`i\ne j`$ forbid the actual hits $`(x_i,y_j)`$ from those two rows. Also forbid their choices from $`X_j`$ and $`Y_i`$ in every eligible combination, substituting the row's recorded hit for an empty intersection. For $i=j$, attach each eligible sending choice from $`X_i`$ to the next receiver's recorded hit and each eligible receiving choice from $`Y_i`$ to the next sender's recorded hit. Use cyclic order and drop repeats. Consequently every eligible leaf of the pattern participates in an exclusion outside its original pair. Deleting all such leaves on either bank would empty that bank. Every two opposite rows interact, and the paired word violates exactly $k(k-1)$ new clauses.

The uniform test passes for all sufficiently large $k$. In a receiving row $j$ the heavy site $`y_j`$ is targeted by all other rows. After removing it the ordinary bucket contributions use at most two sending sites in $`X_j`$ with at most two targets per sender there. At most one sender misses the entire nonempty bucket, contributing at most two extra targets. The cyclic term contributes at most one more. Each nonheavy site occurs in at most two of these clauses since it belongs to a unique bucket. Thus the extra row charge is bounded by eight. The original paired charge is at most $k/2+O(1)$ from the frozen-order construction. The reverse analysis just exchanges the sides. For given $i,x,y$, at most one original partner, one recorded-hit target, one ordinary bucket index, two missed buckets and two cyclic neighbors can contribute. Therefore $M$ is bounded. Each target occurs in $O(k)$ clauses and there are $O(k^2)$ remote clauses. It follows that $D=O(1)$ and $`s=O(\sqrt k)`$.

## Public output and signed checks

The previous [marker and site count](two-public-addresses-when-token-choices-interfere.md#counting-and-lifting) remains exact. For each raw marker trial the charge rows and the common interval are necessary. The placement above proves sufficiency for every retained pattern. Use the parent field and prefix completion and check the restored assignment on all signed triples. In the producer convention offset $`\kappa`$ still forces marker $`\beta=\kappa`$ and total $`k+13\kappa`$. An opposite copy pin leaves no pattern. The [two public address calls](obtaining-both-public-addresses-after-recovering-an-unmarked-demand-sum.md#the-two-verifier-calls-and-the-first-rows) give accepted addresses on each forcing sign's own print by the [half-chain split](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance). These external signs differ in purpose from the marker trials. Rank zero succeeds deterministically on every satisfiable member. Parsing, tests, suffix unranking, placement and construction of the polynomial-length output have polynomial clocks on both sides. An unsupported formula may be declined. No count of all token placements or unrestricted SAT algorithm follows.

[The literal replay](../experiments/check_permutation_loads_on_fully_interacting_tokens.py) at `4393724e` used the signed three-group formulas with reversal mask two and the original seed 92783. Each frozen order from the first pattern still had at most 35 sites for 45 receivers. Both new formulas had 3646094697801449181732833552 extendible marker and site patterns. The sign with sufficient slack reversed between offsets. Its $(B,D,s,M)$ was $(15,4,17,2)$ in both cases.

| Offset | Clauses | New clauses | Slack in orders 0, 1 | Minimum row and maximum column loss after placement, first rank |
|---:|---:|---:|---|---|
| 0 | 353182 | 4521 | 2, −15 | 34 retained, 5 missing |
| 1 | 353193 | 4520 | −13, 2 | 31 retained, 5 missing |

All six full words at first, middle and final ranks passed. The old one-partner entry declined the first formula, as did the new one with the opposite copy pin. We evaluated the lead, stitches and a varying line on both public signs at rank zero. The table gives $P(2)$. The entire expanded verification is by the cited proof.

| Offset | Labels | Forcing 0 | Forcing 1 |
|---:|---:|---:|---:|
| 0 | 1959382911 | 243294503482 | 27722052767 |
| 1 | 1959383087 | 207104935843 | 201142722895 |

Independent exact sums checked 6990 conditional continuations through size seven. One further placement test makes the temporary violation genuine. At $k=330$ let every row omit its own index on each side. A legal choice $x$ by sender zero blocks 82 consecutive sites starting at $x$ modulo 330, each in the receiving row just after that site's index. No other sender has a conflict. Here $(B,D,s,M)=(1,0,10,1)$. At the first step the illegal slot zero beats every legal choice in conditional cost by at least $61174/54285$. Deranging the rest leaves one hole and its swap restores legality. This last test uses the local tables, the first decision, an explicit continuation and the repair.
