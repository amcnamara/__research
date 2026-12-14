# Which Gram totals reveal the signs of a demand?

**An honest trial can tell us how to reject the opposite trial.** On an explicit growing family, testing a pair of groups on the honest trial recovers their relative signs. These signs pass a separate check at the other mark. A direct search through the numbered token constraints also recovers them.

There is a sharp limitation on a more restricted use of the real tests. Keep just the wrong trial and allow queries on **any subcollection** of the projected groups. Return the entire success pattern on the candidate integers allowed by both primes. Even 29 extra terms per query leave an exponential search for an exclusion. Thirty extra terms let the same procedure recover all relative signs with one query per ordinary group. An unweighted query outside the modular list also suffices. These distinctions matter for the [numbered shared sum](one-decisive-direction-across-disconnected-demand-groups.md) because its earlier cyclic example gave the signs away even in the first successful integer of that list.

## A root with at most one departure

Keep the [separate charge tori](one-decisive-direction-across-disconnected-demand-groups.md#instance-and-the-received-information) of the cyclic example, with $`m\ge3`$ pools, $43$ sites at the root, $30$ per ordinary pool, and fifteen tokens per sign per pool. Let $k=15m$. A placement designates a distinct site for each token, with the designated sign at that site. In a pool we interpret the raw variables either directly or with all signs reversed. The root uses the direct orientation in the construction. Reverse the links at any subset of ordinary pools and leave all the field clauses unchanged.

Use these [new lists](../experiments/check_anonymous_charges_with_one_root_departure.py) at `b41ec677`.

* Every ordinary token may go to its own pool or the root.
* Partition the ordinary pools into two nonempty parts. For each sign the root has one mobile token per part. Such a token can go to any pool in its part or stay home. The other thirteen tokens of that sign must stay home.
* Print the outward destinations of each mobile token first in its private prefix order. For each of the six pairs of last outward prefix bits print the padded negative binary clause forbidding both. All other within-segment orders are arbitrary. Each ordinary pool sees exactly one entering root token per sign. No token sees all the sites.

The collision lists alone have quadratic total length at the root. The diagonal length $L$ is of order $m^2$. The scalar field degree still fits the free segments of the earlier construction. For example the number of leaves is at most $`73\cdot 30m+60m`$, at most $`43(15m)^2+30m\cdot 16^2`$ collision rows suffice, and the fixed side-ten modules have bounded size. The [module printer](../experiments/crossed_charge_graphs_with_separate_token_pools.py) and the same five free segments give $`64L<2^{30+4\,\mathrm{bitlength}(15m)}`$. These are ordinary signed three-variable clauses with the original pad.

Write $`\kappa`$ for the fixed sign and $`\beta`$ for the trial mark. Placing every token locally still permits $`k+13\kappa`$ positives with $`15+13\kappa`$ of them at the root. This gives both honest words. On the wrong trial the full sum has to be $-1$ modulo fifteen while lying between $k$ and $k+13$, which is impossible. The [exact field projection argument](one-decisive-direction-across-disconnected-demand-groups.md#the-exact-two-field-projections) uses only local placements and swaps within pools. It carries over unchanged. Thus each prime separately gives just the corresponding group sums, in the chosen literal representatives. So does the [real witness argument](one-decisive-direction-across-disconnected-demand-groups.md#keeping-the-real-constraints) for any actual token placement. All new controls may be fixed literally before choosing the independent moving defects on the tori.

## Reading the signs directly from the original tables

Use the [untyped entrance and threshold of sixteen](finding-the-shared-demand-support-after-the-numbered-labels-are-shuffled.md) at both trials. In the proof choose a positive probability for every pattern of at most four ordinary departures toward the root and at most one root departure that fits, symmetric under exchange of signs. Each pool must have room for all its arrivals and remaining local tokens. Within each pool place them uniformly without replacement and fill any spare sites fairly. Site signs are fair, and each individual leaf has probability at most $1/30$. Every legal leaf occurs.

In particular one or two tokens can visit any prescribed distinct destinations except for two simultaneous root departures. If an ordinary pool receiving a root token needs a vacancy, send an unreserved token there to the root first. The root has thirteen spare sites. Local placements suffice everywhere else. A few extra prescribed signs or individual positions to avoid fit because each sign has at least eleven local tokens remaining. Signs at sites uncommitted by prescribed placements can vary, even in an otherwise full ordinary pool.

Here are the changes to the [high-mass label test](recovering-a-demand-without-a-single-complete-token-list.md#why-recovery-works-on-the-numbered-projection).

1. Every site has the literal and one equivalent link record for every incident token of the opposite sign. This gives $15m+1$ copies per polarity in the root and seventeen outside it. The event of a required sign at a site without a particular hit has mass strictly less than one half.
2. Different tokens still give different proper single-token events. Their off-diagonal pairs of root destinations connect both root alphabets, and every outside destination connects to a distinct root position of its partner. A high prefix or suffix therefore still has at most five copies from one chain. The old avoidance records for a single location and two tokens are distinguished by choosing one of the tokens at that location, or keeping it at another position. When this requires going out, keep the other mobile tokens at home.
3. The new exclusions give only three possible records apiece. A record selecting an outward prefix is exactly that one-token event. To make it low, take the placement law above symmetric also among the four possible outward choices, with positive probability of no departure. The high record is avoidance of both departures. A sole outward choice distinguishes any two such pairs, and this event depends on both tokens. It differs from every old two-token avoidance since a departure can occur while avoiding any one specified position with both tested tokens. These records cannot fix a site. Destinations inside even the smallest outward segment can vary over thirty places. Every sign at one fixed site can still occur.
4. The original color, fixed and free records retain their previous multiplicity bounds by conditioning on these placements. All comparisons used here survive the binary closure by the same independent moving-defect laws. In particular the single-site classes have no additional copies depending on the mark.

For the row step use [the earlier cross-site conflicts](two-token-capacities-after-every-prefix-is-shuffled.md#why-the-components-are-the-actual-tokens). Their nonisolated vertices are exactly the copies of individual placements. For the new records this follows from item 3. For all others use the same classification and the two-site freedom above. There is one new kind of edge between different sites. Two outside hits of different mobile tokens exclude one another, by the paths through their outward prefixes. No other new edges occur. The placement law witnesses each other pair of different-site choices, with the usual independent extensions for the requested color readings. This also explains the failure of the whole-component routine. The four mobile lists merge, and at a single root site that component asks for both signs.

The [new search](../experiments/recover_token_rows_from_a_simple_conflict_neighborhood.py) at `73fd9bf5` identifies copies with the same indicated site, bit and open neighborhood. Different tokens at one site are distinguished by a second root position in the first token. This gives one vertex per hit. Keep a closed neighborhood if it is a clique with distinct sites, and remove duplicate rows.

* For every root hit the closed neighborhood is its actual row. Every token has such a hit. The ordinary tokens also work at their other destinations.
* An outward hit has a neighbor from a different mobile token at a second outside site and another neighbor from its own row in the root. These two do not conflict. The neighborhood fails.

The [old verifier](../experiments/signs_and_capacities_from_overlapping_token_lists.py) still requires a common implied hit in each part, unit mass, consistent signs, disjoint rows in the chosen labels and all same-sign site exclusions. Every actual row passes. The overlaps through the root orient every site up to one reversal. This gives the same two real capacities, hence the decisive direction. On other inputs failure to find or check a row does not discard a mark.


## Precisely what is hidden

Grant a fixed raw literal representative per site, the projected field spaces and the root and group partition. The unknown orientation reverses an arbitrary subset of the $m-1$ ordinary pools in the token links alone. It never changes the given projections at the wrong mark. A query specifies one integer expression in the site bits whose value follows modulo each prime from the projections. Return, simultaneously for all its compatible integer values, the acceptance bits of the [rounded real test](../experiments/global_moment_test_for_a_prescribed_cubic_syndrome.py) at the **wrong** mark. Each test adds just one scalar equation, and is reset before the next. This grants the entire set of successful counts, including later ones that the actual ascending loop skips. It does not grant intermediate failure types, elapsed times, off-list probes, site pins or joint equations.

Use one occurrence per distinct site for free. Every occurrence after the first at a site is an extra term. Opposite bits and record aliases count at their actual site. For a coefficient $a$ the least possible charge is $`\max(0,|a|-1)`$, allowing constants. This differs from bounding the maximum individual multiplicity or treating different record names as fresh sites. For a finite search with uniform hidden orientation the goal is to find an exclusion of the wrong trial.

### Both real bounds for a partial query

First take one signed copy of every site in some $t$ groups, in any orientation allowed by the field equations. Denote the proposed count by $Y$ and its midpoint baseline by $K=15t$. Let $r$ be one if the root is included and zero otherwise. Signs in this argument are relative to the true orientation in the token links. Define $F$ as the total mass of root departures and $H$ as the mass of all entries into the root from other pools.

The inequalities below allow $`\gamma=1/(2(L+1)^2)`$ in the matrix diagonal. Set $`e=3L\gamma`$. Work in the original site and leaf coordinates inside the proof. The [column identity](two-real-capacities-for-one-numbered-demand.md#one-real-interval) subtracts any subset of the hits of the required sign from its site literal. The expected square of that difference equals its mean. The loss in a sum of these inequalities is bounded by $`\gamma`$ times the sum of squared coefficient norms. For any one side's site columns this sum is at most $2(30m+13)+L$. To sum both polarities in the root it is at most $`3\cdot43+L`$.

* The four outward prefixes are disjoint. The direction one minus their sum has squared norm five, giving $`F\le1+e`$. The prefix equations give the sums of the actual outside leaves.
* Charging all root choices by site gives $`30-F+H\le43+e`$, so $`H\le14+2e`$.
* Only count hits of each selected group's own sign that stay in their home pool. The selected mass that left home is at most $H+rF+e$, since each of the at most $L$ discarded mover marginals is at least $`-\gamma`$. The kept columns give the lower bound below. Apply the same argument to the opposite choices for the upper bound.

```math
           K-14-r-5e\ \le Y\le\ K+13r+14+r+5e.
```

If the groups include the root and just one ordinary group, and the two orientations agree, every hit of the chosen sign from the pair stays within it apart from root departures. Charging those hits gives the sharper $`29-3e\le Y\le44+3e`$. On **all** groups with one common orientation the original unrestricted column sum gives $`K-e\le Y\le K+13+e`$.

These calculations use the original affine tables after permanent fixing, including the binary exclusions of outward prefixes and their disjoint running sums. No extra row recognized by a heuristic is required. When the query gives the actual integer $Y$, one may drop the error before taking the modular list. For a weighted query below, round only after including the other terms.

### All weights costing fewer than thirty extra terms

In each pool the site coefficients must have one common residue modulo fifteen, because the projected field rows are constant there. A residue outside $0,1,-1$ costs at least one extra term at every site, hence at least thirty. Otherwise choose the signed partial count $Y$ for these residues. Subtract the known additive constant arising from any complements. The remaining query has the form

```math
       Z=Y+15\sum_i d_i x_i,\qquad
       p=\sum_i\max(d_i,0),\quad q=\sum_i\max(-d_i,0).
```

Here $`x_i`$ is the fixed raw literal. A shift $`d_i`$ costs at least $`13|d_i|`$ extra occurrences, since a nonzero shift changes the coefficient from a number of magnitude at most one by $`15d_i`$. Hence $`p+q\le2`$. All moment coordinates of a literal lie between $`-\gamma`$ and $`1+2\gamma`$ from its two squared forms. The additional loss after allowing shifts from $-15q$ to $15p$ is at most $`60\gamma`$. As $`5e+60\gamma<1`$, none of these errors enlarges the integer range by a whole unit.

The candidate list requires $Z=K-r+15z$ for an integer $z$, since the root and its complement both have residue fourteen and every other pool contributes zero. The **entire success pattern** is as follows.

| Groups selected by $Y$ | Exactly the $z$ accepted |
|---|---|
| Root absent | $`-q\le z\le p`$ |
| Root present, with an omitted group or a relative reversal | $`-q\le z\le p+1`$ |
| All groups in one common orientation | $`1-q\le z\le p`$ |

The bounds prove necessity. For sufficiency we can prescribe up to two site bits at either end of each interval. The following placements have at least fourteen sites of each sign in every pool. All designated sites can be permuted within their pool. Choose the bits so that the shift is $-15q$ at the lower end and $15p$ at the upper end.

1. With no root, all-local placement gives $Y=K$.
2. When the root occurs, call its selected sign positive. If an ordinary group is omitted, send one positive root token there and one negative back. Make all the root spares negative. This gives $Y=K-1$. Otherwise use a reversed group for the exchange and make one root spare positive. The exchange costs two and restores one, again giving $K-1$. Complement the placement for $K+14$.
3. With one common orientation on all groups, use all-local placements and set the root spares uniformly to either sign. This gives $K$ and $K+13$.

Each endpoint placement has a real Gram witness, even when its integral residual itself misses the required congruence. Convex combinations of the witnesses supply all intermediate real totals on the same tables, including the stated compatible integers. In particular the third line gives an empty list just when $p=q=0$. This is why it matters that the observation is a real relaxation.

A displayed direction can therefore have an exceptional response on **at most one** of the $`2^{m-1}`$ hidden orientations, after normalizing the root sign. Fixing the algorithm's random coins and following the nonexceptional replies shows probability at most $`B/2^{m-1}`$ of obtaining an exclusion with $B$ adaptive queries under the uniform law. A final untested guess adds at most one more candidate. This is a restriction on observations at a single mark. It does not charge the time to read the raw channels or rule out reading them directly.


## Three ways past this restriction

The [three modes](../experiments/comparing_gram_totals_before_and_after_one_group_is_doubled.py) at `54615c53` take a proposed support and group the order-three columns up to sign. The root is the unique group of size 43. In each block use a tentative orientation fixed by its first column. For each ordinary group compare that orientation with the root's. Let $R$ and $T$ denote their two selected counts.

* **Exactly thirty extra terms.** Test $R+2T=29$ at the wrong mark. This is on the verified list. If the signs agree, $`R+T\ge29-3e`$ and $`T\ge1-5e`$, excluding 29. Otherwise send eight negative tokens of the ordinary pool to the root and fill the resulting ordinary vacancies positively. Calling the selected root sign positive, we have $R=15$ and $T=7$. This proves sufficiency of thirty and the sharp threshold for polynomially many queries at the wrong mark.
* **One off-list query.** Instead test $R+T=28$. Equal signs are excluded. On opposite signs do the same with two departures from the ordinary pool, giving $R=15$ and $T=13$.
* **The honest mark.** The root projection has residue 0 or 13 there, depending on its orientation and the fixed sign. Use $R+T=15$ in the first case and $R+T=58$ in the second. Both are on the corresponding list. Equal signs fail the tighter bound. On opposite signs send one positive root token out and fourteen negative ordinary tokens back. Fill every ordinary vacancy positively, giving $R=14$ and $T=1$. Complement to get 58. This uses the one permitted root exit. The tori can have the local defects allowed by the real screen even when the trial mark itself is honest.

The implementations try the modes without being given the true mark. They validate the group equations for the two modular modes. In the last mode, try a direction found at either mark also at the other, keeping the same numbered representatives. On these inputs the complementary site classes are unchanged. In all modes the final full signed row is verified on the actual tested mark at **both** primes and passed through the original `settle` loop. No guessed phase by itself can discard a solution. The direct row search and all three alternatives run in polynomial time in the written input, on success or refusal. The result leaves open a general way to acquire one bounded integer outside the structured lists.

## Checks

* The [three-pool control](../experiments/check_all_partial_counts_below_thirty_extra_terms.py) enumerates 4,620 distinct arrival and vacancy profiles with a single departure. All 918 tests passed, from 27 signed subcollections and 34 shift patterns, including every possible pattern below the budget. Allowing two departures gives 5,040 profiles and changes ten of the unweighted answers. At the root paired with one ordinary group the wrong mark now permits 14 and 59 in addition to 29 and 44, exactly for opposite signs.
* The same check tests all 128 hidden vectors at eight groups with independent row orders and individual reversals. The four variants including both honest offsets made 3,584 calls in total. The projected tests use the proven bounds and the exhaustive two-pool control. On two genuine shuffled 103-site inputs differing only in the trial, all three methods proposed the same signs. The final wrong-mark list was 14, 29, 44, 59, 74, 89. These data use projected field equations and extrema, without a dense growing Gram run.
* A real call to `gram_screen` fixes fifteen copies of a free bit at the totals $-1,14,16$. The middle succeeds at matrix dimensions two through four by fractional feasibility. All three succeed at dimension two, only the last two at dimension three, and only the middle at dimension four. The large-instance error bound is needed for a conclusion about the returned bits.
* The [numbered check](../experiments/check_anonymous_charges_with_one_root_departure.py) uses the previously proved sparse untyped views for support and actual signed exclusions for projection and recovery. Both three-group sources have 23,684 variables, 229,707 original clauses and 1,655,317 labels. Each of four trials gave 2,628,576 pair observations, 233,493 table scopes, ninety exact destination rows of lengths 43 and 73, and bounds 45 through 58. Among the 103 representatives, 94 were records. The two shuffled cases gave 49 and 51 reversals. The root orientations differ after normalization, so both honest counts were read as 45. Both wrong lists were empty after the bounds. The previous component reader declined on the first trial.
* Every honest word passed every clause. Deleting just collision 130166 or 131156 admits a wrong word. Deleting departure exclusion 130165 permits the two-group value 14 in the token constraints. The literal control still has six failed charge clauses before the local relaxation. At five pools the analogous scores use 486,477 clauses. The eight written miniature tests at 1,130,296 rows passed through the original binary stage. The full growing matrix was not printed.
* [OneDepartureInterval.lean](../lean/OneDepartureInterval.lean) at `73fd9bf5` checked seven declarations with Lean 4.19, `--trust=0 -DwarningAsError=true`. They combine the scaled mass inequalities, round, bound each compatible integer interval, price a single coefficient and check the doubled rejection. They use at most `propext`, `Classical.choice` and `Quot.sound`. The table analysis, existence of the real witnesses, algorithm and query bound are mathematical arguments.
