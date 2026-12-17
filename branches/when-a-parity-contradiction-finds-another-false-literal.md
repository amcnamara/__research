# When a parity contradiction finds another false literal

**A restricted search result for [BIAS](../OBLIGATIONS.md#claims).** On the generating side of the genuine pair, one can spend a dimension of signed clause rank at each inconsistent parity test. A contradiction involving many variables can cost very few decisions. The reader sees only the old signed clauses until it verifies the recovered word. It uses neither an order for [diagonal recovery](reading-the-hidden-diagonal-without-guessing-every-order.md) nor a condition on clause overlaps.

Let $C$ have one binary row per old proper ternary clause, with one column per signed literal, and let $n$ be the number of variables. Put $`k=\mathrm{rank}(C)-n`$ and let $D$ be the maximum number of clauses using any **one literal**. This $k$ denotes surplus, independent of the measurement width. Below, $b$ is a cap on the number of genuine branch points in reducing a single contradiction. With a path respecting those caps the search takes

```math
                2^{O(kD+kb\log(2D))}\mathrm{poly}(\text{input length})                 \qquad (1)
```

bit operations and polynomial space. Alternatively count the actual total number of such decisions over the path in place of $`kb`$. It is sufficient to bound the number of distant pairs in each minimum contradiction by $b$, but this can greatly overstate the cost. Only a fixed logarithmic exponent in (1), or an explicit polynomial truncation of the work, is allowed in a uniform polynomial caller.

## A hidden space, and how to spend it

Use the [signed rank argument](using-the-signed-clause-rank-at-the-genuine-address.md#where-the-excess-rank-lives). On a unique old word reorder columns in the proof only, as $`C=[T\ F]`$ for true and false literals. Each variable has a **critical clause**, a row satisfied only by its literal, by flipping that variable. Thus $T$ has full column rank. The row space $W$ of $C$ contains a $k$-dimensional subspace $E$ of rows supported only on false literals, namely its entire kernel under restriction to the true columns.

For each variable choose a critical clause and put the two false entries in row $i$ of $U$. Clearing each input row's true entries by these chosen rows gives generators of $E$ of weight at most six. Hence their combined support $S$ has size $`s\le 6k`$ by taking a basis. The set $E$ and its support do not depend on which critical clauses were used. Outside $S$ the directed graph of $U$ has no cycle by the earlier shortest-cycle flip.

The search keeps a set $A$ of anchors with assigned signs and a larger set $K$ of assigned sites. Start empty. The anchors are the union of supports of the false rows obtained so far. At a node guess any still unassigned sites in clauses meeting $A$. Retain all previous assignments and reject a completely falsified clause. Thus $K$ now includes every site in every clause meeting $A$. Call the remaining sites distant. At most $`4D`$ new neighbors per anchor can be needed over an entire path.

Introduce a bit $`z_\ell`$ per signed literal. Use the side bit of the **assigned false literal** at each known site. Demand

```math
\begin{aligned}
  Cz&=0,\\[0pt]
  z_{\mathrm{false}(i)}&=0 && (i\in A),\\[0pt]
  z_{\mathrm{false}(i)}&=1 && (i\in K\setminus A),\\[0pt]
  z_{i,+}+z_{i,-}&=1 && (i\notin K).
\end{aligned}
```

If consistent, take any solution and make the zero side true at each distant site. Keep the guessed bits. Clauses meeting $A$ were checked in full. Any other clause falsified by the word would have three ones in its equation in $`Cz=0`$, impossible. Verify the whole word in all cases.

Otherwise take a binary contradiction. Its side equations sum to a row $`w\in W`$. It consists of some assigned false literals and both signs at each site of a set $P$ of distant pairs. Counting a pair once, the number of its chosen side equations **outside** $A$ is odd.

At each site of $P$, try a critical clause, recording that the site satisfies the clause and that its two partners do not. Discard conflicting guesses. On a correct path add all these rows to $w$. One true entry disappears at each pair. All additions contribute exactly two false entries outside $A$, because a distant site occurs in no clause touching $A$. The result is supported on false literals and has **odd weight outside** $A$. It belongs to $E$ and is independent of all preceding results. Enlarge $A$ by its support and repeat.

On a path following the unique word, all critical choices are available and at most $k$ contradictions can occur. Equally, once $k$ independent results are present another contradiction would violate the dimension bound. Abort a branch trying to exceed either $k$ reductions or $`6k`$ anchors. This proof uses the old unique word only to follow one path.
## Finding a small contradiction

Gaussian elimination gives a basis of the side combinations that are in $W$. On a correct path its size is at most $`7k`$. Indeed project $W$ modulo the span of the $n$ independent side equations. The image has rank equal to that of the matrix with column $`T_i`$ on $K$ and column $`T_i+F_i`$ elsewhere. To see this, delete the false column on an assigned site and add the two columns on a distant site. The kernel on the ambient row space consists precisely of the side equations and their combinations.

Write $`F=TU+Z`$, where $Z$ is supported in columns $S$. Zero the columns of $U$ in $`S\cup K`$ to get $`U_0`$. In a topological order this is strictly upper triangular. The projected matrix equals $`T(I+U_0)`$ except in columns $S$, so has rank at least $`n-s`$. Thus the side combinations in $W$ have dimension at most $`k+s`$. Reject above $`7k`$, and enumerate all combinations of this basis to minimize $`|P|`$ subject to odd right side. Exponential work in $k$ is charged once per node, not multiplied along a path. Without this minimization even one contradiction from elimination suffices for progress.

Within a contradiction, an option at $`i\in P`$ is a row on that variable whose sole-hit assignment agrees with the current partial word. Before each choice, propagate units in the original clauses, rejecting a conflict. If all three sites of some option already have the required signs, take that one. Otherwise choose a site with fewest options, preferring assigned sites at a tie. Use a fixed input order to break remaining ties. A site with no option closes the branch. Charge one decision only for a list of length at least two, then try its members up to the budget. The number of children is at most $`2D`$. A single option cannot eliminate a correct path. Forced assignments remain available on later calls. The total guess cost for new neighbors is at most $`24kD`$ bits. The path length between charges is polynomial, giving (1) by depth first search. A negative surplus cannot occur on a unique input. A caller can decline on a negative surplus or an unused variable and handle the empty case directly. Cap the budgets and reject on exhaustion even off promise.

This uses the critical-clause graph of [Jiang and Cai, July 2026 version 1, Section 2.1](https://arxiv.org/pdf/2607.10697v1#page=3). Their placement analysis bounds guesses for a run through the variables. Here a local guess occurs in a sum of critical rows chosen by a parity contradiction. The quantity limiting the number of sums is the rank of $E$. The running-time analysis above does not rely on the PPSZ exponent.

## A long minimum with two decisions

Here is a proper family with $`k=2`$, $`D\le6`$ and arbitrarily many distant pairs required at the second step. Use three base bits forced false by the seven ternaries forbidding all other words. Add two bits at each level $`0,\ldots,m-1`$, where $`m\ge3`$. Force each new bit false by a clause with its negative and the two positive bits of the preceding level, using the first two base bits at level zero. Call the first bit at level $t$ the guard $`g_t`$.

Use three separate chains of length $m$. Write the clauses within each chain as

```math
                 (\neg x_t,\ x_{t+1},\ g_t),\qquad 1\le t\lt m .
```

Use one more copy of the seven base clauses on the three chains. Replace a positive occurrence by the first bit of its chain and a negative occurrence by the negative last bit. The unique solution is all zero. Indeed all guards are false, so each chain is nondecreasing. A rising chain would make both signs unavailable. Replacing a rising chain by either constant could then only help the terminal clauses, contradicting uniqueness of the three-bit pin.

The rank surplus of each pin is one. For the second pin the positive first and negative last literals are distinct columns and the rank is still four. Every forcing row adds its own negative column. Each chain link has a negative column at a nonterminal bit used in no other row. Thus the total signed rank is $`n+2`$ with $`n=5m+3`$.

In a paired combination at the first test, each selected link forces both its adjacent sites to be paired, and each selected chain site forces the whole chain, since every interior sign occurs in just one link. With no selected chain, the guards and their partners cannot supply a pair, working downwards from the last level. Each single base pair is available by subtracting two pin rows. Hence the first minimum has one pair in the base. Its truthful critical clause is a pin row forcing the other two base literals false. This anchors the three base sites. The first reduction in the implementation propagates before selecting that clause. There are no initial units. Next only the level-zero neighbors are additionally assigned, both false on the correct path.
Let $u$ be the number of chains selected by the new side combination and $`\epsilon=u\bmod 2`$. A selected chain contributes all $m$ sites and all its link rows. At a distant guard level $`t\ge1`$ let $`v_t`$ be the two indicators of chosen forcing rows, and $`s_t`$ their binary sum. These are the paired-site indicators because the negative signs occur only on those rows. Both sites of the next level use the same two preceding bits. Matching the positive signs therefore forces

```math
        v_t=(\epsilon+s_{t+1},\ s_{t+1}),\qquad s_m=0 .
```

The two false sites at level zero contribute equal bits $`s_1`$, hence even parity. The base contributes nothing to the right side. If $u$ is even then every $`v_t`$ vanishes and the right side is even. If $u$ is odd, exactly one pair occurs at each distant guard level and the right side is odd. A single selected chain is feasible since the terminal pin spans the sum of its two terminal signs. Use the indicated links and forcing rows, stopping before level zero. The minimum is consequently $`2m-1`$.

Yet two decisions suffice on the second reduction. Unit propagation fixes all guard levels, and each paired level site has a fully determined critical clause. Among the paired chain sites the interior sites have two options each while each endpoint has more. At the first selected interior site $i$ the correct choice uses its outgoing link, fixing both $`x_i`$ and $`x_{i+1}`$ false. This propagates backwards through the prefix. The last assigned false site before the terminal has just its outgoing option, advancing the prefix for free. At the terminal, choosing its critical pin row completes the sum, with at most one further decision. For this chosen chain the side sum is the sum of all its links, the forcing rows at its selected levels and the two terminal signs. Adding the critical rows cancels the links and the forcing rows. The remaining two terminal signs plus the critical pin row leave precisely the three positive first bits. This spends the second dimension.

## What the reader returned

[The experiment](../experiments/reducing_a_measured_contradiction_at_the_distant_pairs.py) at `4bf8cb8e6` exercised 384 small old formulas. Direct enumeration found 166 unsatisfiable, 181 unique and 37 with more than one word. Every unique one was recovered. Every returned word passed verification. The solver also recovered all three [isolated overlap controls](choosing-several-binary-targets-at-the-genuine-address.md) with 1, 4 and 26 overlapping pairs respectively, using one distant pair and then none.

Across 96 polarity and permutation trials on the three chains, the second reduction used exactly two decisions. Following name order without unit propagation had exhausted 300,000 local trials in a draft test at length 28. Processing forced choices first is material. With length 50, 253 old names and 261 clauses, two fresh labelings each gave 1 then 99 distant pairs, using 154 and 155 local hit trials respectively. A hard cap of 98 pairs prevented success on both. This is a width requirement for this minimum-contradiction procedure, even though the word is easy from the construction.

The two recovered words forecast 24 and 8 with fresh measurements. In each case both actual endpoints verified on all 7,133,156 signed clauses on 1,740,700 relabeled names. Both forecasts have the same three low bits. The [reduced test](../experiments/choosing_several_right_sides_at_the_genuine_address.py) used the generation map to condition a uniform loop parity on separating the predicted high difference, scoring one at truth versus $`9/16`$ averaged over all 32 replacements. It does not read the remaining two bits from those loops.

Generally use [the generating side comparison](recovering-the-old-word-from-shifted-address-pairs.md). At success, predict the full address of the verified word, then score equality against a proposed address. At failure give every proposal zero. With $t$ measured bits this gives signed gap $`1-2^{-t}`$ on unique sources covered deterministically by the budget. The solver sees no true assignment, and the old instance is available in the reduction. This does not give a reader of arbitrary anonymous prints or a polynomial cap with positive gap on all old sources.

[`ReducingDistantPairs.progress`](../lean/ReducingDistantPairs.lean) checks the row addition, odd weight outside the anchors and strict progress given the critical and contradiction rows. The existence arguments, clocks and measurements above are mathematical or executable checks. The signed archive builds with Lean 4.19.0, Mathlib `c44e0c8ee` and `lean -t 0 ReducingDistantPairs.lean` with dependencies on the search path. The declaration uses `propext`, `Classical.choice` and `Quot.sound`.
