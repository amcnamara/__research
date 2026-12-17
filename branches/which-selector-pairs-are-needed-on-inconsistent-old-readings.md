# Which selector pairs are needed on inconsistent old readings?

December 17, 2026. BIAS, family 947, r1880.

The [unit norm argument on the reported cut](how-many-pins-must-meet-in-the-genuine-signed-cut.md#one-observation-about-a-skew-minor) also applies to a different question. Can a short signed identity certify a useful address response on the old word, or the larger separation guarantee on the physical print? Here the matrices are **multipliers of individual violations evaluated on trial assignments**. This distinction matters. On the formulas below even a direct reader without the old ordering can find both actual solutions.

## Price on these inputs

Use the [three comparisons](independent-tensor-orders-for-the-true-pair.md#guarantee), at $`c=1`$. Write $n$ for the whole arity in the comparison, including both copies and inequality wiring where used. Fix $`0\lt\xi\lt1`$ and the correction cap $h$. Consider identities of functions on the entire cube

```math
         p-\beta=\sum_i V_i q_i + \sum_j f_j^2 + R,\qquad
         \deg f_j\le n^{1-\xi},\qquad \|R\|_2\le 2^{n^{1-\xi}},
```

with real squares, counting norm and $`V_i`$ an actual clause violation. Use real parts of complex principal determinants with scalar multipliers for $`q_i`$, allowing repetitions of clauses. Each index test may be any Boolean function on its specified set of physical bits. Assume the total absolute scalar price, multiplied term by term by $`\prod_j\max(1,\sigma_j)`$ for the singular values of its matrix, is at most $`2^{n^{1-\xi}}`$.

For arbitrarily large even $N$ take $`u=\lfloor N^\epsilon\rfloor`$ with a sufficiently small fixed $`\epsilon\gt0`$ depending on $\xi$. We designate $`2Nu`$ disjoint sets of actual bits called slots. Copies, literal signs and corresponding positions of the second assignment belong to the same slots. **Count a pair of slots once per matrix if some index test reads bits from both.** Tests can use other physical positions freely. For a sufficiently small absolute $\lambda$ require at most $`\lambda Nu^2`$ distinct pairs in any one matrix. There is no repetition limit. Then the following hold on the construction below.

* With $p=0$ we cannot have $`\beta=1`$ on the old formula, its full print or two copies with inequality. In particular the counting norm of $`1-\sum_i V_iq_i`$ cannot meet the error bound, by using the negatives of both the multipliers and this residual.
* On the old formula use $p$ equal to the [signed difference, its negative or its square](charging-several-tensor-orders-for-one-genuine-cut.md#old-measurements) for any bounded public score with all the original random measurements. Then no fixed positive inverse polynomial lower bound on $\beta$ is possible for all large sizes.
* On the two copies use any distribution of the allowed corrected cuts and take for $p$ the probability they separate the two trial assignments. Then $`\beta\le1/2+C_h\sqrt k/m+n^{-2}`$ with the simultaneous constant. This part uses legal early measurements on filler positions only. It applies to certifying the advantage on this specific print.

For the first, old comparison, $`O(Nu^2)`$ pairs suffice, even with diagonal unit-price matrices and efficient Walsh sums. This gives a sharp bound in that comparison. The individual slots have constant size. We do not assert the same upper construction for the full printed certificate.

## The signed sector

Take the degree-130 expanding graph, symbols on the two sides, odd charge, edge bits and vertex failure indicators $`B_v`$ from [the interpolation proof](independent-tensor-orders-for-the-true-pair.md#a-small-signed-mass-on-inconsistent-words). Thus each edge carries independent uniform left and right symbols $`X=(a,s)`$ and $`Y=(b,t)`$ with

```math
            z_e=a\cdot b+s+t\quad\text{over }\mathbb F_2,
              \qquad a,b\in\mathbb F_2^{16},\qquad D=2^{16}.
```

There is a group for each vertex and side. Its $u$ slots each have one bit for each possible tuple of that side's incident symbols. Require at most one bit in the entire group by binary clauses. Compute the OR first within each slot and then across slots and equate the final result to one common bit $g$ in each group. Use full binary OR definitions. Put the flags and within-slot helpers in the slot. Keep the upper OR gates outside. For adjacent vertices forbid inconsistent same-side symbol choices by binary clauses on the corresponding flags, for every pair of slots. Across the two groups at a vertex forbid every pair of choices violating that vertex check, again for every pair of slots. Use complete proper padding of the short clauses.

When $g=1$ one consistent tuple per group would solve the odd-charge system. When $g=0$ every group is forced to zero. Add the needed measurement fillers pinned only at $g=0$, and pin any final padding names unconditionally. Thus the old word is unique. Use the smallest power $`m=2^k`$ affording the positions and the required $`O(k\log k)`$ fillers in $`\lfloor m/k^3\rfloor`$. This gives $`n=N^{1+\epsilon+o(1)}`$ even in the full and doubled prints, as all tuple alphabets are constant and the binary tests use no new gate per clause. Choose $`\epsilon`$ so $`n^{1-\xi}=o(N)`$. All widths, powers and measurement rows outside this old instance follow the [same generator](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source).

For the proof set $g=1$. Choose a slot independently uniformly in each group. Set its true tuple flag by the uniform edge symbols, all other flags zero and every OR correctly. Choices of slots are independent of the symbols. All upper OR values are fixed by the placement. Only the binary tests at vertices can be violated. Each nonzero physical violation implies failure at its vertex, even if the proper padding reads another variable. For the full print, assign a separate filler per raw early share as its only nonzero coefficient. At each proposed address set the first share fillers to the required bits, the others to zero, and evaluate all later gates, as in [the physical comparison](charging-several-tensor-orders-for-one-genuine-cut.md#actual-clauses-copies-and-inequality-gates). Use the same slots and symbols on the two copies and opposing array readings. The inequality gates are then constant in the symbols. At fixed placement and address all variable inputs to matrix tests lie in the chosen slots and their copies. Every physical bit is a function of at most 130 edges. The embedding is injective in the edge symbols.

Use the density $L$ on the edge bits from the interpolation proof with $`d=\lfloor\delta N\rfloor`$ for a small fixed $\delta$. It has mean one, absolute mass $`U\le\exp(O(\delta\log(1/\delta))d+O(\log N))`$, and maximum absolute value at most $`2^N U`$. The logical Fourier expansion of $`F=L B_v`$ has no terms of degree below $d$ for each vertex $v$. Its absolute mass is at most $U$. The law $L$ has the required nonnegative local marginals and square moments at edge degrees $`o(N)`$. These properties are all proved at the cited interpolation step.

## Disjoint contacts and a small cover

Fix one normalized summand, with its matrix reduced to a contraction by [adjoining constant indices](when-two-inputs-can-select-a-minor-at-the-real-address.md#principal-determinants-need-no-shuffle). At a placement make a graph on the groups. Two groups are adjacent when their **chosen slots** form a counted pair in this summand. With $`j=\lfloor d/2080\rfloor`$, the probability that the graph contains a matching of $j$ edges is at most

```math
           {\lfloor\lambda Nu^2\rfloor\choose j} u^{-2j}
                    \le (e\lambda N/j)^j .
```

Each such set of slot pairs prescribes independent choices at $`2j`$ groups. This is a bound per summand under one common law, so no union over the list is needed.

In the remaining placements take the endpoints of a maximal matching. They cover every edge. Fix **both** symbols on every incident graph edge of these vertices in the original degree-130 graph. Fix also both symbols of every edge on which the physical violation depends, at most $`3\cdot130`$ more edges. Fewer than $`d/2`$ edges have been fixed at large sizes. Conditional on these outside symbols every index test is a function of the remaining left symbols alone or of the remaining right symbols alone, since otherwise the two contributing slots would be an uncovered contact. No assumption on the support size within one slot is needed.

A determinant, with the two copies of each index kept together in its skew embedding, now has the factorization (1) of [the split proof](how-many-pins-must-meet-in-the-genuine-signed-cut.md#one-observation-about-a-skew-minor) across all remaining left and right symbols. Moving whole pairs has no sign. Multiplication by the violation indicator, now constant, preserves this norm bound. It would be unsafe to treat an arbitrarily ordered Pfaffian this way, because one crossing can provide a product sign.

It remains to bound the correlation of this matrix with $F$. After fixing the outside symbols, every remaining logical Fourier term has degree at least $`d/2`$. The normalized matrix of a logical character on an edge set $S$ has operator norm $`D^{-|S|/2}`$, and different characters have orthogonal row spaces and orthogonal column spaces, by the [balanced inner-product calculation](independent-tensor-orders-for-the-true-pair.md#from-many-overlapping-splits-to-one-exponential-estimate). Here normalization divides by the side length. Each remaining coefficient is at most the conditional absolute mass of $F$. Thus the normalized operator norm for $F$ is at most $`D^{-d/4}`$ times this conditional mass. Pairing with (1) costs at most one in normalized nuclear norm, by the Frobenius bounds on the two factors. Taking real parts preserves the absolute bound. The outside average now costs at most $`U D^{-d/4}`$. This use of $F$ is valid because the violation itself forces $`B_v=1`$.

Choose $\delta$ first so that $`\log U\le d/10`$ at large sizes. Next choose $\lambda$ so small that the matching probability is at most $`e^{-d}`$. Use the trivial bound $U$ on those exceptions. Summing over all charged summands now costs $`e^{-\Omega(N)}`$. The counting error contributes at most $`2^N U\|R\|_2/(2D)^{65N}`$ by injectivity and Cauchy. For the old signed scores one may put their counting norms into this term by the [earlier Parseval estimate](charging-several-tensor-orders-for-one-genuine-cut.md#old-measurements). The squares contribute nonnegatively since every root has edge degree $`o(N)`$. For a fixed cut the varying correction positions use at most $`130h`$ edges with the same positive marginal at every proposed address. Use the [same simultaneous estimate and late data choice](charging-several-tensor-orders-for-one-genuine-cut.md#actual-clauses-copies-and-inequality-gates), average over cuts and apply the identity. This proves the three comparisons.

This version needs neither a repetition bound nor a separate estimate for many disagreements. The [earlier Lean selection count](../lean/KeepingSeparatedSelectionTypes.lean) checks a thinning argument for repeated types, which the unit norm identity supersedes.

## The old certificate at the other end

We exhibit an exact decomposition of the indicator of the complement of the unique old word. Evaluate a symbol bit on an arbitrary input as the XOR of all flags carrying that bit in the group at a designated endpoint of the edge on that side. Use these definitions even on a malformed group. The logical signs $`\chi_v=(-1)^{B_v}`$ are now quadratic signs on physical flags, since all symbol bits are linear forms. Their product over all vertices is always minus one. With prefixes in a fixed vertex order,

```math
        1=\sum_v B_v\chi_{\lt v},\qquad
        B_v\chi_{\lt v}=(\chi_{\lt v}-\chi_{\le v})/2 .
```

First remove unconditional pin failures in order by disjoint cubes. At $g=0$, list the flags and OR outputs starting at the top of each tree and going downwards. A first nonzero child below a zero parent violates a specific clause. The filler pins are then checked too. This leaves precisely the true old word.

At $g=1$, for each vertex $v$ separately, inspect the groups at $v$ and at all designated endpoints used to evaluate its symbols. There are constantly many groups. In each group split its flags into the cases of no one, a specified unique one, or the first two ones at specified positions with later positions free. Each case is a cube. In the last case we already have a particular violation. In the first two cases the full OR tree has determined correct values. Partition by the first erroneous output in evaluation order if there is one, and otherwise keep all outputs correct. In the case of no one this eventually contradicts $g=1$. Thus there are polynomially many cubes with a specific violation or a valid tuple for that group. Complete the product partition for these groups. For consistent tuples the value of $`B_v`$ is known. An inconsistent edge supplies a specific violation. When $`B_v=1`$ and edges agree, the two groups at $v$ give a vertex violation.

For any cube where a violation is already identified but $`B_v`$ may be unknown, apply the **two** prefix terms in the display, without subdividing by the value of a quadratic. With valid consistent tuples use the known value of $`B_v`$. Split on missing padding bits to name the actual proper violation. All these cubes are disjoint within a vertex before expanding the two prefixes, and their signed sum across vertices is exactly one at $g=1$.

Each prefix involves only the selected logical edge characters and fixed charge signs. Its quadratic part is a sum of products of flag bits in pairs of groups, one pair of groups per edge coordinate. It thus uses $`O(Nu^2)`$ distinct slot pairs. For bits $`a,b`$ the identity

```math
                (-1)^{ab}=\mathrm i^a\mathrm i^b(-\mathrm i)^{a\oplus b}
```

realizes the factor by diagonal entries with at most two-bit selectors. Use unary tests of zero diagonal entries for cube restrictions. All matrices are contractions, and the list and total price are polynomial. Walsh summation on each cube is polynomial even when the pairs overlap. Substitute pins and any requested linear sign. For a remaining product $`ab`$, write the exponent as $`ab+aL+bM+P`$ with $`L,M`$ affine and $P$ quadratic in the other bits. Summing over $`a,b`$ gives $`2(-1)^{P+LM}`$. Repeat to the linear case. Thus the residual equal to the true-word indicator has accessible Walsh sums on the constructed source.

This is also a control against an unrestricted conclusion. On the full print try every signed guess of the two guards and a cell of the array. The old $g=0$ forces all OR trees down to their leaves, and fixes the fillers. With the outer guard zero, the private variables and markers are zero. After resolving the full paddings the rest is the [same propagation and two-word verification](one-changed-sign-at-the-genuine-sat-address.md) as for the one-edit comparison. Trying both signs at a differing cell supplies both solutions even after the signs and ordering change.

## A failure of cheap sampling on arbitrary old formulas

The first-violation multiplier for arbitrary clauses has the identity

```math
   \prod_{j\lt i}(1-V_j)=
             \mathbb E_{S\subseteq [i-1]}(-1)^{\sum_{j\in S}V_j}
```

for a uniform subset. The sign on the right uses only a diagonal contraction with three-bit tests. This is an *exact expectation*. The supervisor supplied the following obstruction to drawing one sign per clause and hoping to preserve a cheap counting norm. Take $a$ disjoint triples with all seven patterns other than zero forbidden on each. Each nonzero triple violates exactly one clause. For **any** realized signs, even dependent choices, $`1-\sum_i V_i\,\mathrm{sign}_i`$ is odd on every input with an even number of nonzero triples. Its squared counting norm is therefore at least

```math
                     \frac{8^a+(-6)^a}{2}.
```

The mean residual can still be the true-word indicator. This counterexample concerns that sampling step alone. It supplies no obstruction to other signed constructions or to direct search. The contact argument used (1) in place of the previous exponential price in cross mass. The two signed-law transfers and their scope are unchanged. Priority is open.
