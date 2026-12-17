# How two hidden literals shorten the address search

**A positive step for [BIAS](../OBLIGATIONS.md#claims).** Keep the old signed ternaries, the visible program and the minimum remaining rank hypothesis of [the deletion test](which-hidden-clauses-survive-the-visible-choices.md). Suppose each clause outside the program touches at least one visible variable. There is a deterministic reader taking $`2^{O(w)}\mathrm{poly}(L)`$ bit operations, where $L$ includes the explicit program and $w$ is the maximum intersection dimension defined below. There is **no charge for the number of crossing targets**. For independent visible blocks one may even use the minimum width over trees without being supplied a tree.

The earlier compression can actually keep exponentially many prefixes on unique inputs of width two. At 90 old positions the new reader kept two per state where that compression kept 2,048. No width or remaining rank bound on arbitrary unique inputs is established.

## The two ranks

Let $U$ be the hidden variables and $`u=|U|`$. The other variables are visible. The ordered program checks some old clauses on visible variables, reading each variable once, possibly in blocks with an explicit choice list. The remaining clauses form the list. All calculations are binary.

On setting the visible variables, a list row is active if no visible literal hits it. It then requires a hit on its hidden literals. An active empty row is a failure. Keep the signed row $`b_j`$ of hidden literals on row $j$, and its unsigned image $`m_j`$ obtained by adding opposite entries. These row vectors are fixed before choosing the active set. The hypothesis on a uniquely satisfiable input is

```math
              \dim\langle b_j:j\text{ active at truth}\rangle=u.        \qquad (1)
```

Two facts from the [unsigned determinant proof](a-rank-test-on-the-columns-left-by-an-old-clause-reader.md#interface-and-contraction) will be useful.

* At truth, for each hidden $i$ there is an active row $`p_i`$ with its literal as sole hit, by flipping $i$. Under (1) these rows form a basis. **Each active signed row is the sum of the chosen rows at its true literals**, since the restriction to true columns is the identity on this basis.
* At truth and under (1) the unsigned active rank is also $u$. Conversely, if both ranks on any visible choice equal $u$ and there are no active empty rows, the choice extends to a solution of the list. Indeed choose row coordinates for the signed columns and expand the determinant of the unsigned columns into choices of signs. A nonzero determinant term spans all signed columns, ensuring a hit in every active row. In the first direction there is exactly one nonzero term by uniqueness and the critical rows. In the converse only existence is needed. This converse works also after pinning additional hidden sites, with $u$ decreased accordingly.

Require unsigned rank $u$ on the full list. Map each row unit $`e_j`$ to its class modulo the **column** space of the full unsigned matrix. Attach this vector to every block having a visible variable in the row, irrespective of its allowed choices. At a cut let $P$ and $Q$ be the spans attached to the two parts and write $`w_0=\dim(P\cap Q)`$. This uses all visible occurrences, including those forced false in a particular program. The maximum over cuts is $w$.

## Which rows cross?

Partition the list by visible names into left-only rows $I$, right-only rows $J$ and mixed rows $K$. Let $`r(F)`$ denote the rank of the unsigned **rows** on any subset $F$. Since the unsigned columns are independent, their span intersects the coordinate space of $`I\cup K`$ in dimension $`u-r(J)`$, by restricting to the complementary coordinates. Applying the same argument on the right gives

```math
\begin{aligned}
 w_0 &= |K|-u+r(I)+r(J),\\[0pt]
 s   &= |K|-u+r(I\cup J)\le w_0 .
\end{aligned}                                                          \qquad (2)
```

A mixed row independent of all the other rows must be active to attain unsigned rank $u$. At most $`2s`$ mixed rows remain optional. To see this, regard each weight-two unsigned row of $`I\cup J`$ as an edge on hidden names and each weight-one row as an edge to a common ground. Modulo that span, units are zero in the component of ground. Other units are identified within each connected component and the different remaining classes are independent, by summing along paths and testing component parities. Each mixed row has weight at most one. The zero images and all repetitions beyond the first in each nonzero class total $s$. Counting all rows in repeated classes costs at most $`2s`$.

At a program state group prefixes by which optional mixed rows they hit. Require all mandatory rows to be missed. Enumerate a predicted set $M$ of active mixed rows containing all mandatory rows, none hit by the prefix. This information will preserve mixed-row status for the same suffix. Assign $M$ to the left. Define

```math
      A=\langle m_j:j\in I\cup M\rangle,\qquad
      B=\langle m_j:j\in J\rangle .
```

Require $`\dim(A+B)=u`$. Thus $`\dim(A\cap B)\le w_0`$ by (2).

## Pinning only at this cut

Let $Z$ be the union of supports of vectors of weight at most two in $`A\cap B`$. A basis for their span chosen among them gives $`|Z|\le 2w_0`$. This set is public for each guess of $M$. Assign its values in all ways. The pins are local to the compression. They do not accumulate along a path.

To see why they suffice, work at the true choices. Give each hidden index $i$ the side owning its chosen $`p_i`$. In every active left row, **every true index owned on the right lies in** $Z$.

* For a single true index $i$ the row is $`p_i`$. Its unsigned image is on both sides and has weight at most two with a one at $i$.
* For two true indices $i,j$ with $i$ on the right and $j$ on the left, subtract $`p_j`$ from the row and use the same argument for $`p_i`$.
* If both are on the right, the whole row is in the right span by (1). Its unsigned image contains both positions and is in the intersection.

The right-side statement is symmetric. Delete the rows hit by the guessed pins and erase their false occurrences. With the correct pins, every remaining active row has its true indices on its own side. For each unpinned variable its chosen row survives. Consequently each side's remaining signed span is exactly that of the projected chosen rows for its own remaining indices. Their true restriction still gives units. The union has both ranks $`u-|Z|`$ by the determinant argument again, because fixing true pins preserves uniqueness. In particular **the two unsigned spans now add directly** and each side's signed and unsigned ranks agree.

For each guess, let $`A',B'`$ be the unsigned available spans after this pin operation, including even rows a side might hit visibly, still assigning mixed rows as specified. Require full sum. Their intersection has dimension at most $`w_0+|Z|`$, by the bounds on the original dimensions. For a given prefix take its active projected left unsigned span $S$. Reject any active left empty row or disagreement between signed and unsigned left rank. Require $`S+B'`$ to be full. At fixed mixed information, pins and dimension of $S$, retain prefixes by the [exterior representatives](a-rank-test-on-the-columns-left-by-an-old-clause-reader.md#what-crosses-a-cut) of $`S\cap B'`$ in $`A'\cap B'`$. These are a linear basis of the vectors of maximal minors, retaining the original words. Pool all retained prefixes. The number retained per state and all processing costs per candidate are $`2^{O(w)}`$ times a polynomial.

Indeed, for the true suffix with active projected span $T$, we need $`S+T`$ full. This is equivalent to $`(S\cap B')+T=B'`$. A basis of $`S\cap B'`$ completes with fixed vectors of $T$ to a nonzero determinant, a linear functional of those minors. Some retained prefix therefore still works for this test. Since its rank did not change, the sum remains direct. Signed rank on the union is at least the unsigned rank and at most the sum of the two signed ranks. These bounds coincide. The pins and the determinant converse therefore give a satisfying word with the same suffix. Under uniqueness it must use the true prefix.

At each step extend stored prefixes by every legal transition and compress, beginning with the empty prefix. By induction the true visible choices survive. At the end use the original active rows for the retained words. Require both ranks $u$ and no empty row, then mark one positive part at a time in the unsigned determinant, as in the deletion test. Verify the resulting word against all old clauses.

## Acquiring the cuts

For independent explicit blocks there is also a tree algorithm. Store words for a subtree at the cut separating it from its complement. At an internal node combine all pairs of retained child words and compress as above. The proof at a cut used only interchangeability with the same outside choices. Thus induction from the leaves applies. The same holds with local constraints between block choices if one also records, on each crossing constraint, whether the inside already satisfies it. For this variant take constraints that are disjunctions of local predicates. Count each such crossing by one additional unit of width. In particular a program can instead keep its given order and state as above without translating its transitions into constraints.

To find a tree, use as cut function $f$ the projected intersection dimension plus that optional count of crossing constraints. It is symmetric, nonnegative, integer, zero at the empty set and submodular. The dimension is the sum of the span ranks on a subset and its complement minus the total rank. Each crossing indicator is the sum of the indicators of meeting the support from either side minus one for a nonempty support. Each constituent rank or meeting function is submodular. Evaluation takes polynomial time.

Grant [Oum and Seymour as stated by Korhonen and Oum, February 6, 2026 v2, Theorem 5.3](https://arxiv.org/pdf/2601.04756v2#page=9). This version allows arbitrary singleton widths. To test a bound $b$, first decline if any singleton exceeds $b$. For two or more blocks the approximation then either certifies branch-width above $b$ or returns a tree of width at most $`4b`$ in $`2^{O(b)}\mathrm{poly}(L)`$ time, including polynomial submodular minimization. Root by subdividing one edge. A single block can be tried directly. Thus small optimal width is enough once the hidden set, block and constraint descriptions are computable. This application does not require the exact decomposition algorithm. The signed executable uses a given order.

For a polynomial clock, bound program size, preprocessing and all width parameters before expansion, requiring $w$ or $b$ at most a fixed multiple of log input length. Decline outside budget. On the generating side compute the actual measured address from the verified word and use equality against the proposal. On covered unique inputs the [signed gap](recovering-the-old-word-from-shifted-address-pairs.md) is $`1-2^{-t}`$ for $t$ measured bits. Score zero on all proposals on failure. This yields no general anonymous reader.

## What survives if a whole clause can be hidden

Allow an additional fixed set $F$ of wholly hidden rows. The following weaker cost is independent of the number of crossing targets too. Use $P,Q$ as before, projecting in the space of all rows including $F$. Then

```math
             w_0=|K|-u+r(F\cup I)+r(F\cup J)-r(F).
```

The formula follows by restricting to complements as in (2), subtracting the dimension of the sum on the rows outside $F$. Also $`|K|-u+r(F\cup I\cup J)\le w_0`$. At most this many mixed rows can be deleted, or full unsigned rank is impossible. Enumerate them and how they were hit on the left, requiring all others missed. This costs $`L^{O(1+w_0)}`$ including zero width.

Give the active mixed rows to the left, and include $F$ on **both** sides. Do not pin. Check agreement of signed and unsigned rank on $F$ and on each candidate's active left side. On the true path, the intersection of active unsigned spaces modulo the unsigned span of $F$ has dimension at most $`w_0`$ by the same rank sum. The signed intersection projects isomorphically to this unsigned intersection, since the combined active signed span projects injectively by (1) and full unsigned rank.

In the basis $`p_i`$, assign indices to the side of their chosen row, assigning common rows arbitrarily. The signed intersection is generated by the right-index parts of the left rows and the left-index parts of the right rows. Subtracting a row's own-side part shows membership. Conversely, split an intersection element by the two index sets and use its expansion from the opposite side for each part. Modulo the signed span of $F$ each generator can be represented by a signed vector on at most three names. Indeed the row itself has at most three true indices. An empty part gives zero, the whole row is already short, and a single index gives $`p_i`$. A proper two-index part of a three-index row equals the complementary single index modulo the common span, since such a row lies in $F$.

Enumerate up to $`w_0`$ short vectors as a basis supplement to the common signed span for the intersection. Require this guessed span to project injectively and to lie in the active signed left span. For the successful guess it also lies on the true right. Quotient its unsigned image out of both available spaces and apply the same exterior compression with fixed active left rank, now without pins. The available intersection after quotient has dimension at most $`w_0`$. Full sum with the true suffix forces exactly the guessed unsigned intersection by dimensions. The signed sum has full unsigned rank and at most that rank, since the guessed signed span is common. This proves preservation by the same argument. The cost is $`L^{O(1+w)}`$. The graph argument about optional mixed rows and the short public pin set are not asserted modulo a general $F$.

## A width-two case where arbitrary vector suffixes are costly

Here is a proper unique example. Take $`m\ge 1`$ and use visible triples $`(a_i,b_i,c_i)`$ for $`0\le i\le m`$, then $`(d,e,f)`$ and $`(x,y,h)`$, read in that order. Six clauses per triple allow only $`100,001`$, except that seven pin the last triple to zero. The program also checks $`(\neg a_0,a_i,b_i)`$ for $`1\le i\le m`$. It need only remember the first triple.

Use hidden bits $`u_0,\ldots,u_m`$, $`v_1,\ldots,v_m`$ and $z$. The first visible triple controls

```math
 (\neg u_0,b_0,c_0),\quad(\neg u_0,b_0,a_0),\quad
 (z,b_0,c_0),\quad (u_m,\neg z,a_0).
```

At step $`1\le i\le m`$ add

```math
 (u_{i-1},\neg v_i,b_i),\quad
 (u_{i-1},\neg u_i,c_i),\quad
 (v_i,\neg u_i,a_i).
```

At the terminal add $`(z,e,f),(z,d,e),(d,x,y)`$. For each $j$ among all the $u$ and $v$ bits take a new hidden $`h_j`$ with $`(j,h_j,f),(\neg j,h_j,d)`$. Add the analogous pair for $z$ with reversed polarity, $`(\neg z,h_z,f),(z,h_z,d)`$.

The initial pair forces $`u_0=0`$. Inductively every $`v_i,u_i`$ is zero, whether the active path goes directly from $`u_{i-1}`$ to $`u_i`$ or via $`v_i`$. The terminal forces $`d=z=1`$. Hence $`a_0=1`$ and all $`a_i=1`$. All the new hidden bits must be one. The active rows supply one critical row per hidden site with a repeated positive pin at $z$, giving (1). This control is easy also by direct propagation and case analysis.

After triple $i$ for $`i\lt m`$, the left unsigned rows span the units of the path so far plus $`z,u_m`$. In the right span each new $`h_j`$ occurs on its own edge with $j$. To lie in the left span these incident contributions must cancel. The future path edges span the even vectors on the remaining path vertices, intersecting the left path coordinates on $`u_i+u_m`$ in unit notation. The right also has the unit at $z$. Thus the overlap has dimension two. Immediately before the terminal it has dimension one. The cut preceding the pins on $`x,y,h`$ has just a wholly visible mixed row as cost.

Now hold $`a_0=0`$ and examine the cut immediately before the terminal. There are $`2^m`$ paths $s$, each choosing which steps to detour. For this argument use the previous test's target $H$, projection $`\pi`$ and spaces $P,Q$ of row units that can actually be hit on each side. Let $`S_s`$ be the projected units hit on the chosen left path, denoting their span. The active left rows are an unsigned basis on the path names and $z$, with no terminal helpers. Indeed they give the initial unit, one edge entering each new path vertex and the last edge entering $z$. Thus $`S_s\cap Q=0`$. A combination of hit left units equal to a right vector modulo the unsigned columns would require a hidden assignment in the kernel of all those active left rows. It vanishes on every left name.

Define a functional $`\lambda_s`$ by the following row coordinates.

1. Take the active initial pin, the edges on the route to $`u_m`$ and the final edge to $z$. Their signed hidden sum consists of both signs of every visited path name and the negative sign of $z$.
2. On the right take both helper rows for each visited name and for $z$, and one positive terminal pin for $z$.

The signed sum is now zero. Hence the functional descends modulo the unsigned columns and kills $H$, since no wholly visible row was used. It kills $`S_s`$. It is nonzero on $Q$ since the chosen terminal pin can be hit. Put $`T_s=Q\cap\ker\lambda_s`$. Then $`H\subseteq S_s+T_s`$. Indeed $`S_s+Q`$ contains the targets. For each hidden positive column, subtract an unsigned combination agreeing on the active left rows, using the basis property. The remainder has only hit left and right coordinates, and **all right row units are available**, including the visible terminal test. Since $`\lambda_s`$ kills $H$ and $`S_s`$, the required right part lies in $`T_s`$.

Suppose another path $t$ covers $H$ together with $`T_s`$. Extend $`\lambda_s|_Q`$ by zero on $`S_t`$ and arbitrarily on a complement. This is possible by zero intersection. It kills $H$, so the corresponding row functional kills both hidden signs. Its right coordinates are fixed, and its left coordinates are supported on active rows of path $t$. To match the unsigned right boundary at $z$, the left basis forces exactly the route to $z$ on $t$. The signed matching then requires exactly the same visited $`v_i`$ as on $s$. Thus $`t=s`$.

Any representative rule preserving **arbitrary subspace completions** must keep all these paths. The same argument works before this cut by including the intervening chosen transitions with the test suffix. After fixing the first state as above the earlier compression rule with a sufficiently large local cap has this preservation property. These hyperplanes are formal tests. No actual suffix works on that state. The new compression exploits the structure of actual continuations.

## Executed checks

[The executable](../experiments/assigning_the_shared_hidden_names_across_a_genuine_cut.py) at `10d22a119` finds disjoint repeated supports as the programmed triples, ordered by least name. It checks extra first-to-later visible clauses as in the construction. Names are placed in block order, signs flipped and rows shuffled. It receives the old arity and rows, with no path or latent choices as input.

* In 1,600 small signed comparisons against enumeration, 1,191 had several words, 156 had none, 239 were unique and satisfied (1), and 14 were unique outside (1). The reader succeeded on exactly the indicated unique cases among the unique trials. An alternating four-edge cycle used a nonzero exterior dimension after no short positions were pinned. A separate width-one test used up to 160 mandatory mixed rows.
* On the path test at $`m=1,2,5,8,11`$ the previous rule with the first state fixed as above indeed reached $`2^m`$ prefixes. The new unconditioned solver kept at most two per state. A draft using the negative initial selector in the second pin left the wrong branch free at the origin. Also, without the paired helper at $z$ the signed route could not be closed on the right. The checked control includes both fixes.
* On each of two 90-name, 184-clause inputs the new solver used 208 prefix trials, reached three pinned names and recovered all 48 hidden signs. The [printer](../experiments/choosing_several_right_sides_at_the_genuine_address.py) checked both genuine words on 1,404,828 names and 5,790,243 signed clauses per run. Forecasts 8 and 28 each gave one on truth against $`9/16`$ on 32 uniform address replacements using the loop test. The generation map is used only after verification.

The clean archive produced identical Python output. [`ShortHidden.budget`](../lean/ShortHiddenIntersections.lean) checks the support bound. `one` and `two` check the two forms of the intersection step given the unsigned images. Lean 4.19.0, Mathlib `c44e0c8ee` and `-t 0` reported only `propext`, `Classical.choice` and `Quot.sound`. The search, transfer, tree corollary and exponential example are mathematical arguments. The code uses the ordered case where every list row meets a visible variable.
