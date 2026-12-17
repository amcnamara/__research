# Using the signed clause rank at the genuine address

**A restricted gain on [BIAS](../OBLIGATIONS.md#claims).** Take the old uniquely satisfiable proper ternary formula used by the [generator](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). It has $n$ variables and $m$ distinct clauses. Use the binary incidence matrix $C$ with one row per clause and **two columns per variable**, one for each literal. A one indicates occurrence with the indicated sign. Put

```math
          k=\mathrm{rank}(C)-n,\qquad
          D=\max_i \#\{\text{clauses using variable } i\}.
```

Each set of four clauses consisting of the stars of a complete graph on four vertices will be called a $`K_4`$ below. The six edges carry distinct signed literals. Each star uses the three incident literals. Every actual clause still has three different variable names.

If these four-clause sets are pairwise **row-disjoint**, there is a randomized word decoder using $`2^{O(1+kD^2)}\mathrm{poly}(L)`$ bit operations for input length $L$, with probability at least one half. The more precise bound below uses the number of row overlaps. Even without this restriction, there is deterministic $`(2n+1)^{6k}\mathrm{poly}(L)`$ search. Both are upper bounds on unique inputs. Any call must verify the old word before using it. Applying its actual rows gives address equality score one against $`2^{-t}`$ at a fresh independent address with $t$ measured bits, conditional on recovery. Decline with score zero on all proposals on failure. This uses the data of the reduction, with no supplied true values and no guess of the address. To keep a uniform polynomial clock, first check the stated exponent against a fixed multiple of log input length, declining outside it.

This is a rank test on the old signed ternaries. It leaves [the original comparison](recovering-the-old-word-from-shifted-address-pairs.md) open on unbounded surplus. In particular, the method of supplying a correction from literal columns already fails for six settings of two overlapping groups.

## Where the excess rank lives

Fix the true assignment $x$ only for analysis. Write row $c$ as $`(a_c,b_c)`$ on the true and false columns, respectively, each copy indexed by variable. For every $i$ there is a clause $`p_i`$ whose sole true literal has index $i$, since otherwise flipping just $i$ gives another solution. Thus the true columns are independent and $`k\ge0`$. Let $`u_i=b_{p_i}`$, of weight two. Write

```math
           d_c=b_c+\sum_{i\in a_c} u_i,
           \qquad E=\mathop{\mathrm{span}}\nolimits_c d_c.
```

Use sets for supports of binary vectors. The $n$ chosen rows have identity on the true columns. Eliminating them leaves exactly $E$ on the false columns, of dimension $k$. Each residual $`d_c`$ has weight at most $`3+|a_c|\le6`$. Thus the union $S$ of all residual supports has size at most $`6k`$, by taking a basis of residuals.

**All variables outside $S$ follow by unit propagation once $S$ is fixed correctly.** Draw an arc from $i$ to each of its two partners in $`u_i`$. A shortest directed cycle in the complement of $S$ would have exactly one arc from each of its vertices into that cycle, with distinct targets. An extra arc would shorten it. Flip its vertices. A row with an initially true literal off the cycle remains true. For any other row, the nonempty $`a_c`$ is on the cycle. Restricted to the cycle, $`b_c`$ is precisely the sum of the corresponding successor vectors. At least one initially false literal becomes true, contradicting uniqueness. With no cycle, repeatedly take a sink of the remaining graph. Its chosen clause forces its value. Trying all partial assignments on at most $`6k`$ sites and verifying the propagated answer proves the deterministic bound. No part of the search needs $`p_i`$ as input.

This also rules out a tempting full-rank representation with $k=0$ on nonempty proper unique inputs. Every vertex would have outdegree two in an acyclic finite graph. The cycle argument itself allows arbitrary nonzero field coefficients on the incidences, by normalizing the singly true rows. The following parity argument uses the binary coefficients.

## Which redundant rows can be recognized?

Call a row exceptional in the proof if $`d_c\ne0`$. Such a row either touches $S$ or uses a true variable whose chosen clause touches $S$. At most $`|S|D`$ clauses meet $S$. Among these there are at most $`|S|D`$ chosen clauses, and their distinguished variables occur in at most $`|S|D^2`$ clauses altogether. Hence at most

```math
              B=6kD(1+D)
```

rows are exceptional. Every clause with **two** true literals is exceptional since its residual has odd weight.

Consider any nonexceptional clause outside the $n$ chosen ones. It cannot have a single true literal since it would then duplicate that variable's chosen row. Thus it has three true literals. The three corresponding two-element sets $`u_i`$ sum to zero. With no loops, three edges of even degrees must form a triangle. Hence this row together with those three chosen rows is a visible $`K_4`$. Different such rows give different four-clause sets, as each contains only one unchosen row.

Let $M$ be the number of visible four-clause sets, and select a row-disjoint family of size $g$ greedily. The enumeration and selection are polynomial. We have

```math
        m-n\le M+B,\qquad m-g-n\le M-g+B.
```

Requiring $`M=g`$ is sufficient. More generally one may just measure $`d=m-g-n`$ and pay for this actual surplus. If $d$ is negative, the compressed system below cannot have a surviving unique point. On the unique promise a surviving choice always exists.

## Recovering the signed word

On a selected group give edge $e$ the Boolean value $`y_e`$ of its literal. Let $H$ be ordinary binary vertex-edge incidence on the four vertices. The parity error at the vertices is $`h={\bf1}+Hy`$. Choose a uniform spanning tree $T$ independently per group. Its three columns are a basis for the even vectors. Write $`H_T q=h`$. Each $`q_e`$ is affine in the old bits. Use **three** disjunctions in place of the four rows,

```math
                   q_e=0\quad\text{or}\quad y_e=1
                   \qquad(e\in T).
```

They imply all four original rows. Each vertex with no true literal would have error one and so would require an incident true tree edge. All assignments with every star odd pass every tree. More generally a satisfying set of true edges covers all four vertices. Its components have even size, since there are no isolated vertices. The error has even parity on each such component, so the component trees can supply it using just true edges. Extending that forest to a spanning tree proves positive probability. Exactly zero, eight, eleven and sixteen trees work on respectively 23, 21, 12 and 8 of the 64 edge patterns by direct enumeration. Thus each covered pattern has probability at least one half. Opposite literals on nonincident edges only restrict this list.

There are at most $B$ selected groups with nonzero error at the true word. The probability that all replacements preserve it is at least $`2^{-B}`$. The new system on $n$ old bits has $`m-g`$ affine disjunctions and implies the original. Hence it has either no solution or exactly the old one. One numerical evaluation and a polynomial number of marked evaluations suffice to solve this promise at cost $`2^d\mathrm{poly}(L)`$. Use $`2^B`$ independent trials, or use the smaller of $B$ and $g$ for the success exponent. All random tree draws are from 16 possibilities. The failure bound is at most $`\exp(-1)`$. A failed trial never requires recognizing whether the correct word survived.

## Numerical evaluation used by the caller

I compared signed literal incidence, critical-clause arguments, maximum deficiency and affine-clause search. The [critical clause tree in Section 3.1](https://www.tu-chemnitz.de/informatik/theoretische-informatik/publications/2011-STACS%20ppsz%20critical%20variables.pdf#page=8) uses the same singly satisfied clauses. [Szeider's Theorem 4](https://ac.tuwien.ac.at/files/pub/szeider-jcss-2004.pdf#page=19) uses the clause-neighborhood deficiency. In a unique ordinary formula this equals $`m-n`$ by the [matching argument](critical-clause-core.md). I grant the numerical elimination in [OpenAI Codex and Wang, November 23 v1, Section IV](https://airaxiv.com/papers/pdf/2611.0031/?v=1#page=3) and the earlier [sparse-core use](sparse-core.md). The test here is whether **before** that step one can eliminate the surplus caused by the all-true rows at an unknown word. Neither an unmarked ordinary formula nor its original maximum deficiency identifies those rows.

Give each disjunction a linear combination of its truth bits with binary-linearly independent coefficients in an extension field of characteristic two. At most three coefficients are needed per row. The resulting linear form $`L_j(x)=c_j+\sum_i a_{ij}x_i`$ is nonzero exactly when that disjunction holds. With $`q=m-g`$ rows the field sum $`Z=\sum_x\prod_{j=1}^q L_j(x)`$ is nonzero exactly for survival on the promise. To read any bit append a factor equal to that bit. The new sum divided by $Z$ gives its value. A single marked factor using a field basis reads several bits at once.

For clarity, in the same square-zero ring as [the weighted choice test](reading-the-genuine-address-by-cancelling-coupled-choices.md#eliminating-one-variable-per-table) one has

```math
 Z=[z_1\cdots z_q]\,
       \prod_j(1+c_j z_j)
       \prod_{i=1}^n\left(1+\prod_j(1+a_{ij}z_j)\right).
```

Summing over one Boolean variable at a time proves the identity since powers of any $`z_j`$ beyond the first vanish. The $n$ parenthesized factors vanish at zero, explaining $d$ and ruling out a unique surviving word at negative $d$. Use the regularization and interpolation of the linked calculation for a deterministic evaluation with polynomial space. A marked factor costs one more free variable.

## The first failure of a literal basis

For a group of rows with incidence matrix $H$ on signed literals, the tree rule generalizes to choosing a column basis of $H$ if the all-ones target is in its image. Require each basis literal with coefficient one in the error to be true. This is sound. At a fixed satisfying pattern $y$, some basis works if and only if the ones vector lies in the span of the **true** columns. Indeed $Hy$ already lies there. Extend an independent representation of the error by true columns to any basis.

Take the complete graph on five vertices with one edge missing. Its nine edges are literals and its seven triangles are the clauses on their three edges. These rows are the union of two $`K_4`$ groups sharing one clause. The rank is five. The graph is a cone, and the triangles through one universal vertex form a basis for its cycle space. A hitting set of edges need not meet each triangle oddly. The all-ones target is reachable on the true columns precisely when the graph of false edges is bipartite. In fact a vector meeting every triangle oddly is the full vector plus a cut, by the cycle basis. Vanishing on the false edges says the cut contains all of them. A hitting set rules out a false triangle, yet it can leave a false cycle of length five. On five vertices any extra edge of such a cycle would create a triangle. There are exactly six failures among 247 covers, rising to twelve among 388 on the full graph. This is an obstruction to this **basis choice**. It does not exclude other constraints or prove that all these settings arise in a particular unique source.

## Actual measurement

The [signed implementation](../experiments/reading_the_genuine_word_by_signed_clause_rank.py) at `a64e2df4d` independently enumerates the 64 tree settings and both overlapping graphs. The old instance has 15 names and 24 signed clauses in four disjoint groups and eight remaining clauses. The solver gets just those clauses and the arity. It signs no special site as the answer. The rank is 19, the residual support has five variables, and five clauses have two true literals. The replacements leave 20 tests. The finite implementation looks for a regular pivot with bounded weight trials and declines if it finds none. The second tree trial returned field sum 5 in the field of size 256 and recovered word 14443. Enumerating the old words separately verified uniqueness.

With five shares on each of the five measured bits the forecast was 23. Both printed endpoints passed all 4,782,767 proper clauses on 1,152,924 signed names. As in the weighted choice test the generator selects a uniform parity on the eight loop names subject to separating the forecast. It scores one at the true word and $`9/16`$ on the independent uniform proposal in this reduced printer. This uses the known print map after solving the old clauses.

The example extends by appending one four-clause group per layer. The previous three true bits force three new ones in its three singly true clauses. The all-true clause is the binary sum of the other three incidence rows, so the rank excess stays fixed while ordinary surplus grows by one per layer. The old core is small and amenable to direct search. This demonstrates a difference between the two parameters, with no hardness assertion.

The [Lean file](../lean/SignedRowsAtTheGenuineAddress.lean) at `19e0bd413` checks `forcedCycle` given the residual equations and the cycle's unique successors, and `covered` given the parity reconstruction. The shortest-cycle argument, the support count, the acquired trees and the numerical evaluation remain on paper or in the executable. A clean archive replay of the Python file and a separate Lean 4.19.0 build with Mathlib `c44e0c8ee6` and `lean -t 0` reproduced the checks. Both declarations use only `propext`, `Classical.choice` and `Quot.sound`.
