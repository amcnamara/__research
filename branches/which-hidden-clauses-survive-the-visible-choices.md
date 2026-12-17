# Which hidden clauses survive the visible choices?

**A relaxation for [BIAS](../OBLIGATIONS.md#claims).** Start with the old uniquely satisfiable signed ternaries on the generating side. Choose an ordered program as in the [full rank calculation](a-rank-test-on-the-columns-left-by-an-old-clause-reader.md) to test some clauses using visible variables. Replace the rank hypothesis on the other clauses by a condition only on the rows **still uncovered after the actual visible choices**. The computation need never know these choices. Its exponential cost uses a local rank loss that can stay bounded while the total loss grows linearly.

The word is verified and then used with the generator's actual measurement data, as in the [signed test](recovering-the-old-word-from-shifted-address-pairs.md). This covers the redundant row that defeated the earlier reader. I have no splitting rule that achieves the bounds below on all unique old formulas.

## The remaining rank

The visible variables are $V$, and the hidden ones are $U$. The program reads $V$ once in order, with the same right language for every prefix at a given state. Take the matrix of signed literal columns on all rows outside the program, one coordinate per row. Call these rows the list. Write $`b_i,b_{-i}`$ for the two columns of $`i\in U`$ and put

```math
       r_i=b_i+b_{-i},\qquad R=\langle r_i:i\in U\rangle.
```

All spans are binary. For an accepted visible word delete each row hit by a true visible literal. If no hidden letter occurs on an undeleted row, the word cannot extend. At the true visible word the hypothesis for success is

```math
   \mathrm{rank}\bigl([b_i,b_{-i}]_{i\in U}
                \text{ restricted to the undeleted rows}\bigr)=|U|.        \qquad (1)
```

This is the minimum possible on a unique instance. Each hidden position has a clause on which its literal is the only true one, by flipping the position. These give unit rows on the true columns. In particular full rank as in the earlier calculation implies (1) by restricting the rows. All the true visible columns become zero.

Under (1) the restricted unsigned columns $`r_i`$ are independent. In row coordinates of dimension $`|U|`$ for the restricted columns, expand their determinant in the two choices at each column. Any nonzero summand spans all restricted columns, hence hits every undeleted row and is the unique old extension. The true term is nonzero. This proves independence, also before deleting rows.

Reject dependent unsigned columns. Work modulo $R$, writing $`\pi`$ for projection. Use the fixed target

```math
        H=\langle \pi b_i:i\in U\rangle+
           \langle\pi e_j:\text{row } j\text{ is wholly visible}\rangle ,
```

where $`e_j`$ is a unit vector. Each program transition supplies the vectors $`\pi e_j`$ at all rows hit by its chosen visible literals. Find an accepted path with supplied span containing $H$. Indeed this is possible under (1). The deleted units account for arbitrary changes on those rows. On all others the unsigned columns already span both signs.

Conversely, on any path passing this test extend the unsigned columns to a basis of their span with the deleted units by appending some of those units. This space contains **both** signs of every hidden column and has a nonzero coordinate on every listed row. In this space expand the basis determinant again, holding the appended units fixed. A nonzero term hits every row not already hit by a visible literal. Thus on a unique instance there is just one term. Mark one unsigned column at a time by replacing it by its positive part. These determinants recover all hidden bits. Their word is checked on the entire original formula before use. Under uniqueness any path passing the test therefore gives the true word and implies (1), since after deletion all remaining signed columns are in the restricted unsigned span. On other inputs cancellation or multiple extensions can lose answers.

## Keeping the same suffix with a deficient boundary

This step works for arbitrary subspaces supplied on ordered transitions and any specified $H$. Check that the total span contains $H$. At a cut use the spans $P$ and $Q$ of all columns available before and after the cut respectively. Use the same spans at all states in the layer. Put

```math
\begin{aligned}
 W &= P\cap Q,\qquad w=\dim W,\qquad a=w-\dim(W\cap H),\\[0pt]
 d &= \dim H-\dim((H\cap P)+(H\cap Q)).
\end{aligned}
```

Supplement bases spanning the internal targets $`H\cap P`$ and $`H\cap Q`$ by $d$ crossing targets $`l_j+r_j'`$, with fixed left and right parts in $P$ and $Q$. All these are found by elimination. Let $S$ and $T$ be the spaces supplied by a successful prefix and its suffix. Define

```math
     D=S\cap W,\qquad E=T\cap W,\qquad
     G=(S+T)\cap W=D+E,\qquad g=w-\dim G.                               \qquad (2)
```

The equality uses $`S\subseteq P`$ and $`T\subseteq Q`$. Assume an upper bound $b$ on $g$ for one successful path at each cut. It may depend on the cut. The reader does not get the path or $G$.

At each state enumerate all subspaces $`G\subseteq W`$ containing $`H\cap W`$ and of codimension $`g\le b`$ in $W$. Consider a prefix for this $G$ only when

* $`D\subseteq G`$ and $`H\cap P\subseteq S+G`$,
* for each $j$ there is a $`u_j\in W`$ with $`l_j-u_j\in S`$.

Record only the residues of $`u_j`$ modulo $G$, which are unambiguous since the possible choices differ by $D$. The successful path passes both tests at its own $G$. For an internal left target the right contribution must lie in $E$. For a crossing target the left part differs from its prefix contribution by a vector in $W$.

At fixed $G$, residues and dimension of $D$, retain a basis of the vectors of maximal minors of bases of $D$ in $G$, keeping actual prefixes as in the full rank calculation. There are at most $`2^{\dim G}`$ representatives over the dimensions. Pool the retained prefixes over the groups. For the successful suffix there is a retained prefix $`S'`$ with $`(S'\cap W)+E=G`$. Indeed a fixed list from $E$ completes the original basis of $D$ in $G$. The determinant against that list is a linear functional on the minor vector, nonzero somewhere in the retained basis.

For every chosen generator $x$ of the target there is a common $`y\in Q`$ with $`x-y\in(S+G)\cap(S'+G)`$. Use zero for left targets, $x$ for right targets and $`r_j'+u_j`$ for crossing targets. Equal residues suffice. Furthermore

```math
             (S+T)\cap Q=D+T=G+T=(S'+T)\cap Q.                          \qquad (3)
```

Since $`x\in S+T`$, we get $`y\in(S+T)\cap Q`$. Thus $`x\in S'+T`$. Equation (3) also preserves the intersection of the final span with **every later boundary**, since every later unread space lies in $Q$. There is no need to bound the global rank deficit. Extend the retained prefixes by all allowed transitions and compress again. Induction along the successful path gives an accepted path covering $H$.

There are at most $`2^{ag}`$ possibilities to enumerate for $G$ at codimension $g$, by listing defining equations on the quotient by $`W\cap H`$. There are at most $`2^{dg}`$ residue lists. Taking the maximum over cuts, the cost including all elimination and expansion of minors is

```math
           2^{O(\max\{ w+\min(b,a)(a+d)\})}\,
           \mathrm{poly}(\text{explicit program and input length}).          \qquad (4)
```

A uniform polynomial caller checks the exponent before expansion, declining above a fixed multiple of log input length. It counts construction and evaluation of the program and never assumes a good split is supplied by a witness. On a covered unique source the verified word gives address equality score one versus $`2^{-t}`$ on a uniform fresh $t$-bit address. Use zero at every address on failure.

If the undeleted signed rank exceeds $`|U|`$ by $k$, one deterministic fallback is to try fixing up to $`6k`$ hidden positions first. Indeed choose critical rows, one per hidden variable. Clear the true columns on each undeleted row by adding at most three such rows. As in the [signed surplus argument](using-the-signed-clause-rank-at-the-genuine-address.md), the resulting false-only space has dimension $k$ and a basis supported on at most $`6k`$ variables in total. This works also for shortened rows. Fix these variables correctly. All critical rows for the remaining variables survive, and on every surviving row the same addition projected to the remaining variables gives zero. Thus (1) holds on that branch. This costs $`\sum_{i\le 6k}\binom{|U|}i 2^i`$ trials and (4) must still be affordable for the right trial. Shortened or empty clauses can be tested by the same column rules with an immediate rejection for an empty clause.

For comparison I used [Fomin, Golovach, Lokshtanov and Saurabh, Theorem 1.1](https://sites.cs.ucsb.edu/~daniello/papers/spanningSetSIDMA18.pdf#page=3) on Space Cover in regular matroids and [Kundu, Nandi and Saurabh, November 2026 v1, Lemma 10](https://arxiv.org/pdf/2611.16333v1#page=28) on preserving one completion across failures. The first charges a budget on the covering set and assumes regularity. The second uses a coefficient vector and a common linear map for a completion. Here I keep that common test by first matching the residues. This permits arbitrary binary columns, ordered joint choices and no size bound on a cover. I do not claim priority for the linear representative step.

For arbitrary ordered vectors the crossing residue term can be necessary for a family of prefixes preserving every suffix. Let $W$ be $g$-dimensional and take independent private coordinates $`l_j,r_j'`$ for $`1\le j\le d`$ on the two sides. For each $j$ the left chooses $`l_j+v_j`$ for any $`v_j\in W`$, then the right chooses $`r_j'+v_j'`$ similarly. Require all $`l_j+r_j'`$. Each side takes exactly one vector at each index. The targets are covered precisely when $`v_j=v_j'`$ at every index, by the private coordinates. At the middle cut $`G=0`$ and all $`2^{gd}`$ prefixes are necessary. This is a test of the compression rule. It is not a lower bound for signed clause instances.

## A growing difference on actual signed clauses

For each of $r$ lists take $l$ cells with visible triples $`(a,b,c)`$. Use six clauses on each to permit only the words $`100,001`$. Pin a separate triple $`x,y,z`$ to zero with seven clauses. These are the programmed rows. In the list outside the program put $`(a,x,y)`$ at the last cell of each list. For each adjacent pair of cells take a new hidden bit $p$ and use the following clauses at **both** ends of the link.

```math
                 (p,b,c),\qquad (\neg p,a,b).
```

Thus $p$ equals $a$ at each end. The terminal clauses force all $a$ and all hidden bits to one. After visible hits are deleted, every link has just two copies of the positive column condition. The residual signed rank equals the number of links. In contrast, in the full list the true columns have rank at most $`r(l-1)+rl`$. The two hidden columns per link are independent, and modulo them the visible $c$ columns give $`r(l-1)`$ more dimensions by path incidence. The terminal rows supply $r$ further dimensions from the visible $a$ columns modulo the hidden and $c$ columns. The full rank exceeds that of the true columns for $`l\gt 1`$.

Read one layer at a time across all lists and finish on the pin triple. Each link supplies four row units modulo their sum. Its two ends have one common dimension, the sum of the two units at either end. The target in that link is the sum of its two positive units. This crosses the cut when the ends are separated. On the actual word each end supplies only the negative unit, so the target is covered but the common dimension is absent. Different links occupy direct summands since vectors are supplied individually. Thus the maximum values of $w$, $d$ and $g$ are all $r$, while the deficit on the full span is $`r(l-1)`$. Each link cut really has two possible residues. Keeping only the first prefix when these are ignored can fail at the last cell.

[The implementation](../experiments/deleting_the_visible_hits_at_a_genuine_power_address.py) at `04989314c` finds disjoint triples as repeated supports and orders them by least name. The control generator arranges the names in layer order, then flips polarities and shuffles clauses. The caller has only the old arity and signed rows for this search. The terminal structure of the example allows direct propagation too.

* With $`l=22`$ and one through three lists the reader reached 2, 4 and 8 simultaneous prefixes, with global deficits 21, 42 and 63. Restricting $g$ to zero lost all three on the chosen signs. The abstract crossing example at $`g=d=3`$ kept all 512 prefixes.
* Among 384 random matrix tests, 246 lacked a covering path. Independent enumeration found minimum maximum losses zero, one and two on 115, 20 and 3 tests. The reader succeeded at those limits. Among 600 small signed tests, 550 had several words, 22 had none and 28 had one. On the unique controls it succeeded on precisely the 27 with minimum remaining rank. An earlier draft tried to compare against enumeration while imposing too small a time cap for a wide cut. That comparison was invalid. The signed small tests limit the number of list rows to six and enumerate all allowed codimensions.
* On the 88-name dense test with the extra row in the [previous control](a-rank-test-on-the-columns-left-by-an-old-clause-reader.md#a-dense-test-with-a-small-interface), the old test declined. This one recovered the word with 61 hidden bits and forecast 11. The reduced [signed printer](../experiments/choosing_several_right_sides_at_the_genuine_address.py) checked both genuine words on 5,790,184 clauses. On two lists of length 11, 89 names and 20 hidden bits, the forecast was 9 and the printer checked 5,790,284 clauses. Both prints had 1,404,828 names. A loop parity conditioned on separating the forecast gave one on truth and $`9/16`$ on the 32 uniform replacements. These are forecasts by the generator after verification. The test does not recover the ordering from anonymous late clauses.

[`TargetBoundary.survives`](../lean/CompletingATargetAcrossTheBoundary.lean) checks preservation on the target generators and `later` checks (3) on any later subspace. The determinant expansion is the earlier `UnsignedInvisibleColumns.unsigned`. The cost, application and measurement results are mathematical and executable checks. The clean archive of `04989314c` reproduced the Python output. Lean 4.19.0 with Mathlib `c44e0c8ee` and `-t 0` reported only `propext`, `Classical.choice` and `Quot.sound`.
