# A rank test on the columns left by an old clause reader

**A deterministic score on [BIAS](../OBLIGATIONS.md#claims).** Split the generating side's old signed ternaries into two parts. Test one part in a read-once program. For the other part require that the literal columns selected by the true word span as many dimensions as **all** its columns. Uniqueness then permits contracting the unread variables by their unsigned columns, with no guessing of orientations. The remaining cost depends on how many linear directions both sides of a program cut can see.

Neither a log bound on the [signed surplus](using-the-signed-clause-rank-at-the-genuine-address.md) nor a bound on the number of [guessed critical clauses](when-a-parity-contradiction-finds-another-false-literal.md) is assumed. The new span hypothesis matters even on a unique source, as the one-row change below shows.

## Interface and contraction

Let $B$ be the signed incidence matrix of the part to be tested by rank, with a column per polarity of each variable. Write $`h=\mathrm{rank}(B)`$ over the binary field. Require a public construction of a layered program testing the remaining clauses. It reads variables $V$ once in a fixed order, with no access to the other sites $U$. It may read a block at a time if all transitions and their allowed local words are explicitly charged. A prefix reaching a state can use any suffix accepted from that state.

For an old word $x$, let $`B_x`$ take exactly the literal column true at each variable. On a uniquely satisfiable input the additional hypothesis is

```math
                        \mathrm{rank}(B_x)=h.                                  \qquad (1)
```

Conversely every program-accepted word with this rank satisfies the entire old input. Each row of $B$ has a nonzero entry. If that row vanished on $`B_x`$, its coordinate functional would vanish on all columns by (1).

Every $`i\in U`$ has a row in $B$ on which it is the only hit at the unique word. Otherwise flip that position. The chosen columns on $U$ are therefore independent. Under (1) they extend to a basis by $`d=h-|U|`$ visible columns of $`B_x`$. Use any common row coordinates of dimension $h$, for example restrict to a row basis. Define

```math
                   m_i=B_{i,+}+B_{i,-}\qquad(i\in U),
```

where the indices denote columns. For a visible word accepted by the program and **any** $d$ of its selected columns $J$, expand the determinant

```math
             \det[\, (m_i)_{i\in U}\mid J\,].
```

Each summand chooses one polarity per invisible site. A nonzero term gives full rank and hence satisfies all the clauses. Thus there is at most one nonzero summand by uniqueness. In particular the determinant is one for the true extension and its basis complement. If one invisible column is replaced by just its positive part, the marked determinant in this successful minor is that hidden bit. No randomness or trial conditioning is needed.

Reject negative $d$ or dependent unsigned columns. Quotient their span out of the $h$-space, and let $`a_{i,+},a_{i,-}`$ be the resulting visible columns. Reject if even all these columns together have rank below $d$. It now suffices to find a program-accepted visible word with chosen columns spanning the quotient. Choose a basis among its selected columns and read the unsigned and marked minors above. Always verify the result against every old row. Off the unique promise cancellation can lose answers. Verification still prevents a false positive.

## What crosses a cut

At each program cut let $P$ and $Q$ be the spans of **both** projected polarities of the already read and the unread visible variables respectively. Define

```math
                W=P\cap Q,\qquad w=\max_{\text{cuts}}\dim W.
```

At a program state, consider a prefix with selected span $`S\subseteq P`$. Discard it if $`S+Q`$ does not span the quotient. Otherwise put $`D=S\cap Q\subseteq W`$. For every suffix with selected span $`T\subseteq Q`$,

```math
             S+T=P+Q\quad\Longleftrightarrow\quad D+T=Q.
```

In fact $`Q\cap(S+T)=D+T`$. At fixed $`p=\dim D`$, take the vector of all $p$-minors of a basis of $D$ in coordinates of $W$. This includes the scalar one at degree zero. Retain original prefixes whose vectors form a basis among the candidates in each degree. At most $`2^w`$ prefixes remain per state.

To verify preservation, fix any successful suffix. Some $`\dim Q-p`$ vectors of $T$ complete the basis of $D$ in $Q$. The determinant against these fixed vectors is a linear functional on the vector of minors, by determinant expansion in a basis of $Q$ extending that of $W$. It is nonzero on at least one retained prefix. The same suffix works with this prefix including its program state. Starting with the empty prefix, extend by legal local words then compress. Induction gives a successful word whenever (1) holds. All operations take $`2^{O(w)}`$ times a polynomial in the input and explicit program lengths. This includes constructing the minors and the marked evaluations. No hidden-state table is supplied.
The representative step is an application of the exterior-algebra argument in [Fomin, Lokshtanov, Panolan and Saurabh, version 4, Theorem 3](https://arxiv.org/pdf/1304.4626v4#page=12) after projecting the private coordinates. I also compared [Eiben, Koana and Wahlström, version 1, Theorem 2](https://arxiv.org/pdf/2502.13654v1#page=4) on linear delta-matroid set packing. Charging the full rank in that comparison can still be expensive on large groups. Here unread columns disappear first, and even the rank after contraction can be arbitrarily larger than the rank of the intersection at a cut. The argument uses the complete ordered program, with no cost-free choice of a good order.

For a uniform polynomial clock, count the construction of the split and program, and refuse a cut above a fixed multiple of log input length before expanding its vectors. The [generating side](recovering-the-old-word-from-shifted-address-pairs.md) may apply the actual measured rows to the verified word and test equality against the proposed address. On a covered unique input this gives signed difference $`1-2^{-t}`$ against an independent uniform $t$-bit address. Use zero on all proposals when declining. No coverage of every unique old source is established.

## A dense test with a small interface

Take $r$ parallel lists of length $`l\ge2`$, so $`m=rl`$ cells. Use these signed proper clauses before changes of polarity.

* The visible part pins three base names $`x,y,z`$ to zero using seven ternaries. In each cell require exactly one of $`a,b,c`$ by forbidding the other five triples.
* At the first cell of each list put $`(u,x,y)`$ and $`(v,x,z)`$ in the rank part. At each subsequent cell use $`(u,b',\neg u')`$ and $`(v,c',\neg v')`$, where primes denote the preceding cell on the same list. In the simple version add $`(a,\neg u,\neg v)`$ in every cell.
* In the dense version also order all cells by list and then by forward position. At the very first cell use a fresh $g$ with $`(g,x,y)`$. At each other cell make a private sequence, one bit for each earlier cell. Its first clause has the new positive bit and the negatives of the first earlier cell's $u$ and $v$. For subsequent earlier cells use the new positive bit, the negative of the earlier cell's $u$ and the negative of the preceding sequence bit. Write $g$ for the final bit. Replace that cell's last clause of the simple version, including at the very first cell, by

```math
      (s,\neg u,\neg g),\qquad (t',\neg v,\neg g),\qquad (a,\neg s,\neg t').
```

Here $s$ and $`t'`$ are fresh in the cell. All the additional rows are in the rank part. Every cell's new bits, $u$, $v$ and $a$ are forced true in order. Thus $b$ and $c$ are false. The old word is unique. Each rank row then has one true literal and the rows use different such literals. This proves (1). The dense primal graph has a complete minor on $m$ vertices. For each cell take the connected set containing its $u$, private sequence and $s$. A later sequence has a clause with every earlier $u$.

In both versions the signed surplus of the entire input is $`2m+1`$. Indeed the five rows on a cell have rank four because their sign patterns affinely span the binary three-cube. The base rows likewise have rank four. They involve disjoint triples. In checking independence modulo the rank rows, the only linear combination of rank rows with no hidden literal column remaining is zero. The hidden positive columns each occur in one rank row and, once those are eliminated, a final negative hidden column is private to each remaining cell row. Thus the signed rank is $`h+4m+4`$ on $`h+2m+3`$ names.

After unsigned contraction there is one projected row per cell. Adding the two intermediate rows in the dense version cancels its private $g$. Unrolling both recurrences gives at cell $i$, starting the list at 1, the row on positive literals

```math
                 a_i+y+z+\sum_{j\lt i}(b_j+c_j).
```

These are incidence coordinates, not restrictions on the word. The hidden columns are independent by the determinant argument, so these independent rows exhaust the quotient. Thus the $a$ column is a unit and the $b$ and $c$ columns are the same suffix indicator strictly after that cell. The base contributes the all-ones vector.

Process the last cell of every list first, then all penultimate cells and so on, finally the base. Within each list the processed span occupies its processed suffix. The remaining columns project on that suffix only by its all-ones direction. This bounds $w$ by $r$. Immediately after the last cells of all lists, each processed coordinate is also available from the remaining columns. Every subset of the $r$ units occurs by choosing $a$ at precisely those cells. The resulting vectors are all $`2^r`$ exterior basis vectors. Thus $`w=r`$ and the bound on representatives is attained for this computation. It is not a lower bound on all readers.

Adding the single rank row $`(a_1,y,z)`$ at the first cell of the first list leaves the word unchanged. Its true column restriction repeats the final row at that cell. Its full row is independent because the original positive true pivots force use of exactly that final row, which has negative hidden literals. Hence (1) now fails. After unsigned contraction this added row repeats the first projected row. Even the union of visible columns fails the projected rank check.
## Checked scope

[The reader](../experiments/contracting_the_unseen_choices_in_a_genuine_address_reader.py) at `d059730f7` takes only the old arity and signed rows. In the structured trial it finds the visible triples as repeated supports, with the remaining rows in $B$. It orders the disjoint triples by least unsigned name. The old construction uses consecutive names to arrange those triples, shuffles the three names within each cell, randomly negates names and shuffles rows. Thus this particular order is available in the old reduction. No order is inferred from the later anonymous print.

* Among 128 small controls checked by complete enumeration, 20 had one word and failed (1), one had one word and passed (1), 50 had none and 57 had multiple words. The tests compare unsigned minors with counts of surviving orientations under uniqueness or absence of a word. They check every returned word even on multiple solutions.
* The simple test with seven lists of three had 108 names, 175 ternaries and surplus 43. It reached all 128 representatives. The dense test with four lists of six used 448 names and 524 ternaries. It reached 16 representatives. Ordering the groups instead by alternating layers first, then the other layers, exceeded the trial's width cap of 12. With two lists of six that alternative raised width from 2 to 10. All single-row changes failed the projected rank test with the original solution still valid.
* On two dense 88-name sources the program read nine triples. The rank was 69 with 61 hidden sites. Each run explored 83 local extensions, discarded six missing a private direction and eliminated 48 by linear dependence. The verified words forecast addresses 3 and 4 on fresh measurements. The [reduced printer](../experiments/choosing_several_right_sides_at_the_genuine_address.py) checked both genuine endpoints on 1,404,828 relabeled names and 5,790,183 clauses each. A loop parity conditioned to separate the forecast scored one against $`9/16`$ after averaging all 32 replacements. The map is used by the generator only after old search.

[`UnsignedInvisibleColumns.unsigned`](../lean/UnsignedInvisibleColumns.lean) verifies the unsigned determinant identity when each nonempty change of the chosen columns has zero determinant. This includes the marked calculation by holding one column fixed. Lean 4.19.0 with Mathlib `c44e0c8ee` and `lean -t 0 UnsignedInvisibleColumns.lean` used `propext`, `Classical.choice` and `Quot.sound`. The clause implication, rank compression, running time and measurements are separate arguments and executable checks. The controls also permit direct forward reasoning. No unconditional gain on all sources is claimed.
