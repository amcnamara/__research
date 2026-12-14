# Explicit filler clauses outside the cyclic SAT gadgets

The prime-order [cyclic compiler](compiling-sat-to-cyclic-clause-tables.md) permits choosing the unused cells. They can preserve the original optimum on every source word while ensuring that, for **every** assignment of the full table, an unmarked line has at least $p/8$ preferred-parity errors under the [literal-count marking rule](recovering-planted-latin-clause-words.md). This holds on the image of every YES as well as every NO. It excludes invoking that decoder's guarantee on the strength of the Latin wiring alone. The computation may still find satisfying words outside its guarantee.

## A locally balanced periodic assignment of corners

Represent $i,j$ by integers in $`[0,p-1]`$ and set $t=i+3j$. For residues $`t=1,\ldots,6\bmod7`$ use the six forbidden words of integer masks $1,2,4,6,5,3$, in that order with one bit per part. For $`t=0\bmod7`$ take $`(t/7\bmod13)\bmod6`$ as a zero-based index into the same six-word list. Every mask is nonzero. On a full period of length 91 the spin sum of each position has magnitude one. In the 78 noncentral residues each of the six masks appears thirteen times. Among the 13 central residues there are two more copies of the list and one additional word. The six-word list has three ones in each position.

On a row the argument advances by three, on a column by one, and on a sum diagonal it splits into at most two intervals on which it advances by two when indexed by $j$. All three steps are coprime to 91. The absolute forbidden-spin sum on any line is therefore at most $p/91+182$. Use this preliminary pattern on the whole table. Preserve it on every cell with all three sites inactive. At cells touching active sites install the exact compiler clause, or choose a corner forbidding one at an inactive site whenever the cell is outside the compiler gadgets. The exact extension and lower bound of the compiler still hold, since all-inactive cells already forbid a nonzero word.

Write $a=n+12m$ for the total number of active sites and take a prime $`p\ge 10000(a+200)`$ in addition to the compiler's collision conditions. Each line of an inactive site changes in at most $a$ positions, one for each possible active neighbor in either other part. Its new absolute spin sum is at most $`p/91+182+2a\lt p/50`$. Every inactive site is consequently unmarked at the planted decoder's threshold $p/50$.

## Inconsistency on many disjoint sets of six cells

For every center $(i,j)$ with $`1\le i,j\le p-2`$ and $`i+3j=0\bmod7`$, take the six cells obtained by adding
```math
              \pm(1,0),\quad \pm(0,1),\quad \pm(1,-1).
```
Their colors are the six distinct nonzero residues. Every cell in such a shell determines its center from its color, so different shells are disjoint. Each row, column and sum index in the shell occurs twice. Hence the sum modulo two of the six parity bits of **any** Boolean word is zero. The six prescribed preferred parity bits have odd sum: a preferred bit is one plus the weight of its forbidden mask modulo two, and the six mask weights sum to nine.

There are at least $`(p-2)\lfloor(p-2)/7\rfloor`$ interior shells. At most $ap$ cells touch any active site. Even after discarding every shell containing such a cell, more than $p^2/8$ shells remain for the stated choice of $p$. Each contains six all-inactive cells and forces one preferred-parity error. Thus every Boolean word has more than $p^2/8$ errors at cells where **all three** sites are unmarked. Summing these errors on the first part alone shows that some unmarked row has more than $p/8$ errors. This defeats the line hypothesis independently of choices for the inactive spins. It also forces the best mean raw loss of any word distribution with uniform singles and independent pairs in every native cell above $p^2/32$, by the ternary indicator expansion. The SAT optimum on YES is still zero.

The [shell checks](../experiments/cyclic_clause_filler_shells.py) verify the parity relation, disjointness, margins, and inactive-line accounting. The remaining question is which clause information can guide pinning on the sparse active gadgets or recognize when the many filler preferences carry no information about satisfiability.
