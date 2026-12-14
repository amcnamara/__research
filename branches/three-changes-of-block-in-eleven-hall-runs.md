# Three changes of block in eleven Hall runs

For the [two ordered free three-by-three blocks](a-return-saves-one-inversion-on-two-three-by-three-hall-blocks.md), the minimum worst positive run count is eleven. **Among all rules attaining eleven, the minimum worst number of changes of block is three.** One earlier table switches ten times on an eleven-run chain. The new table switches at most three times on every chain. Both use four shared NOT gates with five further singleton permissions.

There is a rigid constraint at the first two deletions. The first two reports must use squares. At all sixteen points with one required cell deleted from each, a single block supplies every report. Two opposite rows are constant and the remaining two alternate **in the same phase**, up to exchanging the blocks. If these sixteen reports return to the first block, four changes on some chain become necessary and sufficient. The three-change solution keeps the second block there and changes its local names.

## What the original reports allow

The row and column shores are cliques on six names each. Cross permissions form an ordered pair of arbitrary $`3\times3`$ matrices, with all cells below the block diagonal allowed and all above it forbidden. Inputs are the eighteen free bits. Each positive output names any seven-clique. Negative outputs may be arbitrary throughout the lower bound. Run length here counts consecutive constant segments of the **full named output**, on positive chains formed by deleting permissions. Count a change of block separately whenever the selected diagonal block changes. A change of names inside one block contributes to the run count alone.

In any legal seven-set the first used row block equals the last used column block by the order and the size. This tag supplies at least four vertices, possibly more. Trimming its local report deterministically to four can only decrease the number of runs and keeps the tag. Conversely, a four-set extends by taking all earlier columns and all later rows. The [independent reader](../experiments/check_three_changes_of_block_in_eleven_hall_runs.py) tests all 792 original sets before using this simplification. Exactly 72 can occur, with 30 using just four local names. We use the entire required rectangle of every actual report when forcing the first deletions.

Write $L$ for the greatest positive run count descending from an input under one fixed rule. Under restriction $L$ cannot increase, and must decrease at a different report. For a single mask let $p$ be the usual local deletion price, zero on an empty menu and otherwise one plus the minimum, over legal answers, of the maximum residual price after deleting one required cell. The sum of the prices is a floor on $L$, by deleting from the reported rectangle and inducting. Several local facts are reused from [the fixed-row argument](a-fixed-row-before-the-hall-switch.md#prices-before-returning-to-the-roots). The [stripe checker](../experiments/check_the_compulsory_stripes_in_eleven_hall_runs.py) runs the 512-mask game including all 22 local labels of size at least four.

* The full matrix $F$ has price five. Each one-cell puncture has price four. Its unique label surviving every price-four restriction avoids both endpoints of the missing cell. Call that four-set its favorite.
* Two punctures have intersection price four for aligned holes in a common row or column, three otherwise. Different holes have different favorites.
* With any fixed companion of price $K$, two aligned punctures cannot both have $L=4+K$. The intersection and every price-four restriction preserve their common report. Their distinct favorites exclude the punctured block. A common companion answer can be destroyed while losing at most one price unit. Both levels drop, preserving equality, until there is no companion choice.
* Consequently $F$ costs at least $6+K$. Equality to $5+K$ would admit the same descent for a companion report. A local rectangle requires two aligned cells, whose separate deletions would both reach the excluded floor.

In particular a single block costs at least six and the pair at least eleven. The last two claims allow arbitrary legal choices and voluntary changes. They apply unchanged to a level upper certificate with the same weak and strict comparisons, since actual longest lengths are bounded by that certificate.

## All optimal first replies

Name the first reported block A, the other B. In a rule of cost eleven, delete each required cell of the first rectangle separately. With B full, the resulting points all have level ten, even at aligned pair intersections and every price-four restriction of A. The rectangle is connected by aligned steps, so every such point returns the same full report. It must be in B by the distinct favorites in A. Delete any required cell of that common B report. All resulting corners have level at most nine and at least eight.

Each required rectangle either contains a line of three cells or is exactly a square. Choose a line if possible, otherwise the cyclic order of the four square cells. Index the A punctures by rows $i$ and the B punctures by columns $j$ of a grid of corners. Each edge in the grid represents the intersection of its two endpoints. Its level is eight or nine. Call the latter high.

1. Fix a pair of adjacent rows. The columns with high vertical intersections must cover the column cycle. Otherwise two adjacent columns give cheap punctures against the same price-four row intersection. Likewise the rows of high horizontal intersections must cover the row cycle for each adjacent pair of columns.
2. Every connected component of high edges forces one actual report, as all incident corners have level nine. If a component with an A answer has a horizontal edge in row $i$, that answer is the favorite of row $i$. Destroying it by a price-four row restriction would give two cheap aligned column punctures there. Transpose for a B answer. Thus a component cannot contain horizontal edges in two rows and vertical edges in two columns.

The stripe checker selects all vertex covers in (1), pruning a prefix only when (2) has already failed. It recovers the [triangle exclusions](a-triangle-against-a-square-before-the-hall-switch.md) for either orientation. In the square against square case there are seven covers of each cycle, hence $7^8$ possibilities before pruning. Exactly sixteen survive. Each has sixteen high edges, forming two eight-corner components. Both components force the same tag, with different favorites. After exchanging the two axes if needed and choosing cyclic origins, the rows of local names have the following form. Let $u,v$ be the favorites of rows zero and two.

```math
\begin{pmatrix}
u&u&u&u\\[0pt]
u&v&u&v\\[0pt]
v&v&v&v\\[0pt]
u&v&u&v
\end{pmatrix}
\qquad\text{or}\qquad
\begin{pmatrix}
u&u&u&u\\[0pt]
u&v&u&v\\[0pt]
v&v&v&v\\[0pt]
v&u&v&u
\end{pmatrix}.
```

In particular both original rectangles were squares and used exactly four local names. The displayed corner reports likewise use four. In this game each such local report determines every remaining name. All square symmetries needed here are local row and column permutations or transposition on the extracted block. The extraction and canonical extension justify these relabelings even for a rule using surplus vertices elsewhere.

### A restriction that separates the phases

For the right matrix, set cyclic cell indices to $0,1,4,3$ in row-major order. The row favorites are $54,46,45,53$ in six-bit local vertex numbering with rows first. The nineteen by eight mask product in `check_the_compulsory_stripes_in_eleven_hall_runs.py` contains these punctures and lies below their pairs. On this restriction alone choose any legal local four-set at each point with either tag, enforcing the right matrix at just the sixteen corners. All 152 points are positive. Use a level between the price sum and nine, with no further cap. Each cover has a flag forced when the upper report differs from the lower. Require weak decrease and a strict decrease under this flag. The binary threshold array encodes $`L\ge k`$ with fixed truth at and below the floor and fixed falsehood at ten. Comparisons through covers suffice.

This is necessary under any full solution, by trimming and keeping its original levels. The resulting 2,519-variable formula has 17,887 clauses. A replay of 1,341 additions with 4,934 positive unit hints ends in the empty clause. For the left matrix the checker satisfies the same clauses except for the four changed corner prescriptions by restricting a complete new selector and computing the heights on this suborder. There is no assumption about how soon a change is made. In particular one cannot identify two parallel low edges merely because they touch a corner. Their common restriction can lose another unit of price. The eight left-matrix variants are attained by the legal permutations and the two orientations below.

## How often the block must change

Here is the common step. Hold the companion fixed. Take a collection of peaks reporting the active block and all their restrictions where the active block remains feasible. Suppose this local domain by itself needs height at least $r$ on some peak and the companion-only point has level $z$. If every peak has level strictly less than $r+z$, **two more tag changes occur below some peak**. Indeed, if all choices persist in the active block, every level on the domain is at least $z+1$ by erasing that block. Subtracting $z$ gives a local positive ranking of cost less than $r$, impossible. So some descendant abandons that block while it is still feasible. Erase the companion to force the return.

* Some puncture of the first square has level at least five with B empty, by the aligned-pair rule. Fix this A input. The one peak with B full reports B at ten. Use $r=6$ for B and $`z\ge5`$. The two further changes follow the initial A to B step. This proves the unconditional three-change minimum for optimal rules.
* If the corners report A, choose a B puncture of the second square with B-only cost at least five. Use all four A punctures as peaks. Their union of lower cones on A needs $r=5$ somewhere by the aligned-pair rule. Each corner costs nine and $`z\ge5`$. The two further changes now follow an A to B to A prefix. This gives four.

Both arguments concern a worst chain for tag changes. They do not require that the same chain also maximize changes of individual names. [TwoFurtherHallSwitches.two_changes](../lean/TwoFurtherHallSwitches.lean) checks the common argument from the stated local lower bound, peak cover, active and companion restrictions, tag and level laws. It uses `propext`, `Classical.choice` and `Quot.sound`. The grid classification, finite prices, clause translation, RUP replay and circuit tests are separate executable or mathematical checks.

## Direct upper certificates and the paid wires

For each input use local word 27 first on A if possible, then on B. In the remaining region delete cells belonging to no legal rectangle in their block, leaving 122 masks per coordinate. Read one signed byte at the ordered pair of reduced indices. Positive denotes A and negative B. The new byte string was found by searching for at most one unit above the local price sum on this region and requiring a B choice to persist while both blocks have a report. These restrictions apply to the search only. Its SHA-256 is `1107573d2b97a2e6d5a3d862b44d2b510a55e635042bd227ecc131d83aec6c92`. For the second rule transpose this residual table and reverse the sign of its bytes. Keep both initial tests in their original order.

The [subset loop](../experiments/compare_all_positive_subsets_of_two_ordered_hall_blocks.cpp) compares all 142,859,930 strict positive subset pairs per selector, including jumps. From a point it maximizes the lower point's height plus one for different names. A second maximization uses unequal tags instead. Among the chains of maximum height it records the least and greatest tag changes.

| Table | Heights on A, B, pair | Tag changes on longest chains, min and max | Worst tag changes | Single deletions changing positive names |
|---|---|---|---:|---:|
| Original `fcb72cdd` | 6, 6, 11 | 2, 10 | 10 | 531,284 |
| New | 6, 6, 11 | 2, 4 | 4 | 543,051 |
| New with residual exchanged | 6, 6, 11 | 1, 3 | 3 | 543,051 |

Each has 61,009 negative inputs and 1,683,504 single deletions remaining positive. For example the original table gives `fb` at `3ffff`, `7d8` at `3fffc` and `1be` at `3fdfc`, using hexadecimal masks and reports with low nine input bits on A. The first change can be split into single deletions. The last deletion removes bit nine, forcing the return of the A tag in this table.

For $t$ additional ordered singleton cells, give the pair priority and then use the first available singleton. This attains $11+t$, the lower bound from a full block against the other full block and the switches. Prohibiting a return to an abandoned block forces it to stay chosen wherever still viable, since other blocks can be erased. Keeping those others full through a worst local chain and then clearing the chosen block proves the additive $12+t$ under this restriction. Arbitrary order of the tags at their first choices is allowed.

On a deletion chain, each successive NOT can divide each previous interval of constant NOT values into at most two. Within one interval the positive named outputs can only decrease and their weights are fixed, so they stay constant. Thus 16 and 17 runs at $t=5$ require at least four and five inversions respectively. Reusing the [signed assembler](../experiments/check_a_return_saving_one_inversion_on_twenty_three_permissions.py) with the independently computed heights, an independent packed interpreter checks 1,054 cases per circuit. These include all corner and five-switch settings plus an attaining chain through the last singleton. It checks each actual selected name and opposite rail and finds 16 or 17 distinct inverter signatures at run starts. The two new four-NOT circuits have 53,793 and 53,928 entries including constants. The circuit sample is separate from exhaustive comparison of the pair selectors.

From the repository root with Python, NumPy, a C++17 compiler, Lean 4.19 and its CaDiCaL binary available, run

```sh
python3 -B experiments/check_three_changes_of_block_in_eleven_hall_runs.py
python3 -B experiments/check_the_compulsory_stripes_in_eleven_hall_runs.py
~/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean --trust=0 -DwarningAsError=true lean/TwoFurtherHallSwitches.lean
```

This is a restriction on two free blocks. An extension to larger blocks would need their own local continuation and common-report tests. No unrestricted matching or circuit lower bound follows.
