# How many hash rows can name an arbitrary SAT prefix list?

December 16, 2026 · Family 947 · `MISS` · r1861.

For one fixed public source and any **fixed** number $k$ of new arbitrary hash rows, the [parallel rank census](all-forced-masks-on-one-public-bucket.md) gives a common exact reader in a polynomial menu if parallel SAT answer vectors can be listed. Its exponent can grow with $k$. Here is a converse cost test that allows the exponent to be specified first. It keeps just **one fixed mask** and moves the supports of $k$ disjoint affine rows. All their right hand sides are one.

## Guarantee

Use $n$ Boolean variables of the input 3-SAT instance, deleting duplicate clauses. Allow any efficiently chosen $`1\le k\le n`$. There is a SAT search with the following alternative on each YES input, for any fixed uniform polynomial menu.

* Return an actual satisfying assignment.
* Produce a list containing a true balanced test on one common public source at one size, with a collision for **each** menu member. The test changes only those $k$ row supports. No acceptance or rejection certificate for the proposed test is needed by the search.

The menu sees each complete print, including both signed trials and all the clauses, even the true earlier answers if desired. Use a common time bound on false histories too. With $G$ members and a fixed rational $`0\lt\delta\lt1`$, take the [balanced length](balanced-forced-answers-against-every-public-reader-at-once.md) satisfying

```math
2G\sum_{j=0}^{\lfloor(1-\delta)t/2\rfloor}\binom tj\lt\binom t{t/2},
\qquad t=O_\delta(\log(G+2)).
```

The same balanced conclusion holds. On the true test each reader has absolute signed correlation below $`\delta`$. The fraction of opposite pairs with equal replies exceeds $`(1-\delta^2)/2`$. These statements use the ordered replies with the actual earlier bits disclosed. For a NO source the procedure never returns an assignment. Source size in old names, and total deterministic cost on either case, are respectively bounded by

```math
N\le 2^{\lceil n/k\rceil} n^{O(1)},\qquad
T\le 2^{O(n/k)} n^{O(1)} .
```

A polynomial in the original clause encoding length for reading and deduplication is understood. No claim is made that the second outcome occurs for every menu.

Consequently a menu avoiding such tests at all sufficiently large sizes gives an actual SAT algorithm at the stated cost, accepting only verified words. Three consequences follow.

* Taking $`k=\lceil n/\log_2 n\rceil`$ gives the polynomial-time equivalence of [the unrestricted test](deleting-the-least-supported-public-witness-index.md) already on this representation. One SAT decider in the other direction suffices by testing arm one. For any fixed $`\alpha\gt0`$ polynomial padding can ensure $`k\le N^\alpha`$.
* For $k$ tending to infinity the cost is subexponential in $n$. A guarantee up to $`\lceil\log_2 N\rceil`$ rows would already allow $`k=\lfloor\sqrt n\rfloor`$, padding the bank to its full size.
* Even for fixed $k$, let $d\ge1$ bound the polynomial exponents of menu size, generation, preprocessing and reading in the length of a trial and its disclosed history. Count the menu size against the common trial length. With fixed $`\delta`$ the search costs $`2^{O_\delta(d n/k)}n^{O_\delta(d)}`$ with constants in the exponents independent of $k,d$ apart from finite size exceptions. If menus avoiding the tests existed at arbitrarily large fixed $k$ with $`d/k`$ tending to zero, the infimum exponential time rate of deterministic 3-SAT would be zero. Thus a **positive rate**, as hypothesized in [Impagliazzo and Paturi, Section 1](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/ImpagliazzoPaturi_2001_jcss.pdf#page=1), would exclude these menus. The rate assumption is external and stronger than the desired separation. The search and its cost do not assume it.

## One bank per block

Set $`K=\lfloor\log_2 n\rfloor`$. The [balanced search](balanced-forced-answers-against-every-public-reader-at-once.md#deciding-which-prefix-to-drop) calls for a list of at most $`2^K`$ prefixes of equal length with distinct codes of at most $K$ bits. A query asks for a specified bit of the code of an extendible prefix. A suffix of trivial questions can be handled with one empty prefix and a one-bit code equal to the desired constant at each step.

Partition the $n$ assignment bits into $k$ blocks of size at most $`\lceil n/k\rceil`$. In the common proper formula keep the assignment $x$ and check the original clauses. Add private registers for a $K$-bit code $i$, requested code column $j$, and absolute test position $p$. Check the ordinary ranges. Reserve $`n^2`$ positions before knowing the menu. Output the $j$-th bit of $i$ on the same marked raw variable throughout. The number of positions eventually suffices because the total print is polynomial in $N$ and $`\log N=O(n)`$.

For each block $a$ compute a separate one-hot bank. Its addresses are all possible tuples

```math
(i,j,p,x_a).
```

Every entry is a deterministic equality gate on the common private registers and that block. The polynomial factors for positions, indices, gates and wiring are independent of $k$. Binary gates with deterministic extensions and the [usual proper clause padding](deleting-the-least-supported-public-witness-index.md#what-the-readers-see) give the claimed bound on $N$. Physical printing at the old name count is polynomial, including all unused affine and tag positions.

On block $a$ the emitted row sums exactly the entries with the requested column and position, a code on the candidate list, and block assignment matching all prefix bits of that code in this block. Unassigned bits are free. Require that sum to be one. Supports are disjoint across banks. Every row has a nonempty support and the rows are independent. Publicly unused rows are zero and width and polarity stay fixed. Distinct absolute positions have distinct nonempty supports.

The sum operates as a lookup because only one bank entry is true. The same $i$ must work at every block. The conjunction therefore selects precisely the required partial assignments. For an allowed old assignment the matching prefix is unique and so are its code and the checked registers. No spurious private choice affects feasibility. The tag mask reads just the output bit. In particular two questions can differ in the entire candidate list without exposing any extra list pins. The list is still public and the reader is free to reconstruct it.

## Paying for the search

Run the balanced search with this compilation at every attempted deletion. At the first deletion destroying the last viable prefix in a failed run, all those code bits are genuinely forced. No earlier hypothetical loss need be recognized. The [error-word permutation and restart proof](balanced-forced-answers-against-every-public-reader-at-once.md#deciding-which-prefix-to-drop) applies unchanged.

Here the number of restarts along a path can grow. Each run makes at most $`n2^K\le n^2`$ deletions. A child consumes $K$ positions unless it finishes the test, including the case of a trivial suffix. The total number of runs or candidate paths is at most

```math
(1+n^2)^{1+\lceil t/K\rceil}=2^{O(t+\log n)} .
```

This is why the code capacity is chosen near $n$ even when the bank size is much larger. At each attempt simulate every member on at most $`2^K`$ possible code words with their proposed earlier labels. Replay the previous history from scratch if necessary. Compute the balanced counts with $`O(t+\log G)`$ bits. The complete search charges all these computations, all prints, false guesses and retained words on both input signs. For a menu of exponent $d$, we have $`t=O_\delta(d(\log n+n/k))`$ eventually. Each history has polynomial size in $N$, with a fixed exponent since $`t\le n^2`$. The run bound and these individual costs give the asserted time. The successful search checks the input formula itself.

## Lower bound for the encoding

Consider **any** representation with $N$ old bits and a common legal relation, including unrestricted private extensions. It must be able to select every two-element set of full prefixes $`\{0,x\}`$ among all $`2^n`$ assignments by changing at most $k$ affine rows, with a fixed source and no other active filters changing. A selected assignment must have at least one accepting extension and an excluded one none. Even just occupation of $x$ and exclusion of every earlier nonzero word suffice.

Choose one successful extension for each nonzero $x$ under its own selector. Evaluate each selector on all those extensions. The matrix is triangular with diagonal one. Over the binary field each selector on common legal states is a product of at most $k$ accepting affine factors. After multilinearization the evaluation factors through the monomials of degree at most $k$. Therefore

```math
2^n-1\le\sum_{j=0}^{k}\binom Nj\le(eN/k)^k
\quad (1\le k\le N).
```

For the second inequality weight degree $j$ by $`(k/N)^j`$ and use the binomial theorem. Thus even with private witnesses the old name count needs $`N\ge(k/e)2^{(n-1)/k}`$ in this range. This matches the upper exponential dependence up to polynomial factors. It does not require the width to be minimal for any particular SAT input.

**Limit.** The rank argument prices faithful two-prefix selection. It does not force an algorithm to represent arbitrary lists. On the all-assignments source used for this count, a direct reader can decode any allowed pair in the bank construction and return the marked bit of either member. On the ordinary bank format with general prefix lists, one can decode a listed prefix and append zeros on this same unconstrained input. The lower bound makes no time claim about public readers.

## Evidence

The [split-and-list comparison](https://courses.cs.washington.edu/courses/cse599i/24sp/papers/Williams_2004_eccc.pdf#page=9) grants Williams, ECCC TR04-032, Theorem 5.1, for listing partial assignments and recording clause effects for a cooperative subset query. The distinction here is that one unknown private code must index the same candidate at every block while the formula is unchanged. The projection bound uses [FirstOrderedControls.count](../lean/FirstOrderedControls.lean) and the binary linearization of the [rank census](all-forced-masks-on-one-public-bucket.md#parallel-questions-for-all-masks). Searches included split and list, orthogonal vectors, polynomial sparsification and selector rank. Priority remains open.

[SelectingPublicPrefixes](../lean/SelectingPublicPrefixes.lean) and [the checker](../experiments/pruning_a_public_list_with_one_row_per_block.py) at `78b1a51ad` passed a clean archive replay. The two Lean lemmas check the common-index one-hot evaluation and the rank count with private representatives under the stated linear representation. Lean 4.19.0 at trust zero reports `propext`, `Classical.choice` and `Quot.sound`. The expansion, compiler, trajectory argument and cost remain handwritten.

The three-block control checks 3,722 ordered lists. Permitting independent codes in the different blocks would admit 17,088 extra words across the lists. The common-index test admits none. For four, six and eight input bits the two-prefix selectors have multilinear ranks 15, 63 and 255.

The two-block signed print has eleven old names. With a single index bit the mask reads this bit directly. To distinguish four positions, toggle in each block the sum of its assignment bit and the two indicators with that bit set. This is identically zero and the two supports remain disjoint. On the singleton whose input word is the integer one, the two feedback readers leave one genuine path among eight guesses on both signs. Its normalized labels are `0101`. Each reader ties two of the four opposite pairs. Replacing the second by the direct finite solver on the same print returns the satisfying word. Empty and fully flexible controls also pass. The print uses 17,891 lifted names, with 69,853 active clauses on the singleton. Across the three sources and both polarities there are 18 dead, 14 forced and four flexible distinct histories counted within each source and polarity, with 52 full signed returns.

```sh
python3 -B experiments/pruning_a_public_list_with_one_row_per_block.py
(
  project=$(pwd)
  build=$(mktemp -d)
  cd ../math
  lake env bash -eu -c '
    export LEAN_PATH="$1:$LEAN_PATH"
    lean --root="$2" --trust=0 -DwarningAsError=true -o "$1/FirstOrderedControls.olean" "$2/FirstOrderedControls.lean"
    lean --trust=0 -DwarningAsError=true "$2/SelectingPublicPrefixes.lean"
  ' _ "$build" "$project/lean"
)
```
