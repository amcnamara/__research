# The determinant of all first-order signs in an address trial

December 17, 2026. BIAS, family 947, r1876. Working proof.

The [old determinant result](when-the-old-clauses-have-the-same-entropy-and-determinant-optima.md) optimizes on letter domains. What if the score uses **all positions of the genuine print at once**, including every prefix in every measurement?

Use the [prescribed family](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $`c=1`$. Fix a proposed aggregate $z$ of length $`26k`$ and use the two indicated endpoint displays sharing the same old variables. The argument also works with just one display. Give the common guard its true value zero. Alternatively remove the private contradiction and keep its unused names and the markers zero. Allow the full [adaptive proof and simultaneous table rules](which-adaptive-questions-survive-all-pruning-at-a-proposed-address.md#the-proof-and-its-budget), including the extra names and the conditional signed integer tests.

In the real root table take the Gram matrix on the constant and the sign $`(-1)^x`$ of **every printed bit** $x$. We can also keep both copies of a coinciding position. Do not include extra proof names in this objective. Maximize rank and then maximize the product of the positive eigenvalues. On a sequence with a unique old word, except on a set of measurement draws of probability at most $`2^{-k^2+O(k)}`$, the following hold simultaneously at every proposal.

* The maximum rank and resulting product are the same everywhere.
* The optimal Gram matrix is unique at each proposal. All such matrices are the same up to rows and corresponding columns multiplied by explicit signs. The changes arise at the gates fixed by the proposal and at aliases modulo the prescribed aggregate equations.
* In particular the whole spectrum, the entrywise absolute values and the matrix with those signs removed are identical across proposals.

These are statements at the root. The history tests still have their full force. We do not require the optimum at every conditional node.

## The order of the old bits

Let $n$ be the number of old bits. Use the largest multiple of three $N$ such that
```math
                N(32 k^2+29)+5L+3\le n,\qquad L=\lceil N^{2/25}\rceil .
```
Use the [bounded-degree planted triples](when-the-old-clauses-have-the-same-entropy-and-determinant-optima.md#a-bounded-degree-source-with-a-unique-old-word) with the [32-letter change](keeping-a-prescribed-real-law-while-answering-the-integer-tests.md#keeping-all-observed-paths-on-the-signed-print). This gives a unique letter vector. Regard each letter as five binary digits when using characters. The row sum condition still uses the cyclic group of order 32.

Write $`W=\lceil N^{3/5}\rceil`$. Put the sites in cyclic order with every interval of length at most $`5W`$ having mutual distances at least 200 in the graph joining sites of a triple. To obtain the order, choose a position involved in a violation and swap its letter with one at distance more than $`5W`$ in the cyclic order. Avoid positions holding a letter too near any site around the first position. Also avoid positions too close in the order to a graph neighbor at distance below 200 from the first letter. Both forbidden lists have size $`O(W)`$ by bounded degree. The swap removes a violation without creating any.

Each such interval and every subset of it is [coarse closed](which-old-moment-kernels-can-be-maximal-after-the-aggregate-is-fixed.md#the-old-vector), with no internal row. Indeed for a connected system of $t$ rows with $v$ vertices in the expansion range, let $c$ be its number of sites in that subset. If $`c\ge2`$, a spanning tree walk gives $`50c\le t`$. For $`t\lt8`$ we have $`v=2t+1`$. Always $`20v\gt39t`$. Thus $`4(v-c)\gt7t`$. Sum over components. The closure calculation allows all these generators since $`W=o(N)`$.

Let $H$ be the last $L$ sites. Order the old names as follows.

1. Put all fixed pads first.
2. Write the five binary digits of each letter in $H$.
3. Visit sites one through $N$ in order. For site $i$ print a packet with $`k^2`$ contiguous copies of each of the 32 indicators, counting the indicator itself. Include the 29 split bits of the one-hot encoding.

Use padded equalities for copies and implications from the indicators for the header digits. All extra old names are functions of one site. The old formula is proper and remains uniquely satisfiable. All measurements visit these actual bits in this order. Polarity changes, permutations and clause shuffles on the final file can be arbitrary.

Keep the budgets
```math
 K=\lfloor N^{1/25}\rfloor,\quad e=\lfloor N^{29/100}\rfloor,\quad
 d=\lfloor N^{7/20}\rfloor,\quad b=\lfloor e/2000\rfloor,\quad
 T=\lfloor N^{11/20}\rfloor .
```
Here $K$ and $d$ are proof parameters, independent of the similarly named circuit parameters. Write $`R=26k(s+2)`$ for the number of raw rows, where $`s=O(\log k)`$ is as in the source. The held-letter test uses at most $`O((K+R)N^{1/5}k^2)=o(e)`$ physical names even if all copies of each held letter are read. For the base constructions a bit still needs at most one letter. Local identities in a packet use $`O(k^2)`$ positions. Thus the [history and signed lattice arguments](keeping-a-prescribed-real-law-while-answering-the-integer-tests.md#a-unit-of-signed-mass-on-a-live-path) apply unchanged.

## The measurement events

For row $r$ let $`A_r`$ be its sign at the end of the header. It is a character of the $`5L`$ digits times a known sign. Write $`a_{ri}(x_i)`$ for the product of all the selected signs in packet $i$ of that row at digit $`x_i`$. The incoming sign at packet $i$ is
```math
                      S_{ri}=A_r\prod_{p\lt i}a_{rp}(x_p).
```
For a set of rows $J$ denote the product of their packet functions by $`a_{Ji}`$. Call a function balanced if exactly 16 of its 32 values are negative.

Use the following events on the independent raw measurements.

* Each row selects some copy of each indicator in every packet. The union bound costs $`32RN2^{-k^2}`$.
* The coefficient vectors of the $`A_r`$ are linearly independent. Failure costs at most $`2^{R-5L}`$ by uniformity.
* For every nonempty $J$, more than $`N/3`$ packet functions $`a_{Ji}`$ are nonconstant. In every interval of length $L$, a fixed positive fraction are balanced, for each such $J$.

For the last assertions, for fixed $J$ the functions are independent uniform sign functions, by the fresh one-hot coefficients, even given the header. The probability of a constant function is $`2^{-31}`$ and that of a balanced one is $`2^{-32}\binom{32}{16}`$. Binomial tails and the union bound over $`2^R N`$ choices cost $`\exp(-\Omega(L))`$. Even allowing coincidences with header bits, every nonzero raw combination has old support at least $`N/4`$. All three events hold with the stated overall error. This estimate precedes the late choices and is uniform in the signs and permutations.

## One feasible table

Use [the positive mixture with signed anchors](keeping-a-prescribed-real-law-while-answering-the-integer-tests.md#keeping-all-observed-paths-on-the-signed-print). We need two refinements in choosing the spaced centers for each live path. As there, avoid its held sites as centers but allow neighbors. A site is untouched if it is neither a center nor a member of a contracted pair.

1. For every nonempty $J$ and every interval of length $L$, a fixed positive fraction of its sites must be untouched and have $`a_{Ji}`$ balanced.
2. Require every nonempty raw combination to see more than $`N^{7/10}`$ private bits in a good class vector.

For the first, use the independent marks in the choice of centers. Absence of marks in the closed radius-one ball suffices. One can keep a constant fraction of the balanced sites with disjoint such balls. The failure probability over centers is $`\exp(-\Omega(L))`$ after summing over the intervals and combinations. The second costs $`\exp(-\Omega(N))`$ over centers and classes since the raw support is linear, each successful private change has probability bounded below on a separated set, and the held set is sublinear.

In particular the first test is made on **centers alone**. Choose centers satisfying it as well as the Markov bounds of the cited proof. For those bounds require the second test and retain the long parity requirement on sums of at most $`10d`$ primitive names adjusted by any raw combination. The joint failure bound for these latter tests remains $`\exp(-\Omega(T))`$. As before, for the particular path also have at least one good class vector realizing its full image off the held set. Now make the [exact class weight correction](when-the-old-clauses-have-the-same-entropy-and-determinant-optima.md#erasing-only-the-bad-vectors) with $`20b`$ stars. It is important that we never spend the weaker interval tail bound on this correction.

Average over all raw answers at fixed aggregate $z$ within each good vector. The resulting positive root, with the adaptive signed tables supplied by the anchor argument, has these properties.

* On up to $`2b`$ old letters it agrees with the uncontracted uniform law on the coarse closure. In particular a short interval in range has independent uniform letters. A single external letter is also independent of that interval if the combined size fits. This uses [two-way elimination](one-false-pin-for-local-real-and-dynamic-field-tests.md#closed-sets-and-two-way-elimination) for disjoint closed domains in a common closure.
* Take a sign on up to $`10d`$ primitive names, also allowing a bounded number of letter characters represented by their indicator bits within that budget. If its support on letters exceeds $T$ after **every** adjustment by aggregate rows, including zero, its expectation is zero. Indeed no such adjustment has zero private mask by the long parity test. This gives cancellation over the private bits subject to the aggregate [before projection to the empty component](when-prefix-probabilities-agree-across-the-actual-address-trials.md#numerical-agreement-and-its-arithmetic-limit).
* Suppose instead the sign is supported in a cyclic interval of length at most $`3W`$ with at most one additional site. Any nonzero private mask cancels by the same averaging, since it is too small to be a nonempty aggregate mask. At zero mask the sign has support at most $T$ by the long parity test. Evaluate on the quotient. The interval has fine closed image with no internal rows by the [strict two-threshold count](which-old-moment-kernels-can-be-maximal-after-the-aggregate-is-fixed.md#two-closure-thresholds), which applies at this sublinear size as well. The quotient letters there are independent uniform. An external letter can coincide with one image site, be fixed once the private choices are given, or have a disjoint singleton image. In the last case the same two-way elimination applies. Thus a balanced factor at an untouched site of the interval distinct from the extra site kills the sign. In particular the last conclusion does not assume that the weight correction preserves the law on a medium interval larger than $`20b`$.

In the last calculation one may evaluate a zero-mask sign on the full interval image by consistency of the quotient extension maps. Only the smaller support is needed to define its component. Every product below is initially a product of a bounded number of actual prefixes, terminal sums and letter characters. Long products written out on the old sites are their evaluations, with no extra long expression charged as a primitive line.

## Linear coordinates recovered on the actual file

Use this list $B$ of sign functions.

* Take one, then every nontrivial Walsh character of the five digits at each individual letter.
* Add each distinct header prefix character up to sign, omitting any already present.
* For every row $r$ and packet $i$ add $`S_{ri}\phi(x_i)`$ for all 31 nontrivial Walsh characters $`\phi`$ at a letter.
* In the accumulation of the raw outputs into their aggregates, consider each intermediate sign as a character of the raw answers. Keep one per class modulo the aggregate equations, omitting the zero class and all classes of individual raw outputs. Use the character itself, ignoring a constant sign.

In every feasible real table satisfying the local implications these signs are linear combinations of the actual signed positions and the constant. Their squares have expectation one. For the first two groups use indicators and actual header prefixes. For the third, take one selected copy of the indicator of digit $a$ in the packet. The signs immediately before and after that copy differ by
```math
          2 S_{ri}\, p_a(a) \,{\bf1}_{x_i=a},
```
where $`p_a`$ is the local function accumulated in that packet before the copy. Multiply by $`\phi(a)p_a(a)/2`$ and sum over $a$. The identity and the unit square follow from local truth on the packet with its input sign, using $`O(k^2)`$ names. For the last group use the actual intermediate outputs with their constants removed. Equality up to sign between any aliases follows locally on $`O(R)`$ names. These arguments also give the identities when multiplied by the other required factors, well within the degree budget.

Conversely every physical sign is a linear combination of $B$. All old functions are local or fixed. All raw prefixes within a packet are the incoming sign times functions of that letter. Expand in the Walsh basis including the constant. The incoming sign itself is available by induction starting at the end of the header. This also supplies the individual raw outputs. Remaining intermediate signs use the last group or its omitted classes. With the guard and markers zero, every other name is fixed at the proposed display by its complete gates. In particular the later raw chains have zero coefficients on all the old names and the intermediate measurements under discussion.

Write the coefficient matrix from $B$ to the physical list, including the constant, as
```math
                            C_z=D_z C .
```
Here $`D_z`$ is diagonal with entries one or minus one. All the packet expansions are independent of the proposal. Aliases modulo the prescribed aggregate equations can acquire a sign from $z$, and a coordinate fixed by the display can have either sign. These give the stated row factors. Any fixed relabeling and polarity convention can be included in $C$, permuting the entries of $`D_z`$ accordingly. The description uses the generating layout to prove invariance. For a score using only the spectrum or entrywise absolute values there is no need to recover that layout.

## Orthogonality in the selected table

We claim the Gram matrix of $B$ is the identity there. The first two groups are orthonormal by the independent uniform law on the header letters, with any one external letter independent of these, and pairwise independence for any two distinct old letters. Consider two functions in the third group, or one in the third group and one in the first two.

First record a cancellation test. Away from the header sites, on each stretch between the packet boundaries of two functions their product uses the packet function of some row set $J$. Omit any exceptional sites carrying the one-letter factors. If a nonempty $J$ acts on an interval of length at least $`W/4`$, the support there exceeds $T$ for large $N$. Partition into length $L$ pieces and use the balanced sites. The same calculation applies after adding an aggregate combination, with the row set changed accordingly. Every nonempty aggregate combination uses at least $`s+2\gt2`$ rows. Hence when comparing at most two prefixes, any such adjustment leaves a nonzero set on every stretch. At least one stretch has length at least $`W/4`$ away from the header. Thus we need only check for such an interval **without** adjustment.

For two features from the same row at the same packet, the incoming square cancels. Distinct local characters are orthogonal. At packets $`i\lt j`$ in the same row the product is
```math
                 \phi(x_i)\psi(x_j)\prod_{p=i}^{j-1}a_{rp}(x_p).
```
For $`j-i\gt W`$ use the long cancellation test. For $`j-i\le 2L`$ the interval is independent uniform and the last character is centered. Otherwise the interval contains many untouched balanced sites away from the endpoints, so the medium interval calculation gives zero.

For two different rows, put $j$ equal to the larger packet index. Use the same $j$ for a single such feature against the first two groups. The stretch from one to $`j-1`$ uses nonempty row sets on at most two successive pieces. If $`j-1\gt W`$ the long test applies, since deleting the last $L$ sites of the whole order still leaves a long piece. If $`2L\lt j-1\le W`$, some piece has length at least $L$. Use a balanced untouched site away from any exceptional factors, in the cyclic interval formed by the header sites and the first $j$ packets. There may be one extra letter outside this interval.

In the remaining case $`j-1\le 2L`$, this cyclic interval and one more letter fit within the small-table bound. Its header and initial packets are disjoint and independent. For two rows the two header-end characters have nonconstant product by their coefficient independence. Against a header character or constant the final packet character is centered. Against an old letter outside the final packet it is still centered. Against an old letter in the final packet the nontrivial header-end character gives zero.

Finally the raw outputs themselves are uniform subject to their aggregates. Hence the last group is orthonormal. Compare one of these characters to a feature in any earlier group. Its row set remains nonzero modulo the aggregates even after adding a single row. Thus with every adjustment it is nonzero on a long stretch, whether or not the earlier feature contains a prefix. This proves the claim.

[EveryPrintedPrefixInOneDeterminant.lean](../lean/EveryPrintedPrefixInOneDeterminant.lean) at `8d5ece6fa` checks the local factor recovery, two cancellation identities, the closure count and the available swap slot. It used Lean 4.19 at trust zero with standard axioms. The input probabilities, quotient argument and full matrix calculation here are mathematical proofs.

## The optimum and the score

Let $G$ be the Gram matrix of $B$ in a feasible real root. The physical Gram matrix is $`C_z G C_z^\top`$. Recovery of $B$ and feasibility of $`G=I`$ prove that $C$ has full column rank. Thus maximum rank is exactly the length of $B$. At that rank the product of positive eigenvalues is
```math
                        \det(C^\top C)\det G .
```
Indeed use the nonzero spectrum on the smaller side of $`C_z G^{1/2}`$. Hadamard's inequality gives $`\det G\le1`$ since the diagonal is one. Equality requires the identity. This proves all the assertions, including uniqueness **of the physical matrix**, even if other parts of an optimal table vary. Comparing products across different ranks would require a different argument.

For any score in $`[-1,1]`$ using the proposal only through the invariant answers above, compare the [same procedure at the true and uniform addresses](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress). It can use the whole printed input and common coins in deciding how to use those answers. On the good draw the two responses coincide exactly. Thus $`|\Delta|\le 2^{-k^2+O(k)}`$, also after conditioning on the genuine promise of probability bounded below. This is smaller than any fixed inverse polynomial in the printed size. It covers exact values of these objectives even if their computation is granted.

The comparison does not restrict a score using the changed signs directly, an optimizer on a different feature space, or a procedure searching for the actual old word. It gives no unrestricted bound or class separation.
