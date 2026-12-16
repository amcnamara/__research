# When four-site switches carry the entire forced sign problem

December 16, 2026. QBIAS, family 947. The [three-site construction](recognizing-three-site-switches-by-correcting-a-chain-of-forced-choices.md) finds a useful orientation from bare clauses under a hidden product promise. The following change in block size reaches the full question, even with a much stronger concentration promise.

## The restricted task

Use the [original public activation and forced average](one-witness-from-the-average-over-forced-histories.md#one-activated-input), including all inactive rows, both trials and the fair polarity. Require a uniform bounded coherent reader with efficient inverse. Its clock, including its inverse, must hold also outside the promise. Ask for positive inverse-polynomial signed mean conditional on forcing only on these inputs on $N$ used sites.

* The ordinary signed ternary clauses are proper, in simultaneous negation pairs. Each site occurs at most fourteen times. Both constant words satisfy the formula. Each individual site is exactly fair under uniform solutions.
* Some **one** product of independent signed switches lies entirely in the solution set and contains at least $`1-2^{-\sqrt N/2}`$ of it. A switch is a nonempty part of the sites with fixed relative signs and one free bit. The part sizes here belong to $`\{1,3,4\}`$. There are no fixed sites. No product or signs have to be supplied.

**Transfer.** A solution on this promise gives a reader on every proper ternary SAT input at the original supplied history. A lower bound $`\delta`$ for the promised average, uniform over the polynomial range of new lengths, gives conditional verified probability $`\Omega(\delta^2)`$ on each old satisfiable input. One attempt uses one inner reader and its inverse. It needs neither the value of $`\delta`$ nor a test of the promise. Reversing the attempt pays for both calls again. The converse for inverse-polynomial bias is immediate by restriction.

Consequently a size-four version of the three-site promise would suffice. In fact, here a product missing exponentially little mass on the square-root scale suffices. The two free constant solutions of the new print do **not** witness a single successful old answer in this reduction. This is a sufficient subproblem, with its construction still open. All claims here concern the stated ordinary coherent interface before any additional restrictions on the circuit.

### Prior comparisons

Grant the consistent-transcript graph of [Feige, Goldwasser, Lovász, Safra and Szegedy, Section 3](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/fglss.pdf#page=10) and the clone weighting of independent sets by [Dyer, Goldberg, Greenhill and Jerrum, pages 6–7](https://web.maths.unsw.edu.au/~csg/papers/dggj-complexity.pdf#page=6). The latter charges a factor $`2^r-1`$ per occupied vertex in the enlarged graph. The earlier [completion-count comparison](isolating-source-words-by-completion-counts.md) already has planted proper signed NAE formulas with low occurrence and high mass on optima read from relative signs. We need a different property of the completions. Every independent set below has exactly one product of unconstrained small switches as its fiber. We use the old affine rows for isolation and [same-row clean extraction](what-one-inverse-at-the-original-forced-hash-recovers.md) on the new instance. We change the **sampling** of the new widths using a publicly predicted dimension. The only guarantee on the inner reader is on the unmodified law. No priority claim.

## The old rows determine a public graph

Fix an old source on $`n\ge3`$ names and an actual supplied history. Use all source clauses and precisely the active affine rows. The old mask and polarity play no part in constructing the new source.

Make one table listing both possible values for each old bit and one table listing the seven passing records for each clause. For each active affine row, compute the XOR of its named bits with a deterministic chain of two-input XORs on fresh sites. List the four allowed records at each gate, and require the final value by a unary table. Accept or reject a constant row by a table with one empty record or with no records. Let $K$ be the number of tables, including any empty ones. Use $M$ vertices, one per allowed record. Join two vertices for belonging to the same table or disagreeing on any common site. Write $E$ for the edge count.

An independent set has size at most $K$. Those of size $K$ correspond bijectively to the old bucket. Indeed they choose one mutually consistent reading of every table, and an old word fixes every auxiliary. The graph is constructed even on dead seeds. For $c$ old clauses, $`M=O(n+c+n^2)`$ and $`M\ge2n`$. On an old singleton the maximum is unique. The circuit never checks uniqueness.

## A switch for each port

Put $`T=3M`$. At vertex $v$ print the [ring](recognizing-three-site-switches-by-correcting-a-chain-of-forced-choices.md#a-chain-that-changes-everywhere) with $`T+\deg v`$ ports. At port $i$ place three sites $`a_i,b_i,z_i`$, with cyclic indices. Require
```math
 [a_i=b_i=z_i]\quad\lor\quad[z_i=a_{i+1}=1-b_{i+1}].
```
Whenever the two outer arms of such a disjunction are pairs $`A,B`$ of signed literals with hub $y$, print for each $`r\in A,s\in B`$ the clause $`(y,\neg r,\neg s)`$ and its simultaneous negation. These eight clauses say that for every pair at least one arm entry agrees with $y$. This is equivalent to one whole arm agreeing. The arm pairs in the ring are $`(a_i,b_i)`$ and $`(a_{i+1},\neg b_{i+1})`$.

The bits $`a_i\oplus b_i`$ cannot decrease around the ring. Call their common value its mode. Mode zero is inactive and has independent triples $`a_i=b_i=z_i`$. Mode one is active and has independent triples $`a_i=1-b_i=z_{i-1}`$. An active vertex denotes a chosen record.

Use distinct incidence ports for the edges. For an edge fix a public order of its ends. Let $`(a,b)`$ and $`(c,d)`$ be their two port pairs. With one new site $y$ print
```math
 [a=b=y]\ \lor\ [c=d=y],\qquad [a=b]\ \Longrightarrow\ [y=a].
```
Print the same eight clauses and then $`(a,b,\neg y)`$ with its simultaneous negation. Two active ends are impossible. With an inactive first end, $y$ joins its triple. Otherwise $y$ joins the second triple. In particular this choice depends only on the modes, even when both ends are inactive and their site values differ.

On each of the remaining $T$ ports of each vertex use one new site $w$ with just the last pair of clauses, now requiring $`w=a`$ on an inactive port. On an active port it is an independent singleton. These sites supply the count gain.

### Exact counts

There are $`MT+2E`$ ports. The number of sites and the number of individual clauses are
```math
 N=4MT+7E\le16M^2,\qquad 10MT+26E.
```
A ring pair site occurs four times in each adjacent link, at most four more times on the edge and at most twice in the priority or reward test. Each hub has at most ten occurrences. The two constant words use all inactive modes. Global complementation preserves the formula.

All solutions split into disjoint products indexed by independent sets $I$. There is exactly one product of dimension
```math
 d_I=MT+2E+T|I|
```
for each such index. Each ring triple receives at most one additional site. Reading the first port of every vertex recovers the index. In particular both constant words have index of size zero.

**On an old singleton** the public prediction
```math
 D=MT+2E+TK
```
is the dimension of one product with $`2^D`$ solutions. There are at most $`2^M`$ other products and each loses at least $T$ bits. The total solution count $W$ thus satisfies
```math
 2^D\le W\le 2^D(1+2^{-2M}).
```
This proves the promise. Every member of this one product decodes to the old word. An old dead or flexible history places no such obligation on the new reader. In particular, we never apply a decision routine to classify the old histories before calling it.

## Forcing, exceptional words and a change of width

Continue to fix an old singleton. Let $`Q,t`$ be the parent's $`q,t`$ at length $N$. Write $`\sigma`$ for the two inner width registers $`u,v`$ and all inner affine rows. At width $j$, let $X$ be the number of inner survivors. Let $`p_\sigma`$ be the probability over the new mask and fair polarity of a forced bit, and $`a_\sigma`$ the mean score of the inner reader with unforced contributions set to zero, **before** dividing by $`p_\sigma`$. Correct agreement scores $`+1`$, disagreement $`-1`$. We have
```math
 |a_\sigma|\le p_\sigma,\qquad
 Q\mathbb E a_\sigma\ge 3\delta/32.
```
The second inequality uses the original uniform seed, the inner promise and the [forced mass bound](one-witness-from-the-average-over-forced-histories.md#one-activated-input). With $`\mu=W2^{-j}`$, the same second-moment argument gives at fixed width
```math
 \mathbb E_j p_\sigma
 \le\min(\mu,6/\mu)
 \le 6\cdot 2^{-|j-D|}.
 \qquad (1)
```
Indeed for nonempty buckets distinct tags imply $`p_\sigma\le1/X`$. Below half the mean use variance at most the mean. For $`j\gt D`$ use the first moment directly. None of these statements requires the reader to ignore inactive rows or to treat repeated encodings of a width identically.

Keep the positive widths $`|j-D|\le M`$, which all satisfy $`1\le j\le N`$. The upper bound uses $`K\le M`$ here. At such a width call a seed good in the proof if $`1\le X\le t`$ and **every** survivor lies in the largest product. Discarding all other contributions costs at most
```math
 e_M=60\cdot 2^{-M}+(2M+1)(2^{1-M}+2^{1-t})
```
in the scaled score $`Q\mathbb E a_\sigma`$. The three charges are as follows.

* Each width has scaled mass at most five, including the extra zero-width chances. Sum (1) outside the band.
* Inside the band the scaled mass of each width is at most one. The chance of any exceptional survivor is at most $`2^{D-2M-j}\le 2^{-M}`$ by the first moment. This argument precedes any conditioning on forcing.
* If $`X\gt t`$, the independence of any $t$ distinct tags bounds the forced probability by $`2^{1-t}`$. Empty buckets contribute zero.

Thus $`e_M`$ is negligible against every fixed inverse polynomial in $N$. In particular the argument permits all exceptional histories to contribute with one favorable sign.

### One return at the same rows

With $`\sigma`$ fixed, perform the [clean mask transform](what-one-inverse-at-the-original-forced-hash-recovers.md#charging-the-original-seed). Prepare fresh inner mask and polarity in uniform superposition, run the reader, apply the sign of its reply corrected by the polarity, invert and transform back. Require the polarity and ancillary work to have returned cleanly. On a tag label run the public odd power-sum decoder and verify a decoded inner word against the printed source and the same affine rows. Require a full independent transversal and verify the resulting old word on the old input, including its supplied affine rows. Failure is allowed. Let $`b_\sigma`$ be the probability of producing a verified old word.

On good seeds
```math
 a_\sigma^2\le p_\sigma b_\sigma. \qquad (2)
```
Indeed if $A$ is the coded affine hull of the inner survivors, then $`|A|=1/p_\sigma`$. The mean $`a_\sigma`$ is $`p_\sigma`$ times the sum of the clean mask amplitudes on $A$. This identity uses cancellation on flexible masks even for arbitrary answers there. Every label of $A$ decodes to a nonempty odd subset of the survivors. Here any one of these words verifies through to the **old** word. Apply Cauchy–Schwarz. The argument would fail if the clean decoder only returned a solution of the new source without the supplied new rows. Both constant words would be available regardless of the old bucket.

### A bounded proposal with no unknown parameter

For the actual attempt choose an offset sign fairly, choose $`k\ge0`$ by a first head at toss $`k+1`$ on fair bits, and let the absolute offset be $`2k`$ or $`2k+1`$ fairly. Stop at $`M+1`$ tosses, failing on no head or on absolute offset above $M$. Add the signed offset to $D$ and set $u$ to this width $j$. Draw $v$ uniformly, failing on $`v\lt4`$. Draw every row independently as on the inner source. Thus each width in the band has proposal mass, before the $v$ test,
```math
 w_j=(1+[j=D])2^{-3-\lfloor|j-D|/2\rfloor}.
```
For all inputs use bounded checks for valid indices and widths, failing if necessary. In particular this procedure does not assume a promise on lengths computed on dead old histories.

Write $`\mathbb E_*`$ at width $j$ for the average over uniform $v$ and all rows with $`u=j`$, assigning zero to $`v\lt4`$ and bad seeds. The original scaled mass $`Q\mathbb E a_\sigma`$ restricted to good seeds is exactly $`\sum_j\mathbb E_* a_\sigma`$. The net score $`s=\max(0,3\delta/32-e_M)`$ obeys
```math
 \begin{aligned}
 \sum_j\mathbb E_* (p_\sigma/w_j)
 &\le 48\sum_{\ell\in\mathbb Z}2^{-\lceil|\ell|/2\rceil}=240,\\[0pt]
 s^2 &\le 240\sum_j w_j\mathbb E_* b_\sigma
 \le 240\Pr[\text{verified old word}]. \qquad (3)
 \end{aligned}
```
For a positive net score use (2) and weighted Cauchy–Schwarz. At zero the last inequality is automatic. Negative signs were allowed throughout. Sampling never needs to recognize good seeds. We need the prediction $D$ only under the old singleton hypothesis. Neither a uniform guess of a width out of $Q$ nor a guess of the useful bias scale is charged.

## Returning to the original sign

For every satisfiable old source the chance of a singleton bucket conditional on forcing is at least $`1/192`$. Indeed the width one above the ceiling of the log count gives unconditional singleton mass at least $`3/(32q)`$, while forcing has probability at most $`18/q`$. All masks force on singletons. Output the actual old mask sign with its actual polarity on verified success, a fresh fair bit otherwise. No other histories can make a negative contribution conditional on forcing. By (3) the conditional signed mean is at least
```math
 \frac{(3\delta/64)^2}{192\cdot240}
```
for all sufficiently large old inputs, using the uniform lower bound on the polynomial range of new sizes. A fixed finite initial range can use exhaustive verification.

This is a bounded preparation. Keep the old input, the coins and their branch labels. Compute the tables, all ring and connector clauses, the two inner public layouts and history operations by reversible Boolean computation. Count the [activation costs](one-witness-from-the-average-over-forced-histories.md#construction-cost) at **both** lengths. In particular there are $`Q-1`$ rows of $`N+1`$ bits even if they are inactive. The degree used in the new field is $`O(N)`$, the tag costs $`O(t N^3)`$ binary operations, and the fixed activation and verification use polynomial space and time at the new length. The size, gate description and any elementary synthesis of the new reader and its inverse must themselves be paid. The caller may use a uniform circuit simulation padded to the largest polynomial clock, retaining coherently any history records needed in the inverse. Conditional skips can be implemented with ordinary controlled elementary gates. No inverse of a map given only by its output statistics is assumed.

The Fourier return is the only inner interference test. The subsequent label tests, old answer and failure bit can all be computed into separate registers. A phase of this answer followed by the entire inverse has clean entry equal to its signed mean. Orthogonal seed records implement the stated classical probabilities. Inverse-polynomial synthesis errors can be taken below the bound. If an old ordinary verified *data* output is needed, solve in the public affine basis for the verified word on success and write the coordinates to the data register, retaining the success flag. This step is also reversible with the records retained.

On old bounded-occurrence inputs, [the single-slope comparison, equation (1)](the-cost-of-using-only-clause-reflections-at-the-supplied-hash.md#a-comparison-of-algorithms) now gives an actual controlled clause preparation at slope $`\ln n/n`$ with conditional verified probability $`\Omega(\delta^2\ln^2(n)/n)`$, given the same premise. For clarity, only count old histories at the singleton witness width used in the preceding probability estimate. A disjoint packing of $`\Omega(n)`$ clauses bounds the old count by $`2^{n-\Omega(n)}`$, so the old free dimension there is $`\Omega(n)`$. This gives the stated price from the dimension-dependent factor inside the expectation, taking the additive error smaller. The comparison adds logarithmic quantum workspace to the ordinary preparation and still charges classical preprocessing and final verification. **This does not obtain the promised reader.** It is a reduction of the missing orientation to printed sources with very simple solution statistics.

## Checks and limits

The [program](../experiments/lifting_a_public_hash_to_four_site_switches.py) and [Lean file](../lean/FourSiteForcedSigns.lean) at `ab7dbe406` passed from a clean copy of the signed sources. Run the program with Python 3 and the same experiment dependencies as the three-site test.

* On one edge and one reward per vertex, enumeration of all $`2^{15}`$ words gives $`16,32,32`$ assignments on the three allowed mode choices. Dropping the priority pair gives $`24,32,32`$. Thus simply excluding the two active ends loses the count identity.
* On $`1\,280`$ ordered pairs of active rows at three and four old sites, full transversals agreed bijectively with direct old verification, including $`138`$ dead and $`66`$ singleton cases. For the old source consisting of the clause $`(1,2,3)`$, the entire original law gives conditional singleton fraction $`0.60720045`$.
* The two singleton lifts have $`(M,E,N,D)=(15,55,3085,1055)`$ and $`(32,224,13856,4576)`$. The exact independence polynomials give exceptional fractions below $`2^{-41}`$ and $`2^{-91}`$. The left-hand budget of (3), even using the upper estimate $`\min(1,\mu,6/\mu)`$ in place of the good forced weight, is less than $`92`$ in each case. A flexible word set of size three gives three maximum products at dimension $`1460`$. A dead control has maximum size six at seven tables.
* The large checks use the full lifted ternary rows, the known products from enumeration and independent raw affine columns at offsets $`-5,0,1`$. Every successful sample was checked against the actual new rows. The five products tested yielded old words checked on $`40`$ signed requests on the original two layouts. These checks use the hidden products as **controls**. They do not run the full inner activation or a promised reader.
* A separate clean return at fifteen sites used all $`31`$ odd tag sums on five buckets of sizes one through five. Independence allowed computation on the exact induced mask coordinates. The reversible test tables use the survivors. Among $`100`$ moment checks, $`39`$ contributions were negative, $`75`$ inequalities strict and $`95`$ returns had nonzero dirty mass. This tests (2) through the inner word, without the outer transversal requirement on this small graph.

Lean 4.19 at trust zero checks `FourSiteForcedSigns.connector` without axioms, and `exceptions` and `transfer` with the standard three axioms. The latter check the count loss given the set-size gap and the weighted finite inequality given (2) and the width budget. The graph reduction, distribution estimates and uniform circuit composition are handwritten. The full positive bias and both complexity-class conclusions remain open. In the conditional route, $`P=\mathrm{BQP}`$ is an external premise.
