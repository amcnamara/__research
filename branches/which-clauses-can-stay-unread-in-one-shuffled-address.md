# Which clauses can stay unread in one shuffled address?

December 17, 2026. BIAS, family 947, r1879.

An inspection returns an entire signed proper ternary at a chosen position. The reader gets the arity $N$ and the clause count $L$. It can choose the next position using the whole history, keep every answer and compute without restriction. Repeated inspections cost nothing extra. There is **one ordering for the whole formula**. No index of occurrences, hidden preprocessing of the order, or separate access to particular rows is supplied.

Consider the [printed family](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $`c=1`$ and fixed correction size $h$. Write $`m=2^k`$ and $`n=\lfloor m/k^3\rfloor`$ for the source and old arities. Here are two subfamilies. On each, the table gives the largest order of an omission budget $R$ compatible with the [sufficient constant](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) on **every genuine pair**. The reader must leave at least $R$ clauses uninspected on every call.

| Old constraints | Clauses $L$ in the entire print | Omission budget |
| --- | ---: | ---: |
| Several blocks with one missing triple each | $`\Theta_h(n^3/k^2)`$ | $`\Theta_h(k)`$ |
| One dense table with a planted slice | $`\Theta(n^3)`$ | $`\Theta_h(k n^2)`$ |

In both cases a sufficiently large constant in the omission budget defeats every such reader. A sufficiently small constant permits even an ordinary random parity of advantage $`\Omega(2^{-k/4}/k^{O(1)})`$ in polynomial time on the indicated family, under arbitrary renaming, polarity and order. The lower bound allows unlimited depth and arbitrary computation of every mask bit. It is distinct from the [joint gate count](one-joint-circuit-for-all-fresh-measurement-rows.md), probes to an already prepared store and passes with bounded working memory. It is a worst-case cap on distinct inspections. A small probability of reading the entire print could change the result. These families do not separate complexity classes.

## Two sources and an exterior

Call all clauses outside the specified table *exterior* here, including the old pins. Use the original layout with a fixed good [guard and private core](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#keeping-every-address-after-affine-and-quadratic-filtering). Keep the $`t=26k`$ measured sums, all private prefix chains, the suffix, field relations, raw chains, protected circuit and copies. There is one occurrence of each table clause. The aliases copy positions. They do not copy constraints on the old variables. By the [size count](getting-square-root-advantage-from-unsatisfied-dummy-prefixes.md#obtaining-the-list-from-the-formula-alone), the arity and exterior count are $`m k^{O(1)}`$, with $`N\ge m`$. Each coefficient of a measurement determines four rows whether it uses an XOR or a padded copy. Thus lengths, role indices and the number of exterior rows are independent of all random signs, holes and measurements.

Use four old spare names at the beginning. Pad pins on those names by the next two of the four cyclically. Use the first two for other pin padding. They never serve as operands of the field products. For implications use the first available spare, in particular the same first spare $p$ on the guard implications. Pad by all signs, as in the original construction. Pin unused positions to zero. These choices avoid accidental identification of a product scope with the scope of a padded implication. Layout and internal order can be fixed independently of the measurements and the hidden choices. The lower bound can use any one fixed signing independent of them, and a uniform random permutation of the clauses. The order of literals within each table clause can be fixed from that clause alone.

**Missing triples.** Choose $`B=\Theta_h(k)`$ blocks and $`q=\lfloor n/(8B)\rfloor`$. Each block has three rows of $q$ indicators, exactly one true in each. To force this, use $`q+1`$ state bits per row, pin the first to zero and last to one, and impose the integer equation “previous state plus indicator equals next state” by forbidding the five invalid triples at each step. Altogether $`3B(2q+1)+4\le n`$ for large $k$. In a block forbid simultaneous truth of each triple, one choice in each row, **except** one triple. The $`B(q^3-1)`$ negative clauses form the table. The omitted triples, called holes, specify the unique satisfying old word, including all state bits. Draw them independently and uniformly.

**Dense slice.** Take $`q=\lfloor n/4\rfloor`$. Use three rows of $q$ bits each. Pin the first two to fixed one-hot words, with true positions $`a_*,b_*`$. For every $`a,b,j`$ forbid
```math
       X_a=Y_b=1,\qquad V_j\ne T(a,b,j).
```
These $`q^3`$ ternaries form the table. Draw all entries of $T$ as independent fair bits. Exactly the $q$ entries with $`a=a_*, b=b_*`$ determine $V$. All old positions are again uniquely fixed.

Both constructions supply arbitrary proper unique old inputs to the specified generator. The reader has to work on all draws meeting the later promises. In the proof, use the parent scores on *all* draws, without selecting good measurements or accepting a wrong address. A cap promised only on legal inputs can be imposed everywhere by truncation before the excess probe and using a fixed answer on truncation.

## A reply stream before choosing the indices

Separate the public draw into named clause occurrences and the uniform permutation placing them. Simulate the adaptive reader by assigning the next unused occurrence from an independent uniform stream on the first request to a new index. Use the assigned reply on a repeated index. Continue the simulation to $`L-R`$ distinct assignments with arbitrary new indices after termination, keeping the original output. Conditional on the formula and reader tape, each placement is uniform among the unused occurrences. Thus the indexed execution has exactly the original law.

The object we expose is a **fixed length prefix of the stream**. Expose exterior provenance, including the slot within a gate, without exposing the measurement coefficients. In the table expose block numbers and seen triples for the first family. In the second expose the full sequence of cell identities and all table entries except unseen active values. All other data independent of the fresh measurement draw may be fixed as needed. The stream positions are in reply order, never supplied as physical positions. At every new measurement draw, simulate the index choices and stopping anew. An index equal to a measurement bit would leak that bit if frozen. A stopping time based on equality to a fair reply could also destroy independence.

Write $H$ for the remaining hidden choice. Its posterior given this exposure is uniform on $M$ possibilities and independent of the fresh measurements.

* For $`r_i`$ unseen table clauses of block $i$, there are $`1+r_i`$ unseen triples, one of them the hole. Every possible hole gives the same probability to the ordered prefix of that block. The choices remain independent between blocks, so $`M=\prod_i(1+r_i)`$.
* For $A$ unseen active entries of the dense slice, $`M=2^A`$.

In both cases distinct choices give distinct old words $`w_H`$. For fixed measurement data, the reader output including the correction is independent of $H$ on this conditional space. The true word and the bits at which the output is scored need not be.

## An untouched measurement for each possible correction

Use the [actual and substituted scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores), including the distinct-hit indicator. For a fixed old input $F$, let $`D(F)`$ be the difference of their means, with the common permutation experiment included. The signed gap satisfies
```math
        \mathbb E_F |D(F)|
                 \le \sqrt{2^{j_0}(2^t-1)\,\mathbb E[1/M]} ,
                 \qquad (1)
```
where $`j_0=O_h(k)`$ bits encode the correction positions and truth table. There is no term for choosing the dense mask. The expectation of the absolute value here is **after averaging the signed difference** for each old input.

For comparison, [Vadhan, Theorem 6.18](https://people.seas.harvard.edu/~salil/pseudorandomness/extractors.pdf#page=14) gives the standard leftover hash bound for one source independent of a universal hash. That directly suggests the conditional second moment. The score of a physical correction may access the hidden word itself, and its choice determines which hash coefficients are still usable.

Orient each input difference by a sign fixed from $F$ before all generation and reader coins. Fix one possible correction code $e$, without conditioning on its selection. Follow the [physical reservation](when-the-printed-address-reader-combines-overlapping-views.md#every-physical-correction-and-the-actual-cut). For each measured bit reserve one of its $`s+2`$ private chains avoiding all tapped private positions, including copies. For large $k$ this is possible. Keep fresh the constants and the coefficients on the indicators of the first family, or on the third row of the second, of the reserved chains. Freeze every other measurement bit. The remaining matrix $U$ has independent uniform entries.

Let $`Z_H`$ be the actual vector of measured bits. Distinct $H$ give distinct selected words with first bit one for the affine constant. Any two are linearly independent over the binary field. Thus $`Z_H`$ are uniform and pairwise independent over $U$, even with all the fixed offsets. For a proposed vector $z$, set the reserved answers to produce $z$. At $`z=Z_H`$ this gives the true reading. Uniform $z$ makes the substituted experiment. At fixed $z$ the difference vector of the two readings on **all** printed names is independent of $H$. Early values cancel and the only further use of the old computations is through the measured sums. The sign contributed by the correction may depend on $H$. But each required reserved answer is determined by $z$ and the other answers. No tapped private prefix of the reserved chains is needed. The correction sign, distinctness test and orientation therefore give weights $`a_{e,z}(H)`$ independent of $U$, of magnitude at most one.

Write $`p=2^{-t}`$. The contribution at $z$ before multiplying by the computed mask sign is
```math
 g_{e,z}=\frac1M\sum_H a_{e,z}(H)
                         ({\bf1}_{Z_H=z}-p).
```
The off-diagonal products vanish, giving $`\mathbb E_U g_{e,z}^2\le p(1-p)/M`$. Sum over $z$ and use Cauchy to get
```math
       \mathbb E_U\left(\sum_z |g_{e,z}|\right)^2
                        \le (2^t-1)/M .
```
Unfreeze the other measurements. This is a bound on the same original space for every $e$, with potentially different reserved chains. Pointwise, the squared bound for the selected code is at most the sum of those squares. The dense mask only multiplies each term by a sign common to all posterior choices. Cauchy once more gives (1). This argument also applies to bounded direct address scores based on the inspections, without a correction cost, even when $z$ is provided before choosing the indices. In that case run the fixed-length stream proof separately at each $z$, sum the resulting first moments, and use $`\mathbb E[M^{-1/2}]\le\sqrt{\mathbb E[1/M]}`$.

## How many answers are hidden?

For the holes, choose an integer $`R_0\ge 4(j_0+t+6k)`$ of order $k$ using a fixed upper bound for $`j_0`$, then $`B=16R_0`$. Use the last $`R_0`$ positions when $`R\ge R_0`$. At each draw without replacement the chance of a previously unhit block is at least $`7/8`$ for large $k$, since the exterior is $`o(q^2)`$ and at most $`R_0`$ blocks have been hit. The chance of fewer than $`R_0/2`$ hit blocks is at most $`2^{R_0}(1/8)^{R_0/2}`$, by summing over prescribed failure positions. Otherwise $`M\ge 2^{R_0/2}`$. Hence $`\mathbb E[1/M]\le 2^{1-R_0/2}`$.

For the dense slice, independently mark each active cell with probability $`1/2`$. Conditional on the omissions, $`2^{-A}`$ is the probability none of them was marked. Given $J$ marks, the chance the uniform omitted set avoids them is at most $`(1-J/L)^R`$. Averaging over the binomial count gives
```math
   \mathbb E[1/M]\le
         \left(\frac{1+e^{-R/L}}2\right)^q\le \exp(-qR/(4L)).
```
Here $`0\le R/L\le 1`$. Taking $`R\ge 4(j_0+t+6k)L/q`$ suffices.

Thus in either range (1) gives $`o(m^{-2})`$. Yet the [transfer on the same pair](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) lower bounds the substituted mean by $`-A_4\sqrt{k}/m`$. Attaining the sufficient constant everywhere upper bounds the actual mean by $`-2p_* B_{1,h}\sqrt{k}/m+O(m^{-4})`$, with $`2p_* B_{1,h}-A_4`$ bounded below by a positive constant. Both estimates hold after averaging the order. This contradicts (1). The coefficient in the omission budget can also be enlarged to beat any prescribed inverse power in the direct score comparison, scaling $B$ with it for the first family.

## Which operations recover the two actual readings?

For the matching controls use only the arity and the list with deletions. The algorithm knows which of the two families is under test. Let $`K_0=\lfloor\log_2 N\rfloor=k+O(\log k)`$, and budget $`b=\lfloor K_0/5\rfloor`$ guessed bits. Omit a uniform subset of the required size before reading. One can order the $L$ slots by independent $`4\lceil\log_2(L+1)\rceil`$-bit keys and decline on ties. This loses $`o(1)`$ probability for every ordering. The number of fair bits and the sorting cost are polynomial.

On either family the table variables are exactly the names with more than $`N^{3/2}`$ appearances, with high probability. In the holes case every indicator appears in at least $`q^2-1`$ table clauses before omissions. In the dense case the corresponding number is $`q^2`$, and if the omission rate is $`\rho`$, the probability of missing half of them at any name is at most $`3q\,2^{q^2}\rho^{\lfloor q^2/2\rfloor}`$. This tends to zero at the rate below. Every other name has at most the total exterior count, $`o(N^{3/2})`$. Exactly the clauses on three heavy names are table clauses. Denote this successful identification by the incidence test.

For both controls the desired final move is as follows. After fixing the indicators or dense outputs, recover the common gates and find two completions. For the correct guesses below every such completion satisfies the whole original print. The guard and core bits are zero before renaming and flipping. All the early gates and later common computations are deterministic by forward propagation, using resolution of sign-paired padding first. The [array pair clauses](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#reading-the-boundary-from-the-signed-clauses) fix the relative parities of every two unsettled cells. Branching on one gives both words. This requires no private chart of the late computations.

If the proposed words differ by a nonzero vector $`d'`$, output a uniform parity conditioned to be odd on $`d'`$. Fill one pivot bit after drawing the others. It succeeds with certainty at the true difference $`d=d'`$, and with probability $`1/2`$ for every other nonzero $d$ by binary linear independence. On failure or ill-formed data return an independent fair mask. Thus guessing wrongly never incurs a negative advantage. The guesses below locate the right vector with probability $`\Omega(2^{-k/4}/k^{O(1)})`$.

### Reading the holes

Leave $b$ slots unread. The chance of any exterior deletion is $`o(1)`$ by a union bound. Each pair of indicators from different rows within one block still occurs together in at least $`q-1-b`$ table triples. Table co-occurrence therefore gives disjoint complete tripartite graphs. The parts are the nonadjacency classes within each component. The signed literals tell which values of the indicators are active. Enumerate the missing triples in each block. The number of ways to choose one per block is
```math
                    \prod_i(1+r_i)\le 2^{\sum_i r_i}=2^b.
```
One trial with $b$ bits can assign probability at least $`2^{-b}`$ to the correct choice. Enforce those one-hot readings. This forces all state bits by the retained ternaries. To find the guard, try both values of every name in turn and accept any resulting pair of complete satisfying assignments on the retained list respecting the hypothesized indicators. The right guard trial works by propagation. With the right holes each deleted clause is already satisfied. No other complete pair respecting these indicators can give a different change.

### Repairing the dense slice

Leave
```math
          R=\left\lfloor\frac{K_0 L}{128\lceil L^{1/3}\rceil}\right\rfloor
```
slots unread. Here $`\rho=R/L=O(k/q)`$. The expected number of missing active cells is $`q\rho\le K_0/128`$. By Markov, at most $b$ are missing with probability bounded below by a positive constant. Impose the incidence test and two further events, each failing with probability $`o(1)`$.

1. No exterior triple scope loses two clauses. There are $`m k^{O(1)}`$ exterior clauses, boundedly many per scope. Two specified clauses are missed together with probability at most $`\rho^2`$.
2. No gate or constraint of the field power calculation, redundant relations or protected part with size polynomial in $k$ loses a clause. This follows by a union bound. Large raw chains and copies are handled by the first event.

For clarity, the following scope property is part of the choice of layout in this family. Each pin, XOR and padded copy occupies its own four-pattern scope. Its forbidden patterns are an affine plane on the three bits. Each other exterior scope has at most two rows. To see this, each AND uses a fresh output, its defining ternary and two separately padded implications. Keep padding distinct from its operands. In the private core each output also occurs in one check with the other two core names, on a different scope. Implications to the guard from individual markers and private bits use distinct scopes. Use separate gates with fresh outputs and simplify any repeated arguments before encoding. Pins of existing outputs use the spare pair. For the array, each fixed base test has two rows, and a given third name in a pair test occurs on that pair with at most two rows. Each alias uses its own fresh name. The only use of the first spare names as operands in the long affine circuits is in XORs and aliases, each again with its own output. No inference about arbitrary sources with repeated or overlapping patterns is needed.

On these events, for every scope with three remaining rows, their three forbidden vectors XOR to the missing vector. Restore it. This works after arbitrary polarity flips, since an affine plane over the binary field has zero total XOR. All large affine circuits, aliases and pins have now been repaired. At this point the first two rows of the dense table are fixed. The live clauses set the third row except possibly at the missing active cells. Guess all as yet unset heavy values with at most $b$ bits. On the correct branch every omitted table clause holds.

A single lost implication row can still matter. Guess the signed guard $g$ and the unsigned padding name $p$ as follows. Choose an exterior clause uniformly, then one of its ordered pairs of distinct literals, using fixed length draws with decline on excess. At least $`3\lfloor m/108\rfloor`$ surviving clauses are implications from private names with $g$ positive and spare $p$, as each such implication has two padded copies. Thus the correct guess has probability $`\Omega(1/k^{O(1)})`$. Set the literal $g$ false. In every clause carrying that literal and either polarity of $p$, force the third literal to be true. On a correct guess this is valid even if the opposite padding row is absent. Indeed the guard is outside the old variables, does not serve as padding, and is skipped by later raw coefficients. Its positive appearances here are precisely the padded implications from private variables, markers, core AND outputs and the relevant direction of its alias. All private values and gate outputs at the guard now have their required zero readings. Other deleted private constraints are satisfied automatically. The final propagation above therefore recovers the real pair. The procedure uses no chart, locations, or report of which slots were critical.

In both readings bound the occurrence tables and all propagation sweeps by polynomials in the explicit list size, rejecting arity greater than $`3L`$ before allocation. The holes procedure can index the choices by mixed radix, capping the product at $`2^b+1`$. On malformed data decline for any failed size, shape, guess budget or completion check. Each propagation round must fix a new bit or stop, and the array guess is only a single binary branch. No unbounded sampling or enumeration is required.

## Direct checks

[Python](../experiments/inspecting_the_last_unknown_clauses_on_a_signed_address.py) compares $`4320`$ adaptive histories on five shuffled slots with their simulated streams. The four possible first indices reveal the reserved value. The same $`198`$ exposed stream prefixes have the same posterior law at every value. The test checks the weighted second moments over $`16384`$ two-bit measurement seeds per reserved choice, including selection between the two choices after both are known. It also sums the dense hypergeometric tail by both formulas through $`519`$ slots. Three deletions on a reduced $`1429`$-clause old holes instance leave six candidates, one correct.

The `--print` control uses the reduced five-bit address on $`552240`$ names and $`2288787`$ signed clauses. It uses a finite degree band and the correct branch for the signed guard, pad and two remaining output bits. The ordinary reduced fixture puts field bits at the first two indices. Padding products with another operand there gave scopes of three and five occurrences, outside the scope property above. This check pads those products on a separate spare and forces the two tested measurement coefficients to exhibit both XOR and copy. Nine deliberate deletions hit three implications, two active cells, two pins, one padded copy and one XOR. The four completed planes had effective arities $`1,1,2,3`$. The reading left $`14`$ array bits unsettled, then recovered both complete signed words and gave a separating parity. The clean signed archive reproduced this output. It tests the deterministic repair steps, without estimating the growing success probability.

[Lean](../lean/UnreadAddressClauses.lean) checks the weighted diagonal sum and selection after unfreezing with Lean 4.19 at trust zero using only the standard three axioms. The independent permutation and the scope analysis are mathematical arguments above. A free preprocessing pass over the entire list or a location oracle for the table is outside the inspection result.
