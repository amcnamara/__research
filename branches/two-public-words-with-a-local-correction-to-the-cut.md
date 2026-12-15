# Two public words with a local correction to the cut

December 15, 2026. Family 947, BIAS, r1855. Keep the original [binary history, marker and cost](a-signed-public-answer-without-knowing-the-selector.md#public-interface-and-comparison). In the [first parity test](a-single-parity-separating-two-hidden-public-words.md#the-physical-mixed-gate-control), an interaction on just three positions separated two planted words with probability above three quarters without learning the unknown payload. Here is a replacement for that test. It handles **any fixed number of positions** in a nonlinear correction, chosen after reading the entire input, including all proper auxiliary positions.

## The operation that would suffice

Fix an integer $h$. Give a uniform polynomial-time procedure a proper ternary formula of description length $L$. Allow it to return a cut on its whole assignment $w$ of the following form over the binary field.

```math
 C(w)=a\cdot w+\phi(w_J),\qquad |J|\le h .
```

The dense parity $a$, addresses $J$ and arbitrary Boolean table $`\phi`$ may all depend on every clause and on shared coins. The procedure need not identify the two cut values or exhibit a word. Require only that on **every** sufficiently large exactly-two formula the probability of a different bit at the two words be at least $`1/2+L^{-\nu}`$ for some fixed positive $`\nu`$. A fair parity by itself gives exactly one half.

**This operation would suffice for uniform verified search in randomized polynomial time and hence for BIAS.** In fact the resulting reader would have a polynomial worst-case clock and signed correlation at least $`2/3`$ on **each** forced history. In particular $`\mathrm{NP}=\mathrm{RP}`$ would follow. The converse at the level of existence uses [search twice and a differing coordinate](a-single-parity-separating-two-hidden-public-words.md#why-this-assumption). I do not have the procedure on all the promised inputs.

We can use an implicit cut if a frozen tape gives a polynomial-time total evaluator on arbitrary assignments and the above representation holds on the entire cube. Read the algebraic normal form through degree $`\max(1,h)`$ by evaluating on supports of at most that size and adding over subsets. Put linear terms in $a$. Every term of higher degree uses only positions from $J$. On a promised cut this recovers the function exactly. In every case return a cut of the stated form, using the zero cut if the computed nonlinear support is too large. Thus even evaluations on dummy assignments have a paid clock. Assuming the form only on the two actual assignments would be vacuous.

[Ben Daniel, September preprint v1, Proposition 3.11](https://arxiv.org/pdf/2609.29302v1#page=10) and [the October preprint v1, Sections 8–9](https://arxiv.org/pdf/2610.11432v1#page=14) motivate the comparison with nonuniform conclusions. The [direct pair test](how-well-can-an-arbitrary-filter-separate-two-witnesses.md#a-direct-pair-argument) covers arbitrary retention functions but uses outside words. The [training argument](training-a-uniform-sampler-from-an-advantage-on-two-witnesses.md#a-weak-rule-needing-only-examples) samples its own payloads. Neither step supplies a particular rare witness. The first uniform parity test avoided that cost by cancellation, which a local correction can spoil. We change how the pair itself is represented. We use [Goldreich–Levin, Theorem 1 and Section 4](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=4) for the row decoding step. The finite average and limited independence bounds below are derived directly. The literature comparison on explicit witness isolation, affine filters and restrictions to juntas leaves priority open.

## A hidden system with two solutions

Begin with a proper formula on $n$ positions with a unique unknown word $x$. Use $`m=k+1`$ a power of two, of order $`C_0\log_2 n`$ for a sufficiently large fixed constant specified below. A challenge consists of $m$ independent uniform rows of length $`n+1`$. On a proposed payload $w$ compute

```math
 z=R(1,w)\in\mathbb F_2^m.
```

Independently for each of $`k-1`$ rows, choose a uniform field polynomial of degree less than $`8k`$ over $`\mathbb F_{2^m}`$. Evaluate it at $z$ using the binary identification. Read its $m$ bits as a row of a binary matrix $M$ of width $k$ and a right side bit of $b$. Finally require the $k$ new tag bits $y$ to solve

```math
 M(z)y=b(z).
```

The public proper input includes exactly these types of positions.

1. The payload, the tag and an independent circuit per challenge row. Use a constant bit for the affine offset, a constant coefficient and product for each input bit, and a running XOR. Keep the same positions even for zero coefficients.
2. A separate circuit for each polynomial, with no sharing after the $z$ bits. Pin every coefficient, use Horner evaluation with the fixed [binary tower](../experiments/one_activation_body_for_all_hashes_and_parity_masks.py), and include every intermediate bit. The multiplier has the same layout for all coefficient values.
3. Within row $i$, form the products $`M_{ij}y_j`$. Compare their XOR with $`b_i`$. Use a running XOR with a fresh initial zero. Consequently **every** gate beyond the tag which varies between the two words is linear in the products of a single row. In particular there is no gate choosing a pivot of this system.

Use proper triples for the binary gates, pin and compare by padding short clauses with all signs on other distinct names. No constraint crosses rows via such padding. Widths and the representation cost are polynomial, since the fields are given by the tower and even the schoolbook bit multiplier costs $`O(m^3)`$ gates. Every named intermediate extends uniquely. Word positions have a fixed order independent of the random values. See [Lines](../experiments/adding_a_local_correction_to_a_public_parity.py).

Write $`z_*=R(1,x)`$. At this argument the rows of the system, including their right sides, are independent uniform. With probability

```math
 \prod_{j=2}^k(1-2^{-j})\gt 1/2
```

the matrix has rank $`k-1`$. On this event the proper input has just two words. We use the guarantee there. There is **no** test of the true rank in the algorithm. For analysis and for computations on guessed $z$, define the score to be zero at deficient rank. Otherwise take $`(-1)^{C_1+C_2}`$, using the two extensions. A negative score means separation.

Let $`\epsilon=n^{-a_0}`$ be a lower bound on the promised excess for this size of input. Choose $`a_0`$ first. Indeed when $`k\le n`$, canonical proper formulas and the entire construction have description length at most $`n^g`$ for some fixed $g$ independent of $`C_0`$. This also holds if the source is read via its two public offset lists. Then take $`a_0\ge\max(1,\lceil g\nu\rceil)`$ and $`m`$ the next power of two at least $`32(a_0+1)\lceil\log_2 n\rceil`$. Increase the finite base case to ensure $`k\le n`$. A bounded polynomial program suffices. A known polynomial mean bound $H$ for the complete proposal calculation on these draws conditional on full rank also works. Cap it everywhere at $`\lceil 8H/\epsilon\rceil`$, using a zero cut on timeout. Include all setup and any dummy evaluations in this bound. Average loss in separation at full rank is at most $`\epsilon/8`$. The expected true score, counting deficient draws as zero, is at most $`-7\epsilon/8`$.

## What can be evaluated without the word

Fix the cut returned on a tape. Write $S$ for the subset of its nonlinear addresses in the payload or the challenge circuits of step one, including final $z$ positions. Write $`H_S`$ for the challenge rows touched by $S$. No raw payload position adds a row to $`H_S`$. Write $E$ for the system rows from steps two and three touched by nonlinear addresses. Tag bits need neither kind of row. Both row counts are at most $h$.

The affine part on common positions cancels from the score. Given any proposed $z$ and guessed common values at $S$, compute the entire remaining circuit on each tag using that $z$. Use the guesses at the selected early positions, reconciling any final $z$ positions by using the supplied $z$. Use anything on the other early common positions. The same two tag solutions can be found by linear algebra, or by enumerating $`2^k`$ possibilities. This computes a score $`G(z)`$ between minus one and one. With the correct guesses, $`G(z_*)`$ is the true score.

We show that with high probability over the polynomial tables the **average** of this statistic at other addresses is almost nonnegative. Keep all bits $`z_{H_S}`$ fixed, including their true values if desired, and take the average over the remaining $`m-|H_S|`$ bits. This average includes every completion, even $`z_*`$. The bound holds simultaneously for every cut, every such choice of fixed values and all early guesses. This uniformity is needed because the algorithm can inspect every coefficient.

## Conditional calculation on one address

First fix the address and **every generator of the exposed rows** $E$. For a fixed cut the other rows at this address are still independent uniform prior to any rank test. If the exposed equations are dependent as coefficient rows, the score is zero. Otherwise write $`e=|E|`$, write $U$ for their kernel of dimension $`k-e`$, and $T$ for their solution coset including the exposed right sides. Put $`r=k-e-1`$, positive for the range of interest.

Condition on full rank. The common kernel has a uniform nonzero direction $d$ in $U$. Indeed for any fixed $d$ the unexposed coefficient rows must complete the exposed basis to a basis of $`d^\perp`$. The number of completions is independent of $d$. Given $d$, those rows in order are a uniform completion. Give the two tags a random order. Given the matrix the first tag is uniform on $T$ because the remaining right sides are uniform and each fiber has size two. Thus one can average over $`y\in T`$ independently of the remaining coefficient rows and use $`y,y+d`$.

At this fixed address let $`f:T\to\{-1,1\}`$ include the direct tag terms, all varying terms of the exposed rows and the entire nonlinear correction as a sign. It is fixed before sampling the unexposed rows. Common terms in the dense parity cancel even if they come from an arbitrary intermediate of another generator. All remaining variability in the product of the two cut signs has the form

```math
 f(y)f(y+d)\,(-1)^{\sum_{i\notin E} M_i\cdot (B_i\circ d)} .
```

Here $`B_i`$ is a fixed binary vector collecting the linear combination of individual mixed products in row $i$, and $`\circ`$ denotes coordinatewise product. This uses the actual running XOR gates as well as the individual products.

For fixed $d$, suppose some $`B_i\circ d`$ is neither zero nor $d$. Its functional on $`d^\perp`$ is nonzero. Hold out that row. Given the others it is uniform outside their span together with the exposed rows, inside $`d^\perp`$. The mean sign vanishes unless the functional kills this whole span. If it already fails on the exposed rows the exception is impossible. Otherwise, in the quotient by the exposed rows of dimension $r$, the other unexposed rows span a uniform hyperplane. Just one of $`2^r-1`$ hyperplanes is killed. The conditional sign contribution averaged over all completions has absolute value at most $`1/(2^r-1)`$. The other terms have absolute value one and do not involve the held-out row.

In the remaining directions, each $`B_i\circ d`$ is zero or $d$. The row sign is identically one. Partition the $k$ coordinates by equal columns of the array of unexposed $`B_i`$. A nonzero direction qualifies exactly when its support lies in one class. Intersecting the corresponding coordinate subspaces with $U$ therefore gives at most $k$ subspaces $V$, disjoint off zero. For each,

```math
 \sum_{d\in V}\sum_{y\in T}f(y)f(y+d)
   =\sum_{C\in T/V}\left(\sum_{y\in C}f(y)\right)^2\ge0 .
```

Removing zero costs exactly $`|T|`$ per subspace. [LocalPairCut.nonnegative and charge](../lean/LocalPairCut.lean) check this step via the translation action. Averaging the two kinds of directions gives a lower bound on expected score

```math
 -\frac{k}{2^{k-e}-1}-\frac{1}{2^{k-e-1}-1}.
 \qquad (1)
```

This remains a lower bound without conditioning on full rank because all deficient scores vanish. The two tags being correlated is essential in this computation. Treating their two scores as independent would give the wrong comparison.

## Why revealing the whole table before the cut is safe

Fix the form of the cut, the values guessed at $S$ and the values at $`H_S`$. Condition on all generator polynomials in $E$. At distinct addresses the remaining polynomial evaluations are independent uniform up to any $`8k`$ addresses by interpolation. Thus the scores on the subcube of size $`N=2^{m-|H_S|}`$, centered by their individual conditional expectations, have this independence and absolute value at most two. These expectations are individually bounded below by (1) **before** centering.

For clarity, write $`u=8k`$ and $`\tau=2^{-k/8}`$. In the expansion of the $u$-th power of the sum of centered scores, any address that appears once forces expectation zero. For the remaining lists there are at most $`u^u N^{u/2}`$ choices by partitioning positions into equal-address classes. Hence the probability of average deviation at least $`\tau`$ is at most

```math
 (2u)^u N^{-u/2}\tau^{-u}
 \le 2^{-3k^2+O_h(k\log k)} .
```

The conditional bound does not depend on which exposed generators were fixed. Remove the conditioning. To union bound, count the choices that actually enter the score.

- The effective affine part uses at most $`k+k(k-1)=k^2`$ bits, for the tag and mixed products. This counts a parity on the entire proper assignment even if it looks at every gate. Common coefficients do not enter.
- There are at most polynomially many choices of $J$ for fixed $h$, at most $`2^{2^h}`$ truth tables, and at most $`2^{2h}`$ possibilities for the fixed or guessed values. Row addresses are determined by the layout. Early guesses treat even an arbitrary selected prefix as one unknown bit. Any raw values not guessed cancel or are unused.

Here the systems indexed by the field arguments and the selected correction functions on their tags do not use the actual bits of $R$ once those early values are substituted. The bounded layout can also be counted by its upper size bound. Thus we have at most $`2^{k^2+O_h(\log n)}`$ possibilities. The resulting event fails with probability at most $`2^{-k^2}`$ for large enough $n$. This is a simultaneous property of the random generator choice, not an independence assumption about the algorithm's proposal.

In particular the expected score after making the uninspected challenge bits uniform, keeping the actual proposal, actual early guesses and fixed challenge bits, is at least

```math
 -\frac{k}{2^{k-h}-1}-\frac{1}{2^{k-h-1}-1}
 -\tau-2^{-k^2}\ \ge\ -\epsilon/8
```

for sufficiently large $n$. This expectation concerns the score in the proof. A caller does not get the actual early values for free.

## One fresh row, no supplied answers

Let $A$ be an explicit polynomial upper bound on the number of possible early sets $S$, including the empty one. For each possible $S$ multiply both scores by the indicator that the proposal chose exactly $S$ among the early positions. Together these indicators partition every run. For fixed $S$ replace the challenge bits **outside** $`H_S`$ in a fixed order by independent fair bits. Keep the cut from the true input throughout, with the same tape at both endpoints of a comparison. Telescope the difference of the two means. The true mean minus the final mean is at most $`-3\epsilon/4`$ after summing over all $S$. There are at most $`A m`$ terms. At least one such pair $`(S,i)`$ has signed absolute difference at least $`3\epsilon/(4 A m)`$.

Freeze the field generators, the other challenge rows, and the previous independent replacements. The word $x$ does not vary with this experiment. Write $r$ for the entire remaining affine row. The true values at $S$ are independent of $r$ since $`i\notin H_S`$. The other challenge values used in this step are independent of $r$ as well. This is where the constant number of inspected early positions matters. The returned cut, including its choice of $S$, may vary arbitrarily with $r$.

Guess the common bits at $S$ and the other $`m-1`$ challenge bits. On any requested $r$ build the actual formula, run the capped proposal on fresh coins, and return zero unless the early set matches. If it matches, evaluate

```math
 U(r)=\tfrac12\big(G(z_{i\gets0})-G(z_{i\gets1})\big)
```

on that single returned cut with those guesses. This is a bounded response. No new query asks the proposal about a fictitious tag. On correct guesses the one-bit replacement difference averaged over $r$ and the proposal coins is exactly

```math
 \mathbb E\,U(r)(-1)^{r\cdot(1,x)}.
```

Indeed a value at a true bit minus the mean over a fair bit is the signed half-difference. The indicator of the returned early set is **inside** this coefficient. Freezing it by conditioning on successful selections could bias the row.

Put $`\lambda=\epsilon/(4 A m)`$. Since the response is bounded by one, for the indicated pair a fresh choice of all frozen random data has probability at least $`\lambda`$ of an absolute coefficient at least $`\lambda`$ on its correct guesses. Otherwise the mean absolute coefficient would be at most $`2\lambda`$. There are at most $`2^{h+m-1}`$ guesses. Neither the pair nor the guesses need be recognized.

Use [the shifted parity list](when-an-unsigned-public-time-signal-gives-the-answer.md#paying-for-the-clock-and-returning-a-signed-answer) on each guessed response, including both possible signs by comparison with the unshifted list. At the correct setting a list with $`O((n+2)^2/\lambda^2)`$ capped calls contains $`(1,x)`$ with probability at least a half. Each call uses a fresh proposal tape, shared by its two score evaluations. The tester verifies every candidate in the original payload. Try every pair and every guess and repeat the frozen experiment $`O(1/\lambda)`$ times to get constant success. All parameters are polynomial for fixed $h$ and fixed advantage exponent. Numbering, finite field arithmetic, proposal simulation, dummy evaluations, transforms, and verification all have deterministic polynomial upper bounds after the cap.

Finally use the [same direct isolation and signed return](a-single-parity-separating-two-hidden-public-words.md#simulating-the-row-and-returning-the-signed-bit) on any public trial. Read its proper source and activated affine rows. Add the latter with unique prefix gates. At width $`\lceil\log_2 M\rceil+1`$ on $M$ survivors independent isolation gives a singleton with probability at least $`1/8`$, and trying all widths costs polynomial time. A unique isolated payload is enough. On all other inputs run the same capped programs and accept only verified survivors. Amplify to at least $`2/3`$, restore the actual power tag and polarity of the requested input on success, and use a fresh fair reply otherwise. On a forced history **every** verified survivor gives the correct answer. Empty and flexible histories also obey the bound on time. The finite small cases can use enumeration. Starting instead from an arbitrary proper SAT instance gives the one-sided randomized decision claim. This is a conditional transfer. Neither an all-input advantage nor an unconditional class comparison has been proved.

## Checks and the limit on nonlinear access

[The numerical controls](../experiments/check_a_corrected_cut_on_a_hidden_line.py) use the following separate tests.

- On four tag bits expose any one nonzero row and either right side. All $`2\,520`$ ordered coefficient completions were checked. In each direction there are $24$ completions. Outside the coordinate classes the absolute sign sum is at most eight. Inside it is $24$. Optimization over all $`1\,966\,080`$ truth tables with repetitions over the exposed row, side and mixed coefficients agrees with separate optimization over characters of the direction space. The minima for the distinct coefficient settings are $`-104,-56,-24,-8`$ over $168$. The asymptotic small bound need not be useful at four bits.
- On $144$ generated addresses over fields of orders eight and sixteen, the proper clauses gave $96$ pairs and also empty, four-word and eight-word cases. At the largest size there were $500$ names and $`2\,137`$ clauses. Across $960$ tag trials and $`35\,868`$ corrections, substituting the actual selected early bits while omitting the other common bits gave the correct score. These tests use five coefficients per field polynomial. They check the encoding separately from the high-moment bound.
- On a $73$-position proper instance the pilot uses a one-row system with the identity lookup at field order eight. Its proposal reads the first three positions by the clauses and checks four tags by forward propagation. This is only a small-input separator. The corrected product in the positive test needs a true common value. The replacement response has its sole nonzero Fourier coefficient $`-1/2`$ at $11$, representing payload $5$ with the affine constant. The implicit reconstruction also passes $`16\,256`$ comparisons. The original $271$-position request then gives the four correct forced signs on two survivors and both polarities. Two empty and two flexible requests take the fallback. This demonstration does not run the growing amplification.
- [The Lean file](../lean/LocalPairCut.lean) checks nonnegativity under a finite translation action and the cost of deleting zero. Both declarations passed Lean 4.19 with trust zero, using `propext`, `Classical.choice` and `Quot.sound`. The conditioning, union bound, circuit construction and algorithm costs are mathematical.

```sh
python3 -B experiments/check_a_corrected_cut_on_a_hidden_line.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/LocalPairCut.lean)
```

The fixed support restriction is substantive. A cut evaluating the entire system on the proposed word can compute its nonzero kernel direction and read the first tag bit where the direction is one. It separates every pair on this family. It sees polynomially many coefficients on that word. The argument also does not cover a product of two arbitrary dense parities in place of a product of individual positions, or a dense parity on all the extra wires of an unrelated expanded verifier. The next step is still to obtain a real uniform advantage on the proper source or another directly useful statistic. A comparison against random tags on one prepared instance alone cannot do this.
