# Balanced forced answers against every public reader at once

December 16, 2026 · Family 947 · `MISS` · r1861.

**Strengthening.** The [public index deletion test](deleting-the-least-supported-public-witness-index.md) gave at least one conflicting pair for each reader on a single short transcript. We can make a constant fraction of **all** opposite pairs conflict for every reader. The two true labels occur equally often. Even giving the readers the preceding true labels does not break the search argument.

Use a list of $G$ deterministic public readers generated and evaluated in polynomial time at the same padded size. Grant the full public input and all the signed tests in the parent. Fix a rational $`0\lt\delta\lt1`$. Write $`\rho=(1-\delta)/2`$. Choose a positive even $t$ satisfying

```math
2G\sum_{j=0}^{\lfloor\rho t\rfloor}\binom{t}{j}
\lt \binom{t}{t/2}.
```

For $`t=O(\log n)`$ on input length bound $n$, there is a deterministic polynomial algorithm on the original SAT input $F$. On every satisfiable $F$, it finds a verified solution or outputs a polynomial list containing at least one **true, balanced** transcript of $t$ distinct forced questions about that $F$ at the common size. On that transcript, **simultaneously** for every reader,

* the fraction of correct replies is strictly between $`\rho`$ and $`1-\rho`$;
* over a uniformly chosen zero and a separately chosen one the probability of equal replies is strictly greater than $`(1-\delta^2)/2`$.

The true transcript need not be identifiable. All false branches, unused questions, dead trials, printing, preprocessing and final verification are charged. NO inputs never produce a verified assignment. This is an empirical test on selected forced histories. It gives no bound on accuracy on the uniform law of histories, or on the corrected cut in `BIAS`.

The least such even length satisfies

```math
t=\frac{\log_2 G+O_\delta(1)}{I_\delta},
\qquad I_\delta=1-h_2(\rho),
\qquad h_2(u)=-u\log_2 u-(1-u)\log_2(1-u).
```

Indeed the lower binomial tail is between its last term and a constant depending on $`\rho`$ times that term by the consecutive ratios. Stirling's bounds give numerator volume of order $`2^{t h_2(\rho)}/\sqrt{t}`$ and balanced volume of order $`2^t/\sqrt{t}`$. The integer rounding in the exponent costs a bounded factor. One may scan even lengths by exact integer comparison without assuming the volume ratio monotone. The leading constant is necessary in a uniform assertion across polynomial menus, as shown below.

## Deciding which prefix to drop

Use the same list of candidate prefixes as in the parent, without being told which entries actually extend. The public parameters include the ordered prefixes, code convention, requested column and its absolute position in the transcript. Giving this last position distinct pinned representations keeps even coincident functions distinct as public inputs. Reserve space for at most $n$ positions and at most $`2^K`$ prefixes where $`K=\lfloor\log_2 n\rfloor`$. This reservation precedes the computation of $G$ and $t$. If $`t\gt n`$ solve directly. This occurs at only finitely many lengths for any fixed polynomial bound and fixed $`\delta`$. The fixed source with pinned program or the [old and moved matching test](one-cycle-on-the-same-public-names-at-the-missing-answer.md) gives the same set of extensions. Complemented trials are treated by undoing the same public sign on predictions and truths.

Now allow a reader to see the ordered earlier transcript of questions and true labels. A reply on the next column can depend on those labels, including earlier columns asked about this same list. The reply is produced before disclosing that column's true value. The reader may use all the clauses in that trial. The search simulates such a reader on every necessary hypothetical history, within its declared polynomial bound also on impossible histories.

At each restart the path so far proposes some initial segment of the true labels. With $L$ positions left let $w$ be the number of ones still required for balance. Let $`e_i`$ count prior errors of reader $i$ on the proposed path. For $`r=\lfloor\rho t\rfloor`$ put

```math
B(e,L)=\sum_{\substack{0\le j\le L\\ e+j\le r\ \text{or}\ e+j\ge t-r}}\binom{L}{j}.
```

Count **error words** for each reader but **label words** for the right side. Our strict invariant is

```math
\sum_i B(e_i,L)\lt\binom{L}{w}.
```

It holds initially. If there is only one balanced completion, the sum on the left is already zero. Append that completion by trivial forced questions with distinct pinned positions. These questions test $F$ and the specified constant on the marker. On YES they are indeed forced. No further search is required for this candidate transcript.

Otherwise use $`k=\min(K,L)`$. The available index codes are the $k$-bit words $y$ with

```math
C_y=\binom{L-k}{w-|y|}\gt0.
```

Here $`|y|`$ counts ones, and an out-of-range binomial coefficient is zero. At least two codes are available since $`0\lt w\lt L`$. There are at most $`2^K`$. Assign these codes in a fixed order before making any prediction. Every column question asks whether a solution extends one of the prefixes with that bit. All calls for this deletion use the same list.

For **every** hypothetical word $y$, simulate the readers successively under its proposed labels. Let $`E_i(y)`$ be the error word in this block. It is a permutation of the binary cube as a function of $y$. At the first position where two hypothetical words differ the predictions agree because the public input and preceding hypothetical labels are identical. Thus the two error words differ. This also proves surjectivity by finiteness. The current question's label is essential to withhold. A predictor copying it would give just the zero error word.

Consequently

```math
\sum_y\sum_i B(e_i+|E_i(y)|,L-k)
=\sum_i B(e_i,L)
\lt\binom{L}{w}=\sum_y C_y .
```

The first equality partitions error words by their first $k$ bits. Choose any index with a strict inequality term by term between its reader sum and $`C_y`$. It necessarily has $`C_y\gt0`$. Delete its candidate prefix. Save the corresponding label and error updates for the restart based on this particular deletion. They are **not** assumed in deciding later deletions within the same run.

On failure try all recorded deletion positions, starting over on the full $F$ each time with the selected hypothetical history. Each run has at most $`n2^K`$ deletions. At one position we can try all $`2^k`$ hypotheses for each reader, replaying its entire earlier state when needed. Binomial counts take polynomial time and space. The depth is bounded by $`\lceil t/K\rceil`$ blocks, a constant. The search therefore runs in polynomial time on both signs of SAT.

On a failed YES search, take at every restart the first deletion losing all solutions. Only that index could extend. All the proposed labels for that deletion were true. Applying the invariant until completion proves the accuracy inequalities. The algorithm never asks which loss was real.

## Density and the earlier integer test

Write $`T=t/2`$. Let $a$ and $b$ be the counts of replies equal to one on the zero and one labels respectively for a fixed reader on the true path. The signed correlation is $`(b-a)/T`$. The number of opposite-label pairs with equal replies is $`P=ab+(T-a)(T-b)`$. Hence

```math
2P+(a-b)^2=T^2+(a+b-T)^2,\qquad
P/T^2\gt (1-\delta^2)/2.
```

For a reader using earlier true answers these are replies in their actual order. The restriction to ordinary readers gives the public collisions without auxiliary labels.

For the [earlier weighted table](one-public-reader-that-exposes-the-complete-forced-input.md#when-the-simulator-has-to-pay-the-last-unit), take $T$ a power of two by scanning powers of two for the strict volume condition. This still gives logarithmic support. The last one-class entry has reply $`s\in\{0,1\}`$. The absolute deviation from half the addresses is

```math
D=|T(a+b-T-s)+b|,\qquad
2D\ge T-|a-b|\gt(1-\delta)T.
```

Indeed a nonnegative coefficient of $T$ inside the absolute value gives $`D\ge b`$ and $`a+b\ge T`$. Otherwise $`D\ge T-b`$ and $`a+b\le T`$. The relative deficit is thus greater than $`(1-\delta)/(4T)`$. This comparison uses the same ordinary replies, independent of where the table stores them. Nothing requires a solver to simulate a hidden membership experiment.

## Why the leading rate cannot improve uniformly

Here is the converse for readers without earlier labels or a position. For public inputs of $p$ bits put $`s=\lceil c\log_2 p\rceil`$ with $c$ a fixed positive integer. There is a uniform polynomial menu of size at most

```math
G\le 2^{sI_\delta+2\log_2 p+O_\delta(\log^2 s)}
```

that covers every consistently labeled list of at most $s$ entries, even with repetitions, at error at most $`\rho`$. The absolute correlation must therefore reach $`\delta`$ for some reader on each such list. This applies to arbitrary public bit labels on distinct questions, regardless of how they were selected. Taking $c$ large makes $`s/\log_2 G`$ approach at least $`1/I_\delta`$ in the limit of the bound. Thus a uniform leading coefficient below this cannot suffice for the support of an adverse test when one exists. If $P=NP$, some menus admit no adverse tests at all.

Grant the small-universe splitting idea in [Naor, Schulman and Srinivasan, Sections 4–5](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/splitters.pdf#page=7) and the greedy covering-code comparison of [Dantsin et al., TCS 289 (2002), Lemmas 5–6](https://people.inf.ethz.ch/emo/SatSem05/Papers/DantsinEtal02TCS.pdf#page=7). Here the positions are unknown at menu construction and the target may put unequal mass on them. The following direct accounting includes both costs.

1. **Separate the positions.** Take a binary field of power-of-two size $Q$ just above $`4ps^2`$. Regard each public string as the coefficients of a polynomial of degree below $p$. Enumerate a field point and a multiplier, and take the first $`\lceil\log_2(2s^2)\rceil`$ bits of the multiplied evaluation. For any distinct pair the fraction of collisions is at most $`p/Q+1/(2s^2)`$, by the root bound and uniform multiplication of a nonzero difference. A union bound gives an injective choice on all distinct entries of the proposed list. Charge all $`Q^2`$ choices. A polynomial search for an irreducible modulus suffices at this field size.

2. **Use short intervals.** The projected universe has $`U=O(s^2)`$ positions. Enumerate all divisions of this ordered set into $`b=\lceil\log_2(s+1)\rceil`$ successive intervals, allowing empty pieces. One division puts at most $`u=\lceil s/b\rceil`$ designated positions in each. Enumerate their proposed numbers $`j\le u`$ summing to at most $s$. The overhead is $`2^{O(\log^2 s)}`$.

3. **Cover one piece.** At the given $j$ enumerate all choices of $j$ distinct positions, arbitrary labels and positive integer multiplicities with sum at most $s$. There are at most $`(2Us)^j`$ tests. For each test a uniform table has independent error bits on those positions. Conditional on exactly $`l=\lfloor\rho j\rfloor`$ errors, the mean weighted number of errors is at most $`\rho`$ times the total multiplicity. For positive $j$ group the equally likely $l$-subsets into cyclic shifts on the $j$ coordinates. Writing $W$ for the total multiplicity, the mean in each orbit is exactly $`lW/j`$, and the orbit has size at most $j$. Thus the chance of meeting the bound is at least $`1/j`$. For $`j=0`$ one empty table suffices.

The unconditional hit probability is at least $`2^{-j}\binom{j}{l}/(s+1)`$, hence at least $`2^{-jI_\delta}/\mathrm{poly}_\delta(s)`$. Fix table bits successively to preserve at least the current mean number of uncovered tests hit. Each conditional mean can be counted exactly by enumerating the completions on at most $j$ positions. Repeat on the uncovered tests until none remain. This takes at most $`2^{jI_\delta}\mathrm{poly}_\delta(s)`$ tables by geometric decay. All the local tests can be processed in $`2^{O_\delta(s)}`$ time since $`j=O(s/\log s)`$ for large $s$.

Take products of the local dictionaries. The weighted error bound adds across the pieces. The product sizes have the claimed exponent since the $j$ values sum to at most $s$. All generation and evaluation costs are polynomial in $p$ for fixed $c$ and $`\delta`$. The construction uses no table-dependent preprocessing by a reader. Independent priority is open. The primary comparisons also included approximate universal sets, Hamming covering, splitters, mistake bounds and prediction with expert advice.

## Evidence and scope

[BalancedPublicErrorCounts](../lean/BalancedPublicErrorCounts.lean) at `cf44962f3` checks the adaptive error permutation, choice of a positive-mass index with strict inequality, terminal zero costs, density inequality and the weighted deficit. Lean 4.19.0 at trust zero reports only `propext`, `Classical.choice` and `Quot.sound`. The counting interpretations, recursion, physical program construction and asymptotic comparison are handwritten.

The [signed experiment](../experiments/balancing_opposite_public_witness_indices.py) at `a7ffa3dd7` takes two readers and $`\delta=1/2`$. Ten columns suffice by the strict test. Among all 16,384 ordered pairs of three-bit prediction trees, 9,216 pairs leave four legal first deletions, 6,144 leave five and 1,024 leave six. Reading the current truth instead of just previous labels collapses the error image from eight to one. On 64 weak reader and singleton tests, 60 found witnesses and four gave balanced transcripts.

On the seven-name physical format of the parent, the two readers take the previous normalized bit with initial zero and the running sum of prior bits plus their number modulo two. The true normalized path on the singleton source is `1001001101`. Exactly one of four proposed transcripts is true. All ten questions there are physically distinct. The first reader gives three ones on zeros and one on ones. The second gives two and one. They are right on three and four questions respectively. Both polarities agree after normalization. Another nine questions are dead. Replacing the second reader by a complete public enumeration recovers 4 on the first run. With 4 and 7 both feasible, the original menu returns 7 and the replacement returns 4. The empty source rejects in every test. All surviving words are fully lifted in both trial arms, for 100 complete checks across the signs and controls.

The [weighted restriction checker](../experiments/checking_weighted_covers_for_public_index_rows.py) uses four of eight positions at error one quarter. A greedy unweighted dictionary of eight tables covers all 1,120 local patterns at unit weights. It misses 188 at total weight five and 1,068 at six. Allowing weights in the construction gives fourteen tables covering all 16,800 tested patterns. This is the local dictionary calculation only.

```sh
python3 -B experiments/balancing_opposite_public_witness_indices.py
python3 -B experiments/checking_weighted_covers_for_public_index_rows.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/BalancedPublicErrorCounts.lean)
```

**Decision.** Under $`P\ne NP`$, for every fixed tolerance and uniform polynomial menu, these balanced common collisions exist at arbitrarily large sizes. Otherwise the bounded search with final verification solves SAT outside finitely many lengths. Conversely their universal existence precludes the polynomial solver that checks the full signed trial. This sharpens what must be true on one size if the lower route succeeds. It does not force a failure of every unrestricted uniform menu. Both class questions remain open.
