# Reading the old store separately at each changed position

December 17, 2026. BIAS, r1875. Family 947.

Allow separate computations of every reported bit, with common coins. Give them a shared store prepared from the old clauses **before** drawing the measuring rows. The number of changes on the actual pair then sets a sharp scale for getting an inverse-polynomial **difference** from the substituted score. It is possible to divide the reads across precisely those positions, without being told the genuine pair. In a signed example this gives a gap of $`7/512`$. Reusing the same addresses at identical per-bit costs gives zero averaged gap.

The two parts of the result have different implications.

* Below the scale, even with unrestricted preprocessing, the original dense generator rules out the [sufficient absolute constant](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) for this report model.
* At the scale, a signed advantage is possible with an encoding of the old word. The preprocessor receives only the old clauses. On pinned sources or the full-rank odd systems tested here it can form the encoding in polynomial time. On arbitrary old unique formulas this gives only an upper bound with unrestricted preprocessing. The argument supplies no general efficient preprocessor. It does not establish either relation between NP and RP.

## The resource and the comparison

Use the [actual signed grammar](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $`c=1`$. Here $n$ denotes the number of old names $`m_0=\lfloor m/k^3\rfloor`$, with $`m=2^k`$, so the arity of the whole print is polynomial in $n$. Fix any proper old formula with one word. Independently complement every old variable with probability one half **in those clauses alone**. This makes the old word $x$ uniform in fixed physical coordinates. Use the original independent measurements on the resulting old sites, exactly the guarded core and late computation, and fixed polarity and order, or a scrambling independent of the old flips. Placement does not encode those flips elsewhere.

Before the fresh measurement rows, a processor stores $S$ bits, any functions of the old clauses. The report accesses the flipped contents only through this store. The rest of the input is free to the report, including positions of old names, and for the lower bound even the generating data independent of the old flips. Shared randomness is allowed. Each individual bit in the mask, the description of up to $h$ corrected positions or the correction table can use $t$ adaptive bit probes **of its own**. There is no free passing of intermediate replies across output bits. The correction size $h$ is fixed. Use a fixed length description, checking the small header and table for validity and falling back to a fixed mask on malformed output. Each mask bit is Boolean. There is no global validity check depending on all mask bits. A variable stopping flag must itself be charged. We allow arbitrary computation between probes in the lower bound.

Use the [two scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores), with sign $`(-1)^{R(U)+R(U')}`$ for cut $R$ and physical endpoints $`U,U'`$, and zero without distinct full indices. For substitution, keep the print, the actual output and all coins fixed. Replace the reserved readings in the evaluation as there, avoiding the reported support. Denote by $`G(x)`$ the difference of expected real and substituted scores on that old source. The expectations are over all remaining draws. A negative difference favors real separation. We bound even $`\mathbb E_x|G(x)|`$. All promise losses are charged before conditioning.

Let $W$ bound the number of changed positions on every measured address with distinct indices, including substituted ones, outside an event of probability $`\eta`$. The other $`f-l`$ suffix bits stay zero in both experiments. Set
```math
 B(S,u)=\sum_{j=0}^{\min(S,u)}\binom Sj,\qquad
 u=t(W+O_h(k)).
```
Then
```math
 \mathbb E_x|G(x)|\le 2\eta+
       m^{O_h(1)}\sqrt{B(S,u)/2^n}.                                      \qquad (1)
```
One may use the maximum number $u$ of **distinct** probes on a joint evaluation of the header, table and the mask on the single candidate change, even with adaptivity. This version requires the bound for all candidate evaluations used, including the two values in a one-row comparison, with the same tape. The two charges are separate. No factor of two multiplies $W$.

For comparison, [Chen, Grigorescu and de Wolf, Theorems 2 and 14 and Appendix A](https://homepages.cwi.nl/~rdewolf/publ/other/cgw13_sicompfinal.pdf#page=15) simulate $t$ bit probes to solve an inner product using $`t(\log_2 S+1)+1`$ communication bits. That cost does not give the leading volume threshold for linear space. The [whole report](revisiting-signs-while-choosing-a-cut-on-the-real-pair.md) also need not fit the budget used here for one candidate. We use the elementary dimension bound for decision-tree polynomials and Walsh orthogonality directly.

## Charging only positions that matter

On the exceptional event return zero for purposes of the proof, losing at most $`2\eta`$. We use events determined by the late data alone, by checking all measured addresses together. Split into terms by the exact correction support, reserving a private chain for each aggregate away from that support. Zero a term unless the reported support agrees. Telescope over the $`26k`$ aggregate bits. At the step for one row $P$, fix everything except its coefficients on $`(1,x)`$ and the old flips. The measured aggregates are independent before the substitutions. The old store is the same function of $x$ throughout the remaining variation of $P$.

As in the [reserved-row computation](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word), guess the other readings, the part of this aggregate omitting the challenged reading and at most $h$ early taps. These guesses have a correctness indicator depending on $x$ and the freeze, independent of $P$. This uses the absence of any tapped name inside the reserved chain. For a partial XOR containing its output, guess just the other summands. For either proposed answer to the reserved chain we now know the change array and the readings at the proposed support. Any further dependence of the score on $x$ passes through the reader's probes. The guessed values need never be supplied to the reader. The support, step and guess costs together are at most $`m^{O_h(1)}`$.

Write $a$ for the true affine reading. The cost to telescope a term is its correlation with $`(-1)^a`$ times half the difference between its scores on the two alternatives. Keep these as separate summands. For one alternative invoke only the output bits needed for that score. An ordinary parity on a position outside the change cancels. Joined on the common tape and caching all previously probed bits, the computations form a binary decision tree of depth at most $u$. Even if a bound on distinct probes holds only on possible stores, the tree can be truncated on all other branches. Each leaf indicator is a product of at most $u$ literals. For every $P$ the resulting bounded row on $x$ belongs to the same real span of at most $`B(S,u)`$ squarefree monomials in the stored functions.

Choose an arbitrary orientation depending only on $x$ to realize the absolute value in (1). Multiply the common span by this orientation and the guess indicator. This does not increase its dimension and retains row norm at most one in uniform mean square. For the linear parts of $P$, the signs $`(-1)^{P\cdot x}`$ form a Walsh basis. The average squared projection of those signs onto the span is its dimension divided by $`2^n`$. Cauchy gives (1) after summation. The affine constant is an independent sign we may freeze. The argument also works for signs and layout frozen before the measurement law. It would fail if the stored functions themselves could be chosen after seeing $P$.

[SeparateProbes.dimension](../lean/SeparateProbesOnTheChangingArray.lean) verifies the finite inequality. Use the orthonormal Walsh matrix in counting norm, an orthonormal basis of the span as the columns and the coefficients of each response row divided by $`2^{n/2}`$. The squared sum is at most number of rows times dimension. Dividing by the squared row count gives the claimed bound.

## How many printed bits can work together

Write the latent vectors as $v$ and $`v+\delta`$, and suppose $`|\delta|=r=2k`$. Let $a$ be the number of ones of $v$ on the toggled positions, and $e$ the number outside. The [physical upper triangle](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#inputs-and-decisions) changes at exactly
```math
             r+\binom a2+\binom{r-a}2+re
               = k(k+1)+(a-k)^2+2ke                                  \qquad (2)
```
positions. The diagonal accounts for $r$, an internal pair changes just when the two old values agree, and a crossing pair uses the outside value. Nothing else changes.

For the ordinary generator, condition on the walk first. At any fixed address $v$ is uniform. With failure $`\exp(-\Omega(k^{3/2}))`$, simultaneously at every one of the $`2^{26k}`$ measured addresses of full change, (2) is between
```math
              (1-3k^{-1/4})kd \quad\text{and}\quad (1+3k^{-1/4})kd .
```
This follows by the binomial tail bound for $e$ and a union bound. The argument uses no independence across addresses. Thus the leading count is $`W_0=kd`$ in (1), about a factor $k$ larger than the geometric minimum.

### A legal law within one of the minimum

Keep every address, gate, coefficient slot, pad and measurement as specified. Use $`k_0=2\lfloor k/2\rfloor`$. For the first $`k_0`$ steps fix the high labels in pairs, a different group per pair. Give these steps distinct constant sites $F$ on the measured slice by using two different low values in each pair. Let each of these low values be translated by its own block of $`\log_2 L`$ suffix bits from the **unmeasured** part. The total $`k_0\log_2 L`$ fits since $`f-l=\Omega(k^2)`$. Set the initial vector to the indicator of $F$ by constant polynomials. An affine bit of the unmixed suffix can be imposed on a low label by exactly the [degree-one coefficient prescription](a-prescribed-public-advantage-without-a-known-word-or-address.md#late-coefficients-and-promise) for the high bits. Leave the remaining $`r'=2k-k_0`$ steps random as before.

On the measured slice the probability of all distinct indices is $`(d-k_0)_{r'}/d^{r'}=\Omega(1)`$ in falling factorial notation. On this event both latent words are nonzero. Equation (2) gives exactly $`k(k+1)+(k-k_0)^2`$. Use $`W_0=k(k+1)`$ here. We need the public checks for this conclusion to concern the genuine problem.

1. The fixed high pairs cancel in every $`J_z`$. For $j$ distinct roots, $`1\le j\le3`$, a zero sum requires a pairing of $`jr'`$ random visits. The union bound $`\sum_{j=1}^3 2^{2kj}(jr'/M)^{jr'/2}`$ tends to zero, since $`M\ge512k`$ and $`r'\in\{k,k+1\}`$. No high index is shared as a random variable between two of these roots, by the original independence argument.

2. For a fixed root and a choice of all the first low labels, there are $`2^{f-k_0\log_2 L}`$ available suffixes. On them the remaining low lists are pairwise independent uniform by evaluation of the other random polynomials at distinct addresses. Any specified remaining list is missed with probability at most $`L^{r'}2^{-f+k_0\log_2 L}`$ by the variance bound. Union over $`2^{2k}L^{2k}`$ complete choices still leaves failure $`2^{-\Omega(k^2)}`$. In particular all low lists occur, for every root, under the same coefficients.

3. Except with probability tending to zero every group is visited somewhere and no group has as many as $L$ visits at one root. For coverage, use just one random step and pairwise independence across roots, paying at most $`M^2/2^{2k}`$. For the maximum, a fixed count of random visits is binomial with bounded mean. Reaching $`L-2=\Theta(k)`$ costs $`2^{-\Omega(k\log k)}`$, enough for all groups and roots. Enforce distinctness by assigning low positions within each group without replacement. In the paired groups, hold the remaining steps at one common specified low list and vary the two fixed visits. Even allowing cancellations, each such group contributes $`1+\binom L2`$ possible increments independent of the others. Thus every fibre has at least $`(1+\binom L2)^{k_0/2}\ge L^{k/2}`$ changes for large $k$. For the stronger span test, at a group with a visit we can switch one hit between any two prescribed sites and keep all visits distinct. Both endpoints remain nonzero because the change has weight $r$ and $`|F|=k_0\lt r`$. This gives all within-group even changes.

4. The high vectors also span the even space affinely. For any nonconstant mask on the groups the minority sign has probability at least $`(1-(1-2/M)^{r'})/2=\Omega(1)`$. The signs across roots are independent through order $T$. The centered moment of order $T$ of the average of $N$ signs is bounded by $`(2T)^T N^{-T/2}`$ by expanding and discarding singletons. Thus both signs occur simultaneously for every such mask, with failure $`2^{-\Omega(k^2)}`$ even after the $`2^M`$ union. This gives the full affine span together with the switches.

5. In the [balanced-mask test](one-public-parity-law-with-equal-gain-at-every-legal-address.md#why-balanced-masks-suffice) the paired visits drop out. Replace the product moment $`\rho^r`$ by $`\rho^{r'}`$. The signs of any one balanced mask remain independent fair through $T$ roots. With $j$ the density parameter in that test, the expected squared error sum is bounded by
```math
               (N+1)2^{8j+1}(M+1)(r'/M)^{r'/2}=o(1).
```
Indeed $`8j\le k`$, $`N=2^{2k}`$ and $`r'`$ is even. The ideal estimate is unchanged.

Every loss above was taken before conditioning on distinctness. In particular a constant mass of draws really passes. Formula (1) bounds the signed gap for this law. It does **not** bound its absolute separation probability. For instance a supplied index in $F$ always changes on the measured slice.

## The leading probe threshold

Take polynomial $S$. In either law an inverse-polynomial matched difference requires
```math
                  \log_2 B(S,u)\ \ge\ n-O_h(k) .                       \qquad (3)
```
Here the implicit constant also depends on the required polynomial. On dense draws (3) is necessary for the sufficient absolute guarantee by [the transfer](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair), applied to each old flip. In particular a budget $`S\le n-\omega(k)`$ fails irrespective of how many probes are made. For $`S\ge n-O(k)`$ the least leading probe costs per bit for a signed difference, allowing arbitrary preprocessing, are as follows. Write $H$ for binary entropy in bits, inverted on $`[0,1/2]`$.

```math
 t=(1+o(1))\frac{1}{W_0}
 \begin{cases}
   S H^{-1}(1/c), & S/n\to c,\quad 1\le c\lt\infty,\\[0pt]
   n/\log_2(S/n), & S/n\to\infty .
 \end{cases}                                                           \qquad (4)
```
The ratio $c$ here is a space ratio. The address parameter stays one. The lower bounds follow from (3) and $`B(S,u)\le 2^{S H(u/S)}`$ for $`u\le S/2`$. For the second line substitute $`(1-\epsilon)n/\log_2(S/n)`$ into $`(eS/u)^u`$ for any fixed $`\epsilon\gt0`$. The header charge is lower order. For example at $`S=n^\gamma`$ with fixed $`\gamma\gt1`$ the denominator in that line uses $`(\gamma-1)\log_2 n`$.

### Making one measurement at the indicated positions

For the upper bounds, first prepare a code for the old word in the store. We give the code below. The second computation receives only this store via probes and the rest of the signed input with old clauses erased. Use physical order for the old positions. The location of the split can be obtained from the [old chain incidences](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#finding-the-questions-without-a-layout). For a two-stage implementation the processor already has the old subsystem. Hiding its contents from the report excludes using preprocessing results without paying for the reads. In a single computation on signed clauses the same two parts can be run once the positions have been found.

Build the [linear key and representative table](one-more-degree-on-two-signed-lists-can-select-the-genuine-pair.md#computing-a-small-table-of-physical-differences) using all recovered old positions. Take every key in the projection of rank at most $`26k`$. For each, save a representative old vector and the physical change $`\Delta`$ as a binary vector on the whole print. This uses both readings, with the guard fixed to the forced side. Test every row remaining after erasure. Abort to uniform parity on a failed check. On any original good draw the displacement argument ensures the true change is the entry for the true key.

The required old linear question $P$ can be picked directly. Form the space of binary rows annihilating the key kernel and every difference of two representatives with the **same physical change**. The root rows belong, because equality of changes implies equality of group parities and hence of roots. The linear root map has full row rank except with exponentially small probability in $n$. We need only one nonzero $P$ in this space for which the code supplies a short list of addresses whose stored bits sum to $`P\cdot x`$. Enumerate the space, of dimension at most $`26k`$, and take the first such row. Decline fairly if there is none. This choice does not depend on the stored values. On the genuine pair the answer on any representative with its change equals the true answer.

Draw $`26k`$ fair bits to pick an entry, padding the table with empty slots. Use only the first occurrence of each nonzero $`\Delta`$, leaving all other slots empty. On an empty slot or on a change too small to distribute the probes, take uniform parity. Otherwise take a uniform mask orthogonal to $`\Delta`$, obtained by fixing one pivot after drawing all other bits. At the pivot toggle by $`1+P\cdot v`$, where $v$ is the representative. Divide the list of probes as evenly as possible among the $`|\Delta|`$ changed positions. At each such position toggle the output by the sum of **its own** probed bits. The pivot participates like every other position.

On any comparison with change $`\Delta`$ this gives cut difference
```math
                         1+P\cdot v+P\cdot x .
```
On every other nonzero change the difference remains fair, since a distinct nonzero binary vector is outside the line spanned by $`\Delta`$. This uses the same random mask on all positions. A selection matching the actual change therefore contributes sign minus one. Over all selections, the conditional signed mean at any full-weight actual address covered is $`-2^{-26k}`$. At a substituted address, for each fixed exterior, the score averaged over the old flips is zero since $P$ is nonzero and the formal address is independent of $x$. These statements concern pure parity, so there are no unresolved common taps.

A useful precaution about small success probabilities is to test for a row constant on **all** equal-change classes, including changes at unused entries. Whenever the projection and the evaluation have succeeded, a chosen row cannot give the wrong sign at a matching real entry. If the exterior prevents completion, the fair fallback has zero sign. Distinct full indices already imply nonzero physical change. The probability of a matching entry is at most $`2^{-26k}`$ even if the promise fails, by keeping each target once. For the ordinary grammar the projection is valid on the erased table independently of the late coefficients. If some class has coincident endpoints one may decline the entire table. The only exception needed for recognizing the old split and for full row rank costs $`\exp(-\Omega(k\log k))`$, negligible even without the slot factor. On passing the early checks, the guaranteed late events above suffice for the negative contribution, with no cancellation required from any other coefficient draws.

### Storage for the question

* If $`S/n\to\infty`$, take disjoint old chunks of length $`\lfloor\log_2(S/n)\rfloor`$, shortening the last chunk. Store the values of all nonempty parities in each. The memory fits and one probe per chunk suffices.
* If $`S/n\to c\gt1`$ for finite $c$, take block storage length $`J=\lfloor\sqrt{\log_2 n}\rfloor`$ and message length $`p=\lceil Jn/S\rceil+1`$. The extra bit in the block message allows rounding up the block count, so $`J\lceil n/p\rceil\le S`$ eventually. We use $J$ binary columns of height $p$ such that every $p$-bit question is a sum of at most $`(H^{-1}(1/c)+o(1))J`$ columns. Store the corresponding parity values on each block.
* If $`S/n\to1`$, use the old bits themselves, retaining only the first $`\min(S,n)`$. Search for a nonzero row supported there with weight at most $`n/2+n^{2/3}`$. The first genuine root row has independent fair coefficients even after reordering. It meets these conditions with probability $`(1-o(1))2^{-\max(0,n-S)}`$ by the binomial tail estimate, an inverse polynomial. The probability of a bad early event is negligible compared with this. The favorable late tests have probability bounded below independently of that row, and the distinctness chance for each individual address stays bounded below after subtracting the unconditional cost of the late failures. Therefore this case still has an inverse-polynomial signed gap in the average specified in (1).

For completeness the block assertion follows by a covering argument. Start with $`J'=J-\lceil\log_2(2J)\rceil`$ independent uniform columns. With radius $`(H^{-1}(1/c)+o(1))J`$ the ball in $`J'`$ positions excluding zero can be made to have size at least $`4\cdot 2^p`$, by the binomial estimate and $`p/J'\to 1/c`$. Take the first radius meeting this count. Each nonzero selection gives a uniform sum and two distinct selections give independent sums. For any syndrome the chance of a miss is at most one fourth by the variance bound. Some matrix thus misses at most a quarter of the space. Adding one column can square the missing fraction, by intersecting the missing set with one of its translates chosen by averaging. After the remaining columns the uncovered count is below one, with only an additive $`O(\log J)`$ radius cost. The best such matrix can be found by exhaustive enumeration in time $`2^{O(J^2)}`$, polynomial in $n$.

The budget divisor in each case can be the smaller end of the concentration interval or the exact sparse weight. Round up the allotted probes per position. The total cost in (4) diverges, so this does not change the asymptotic formula. Limit all projections, array reconstructions, checks and enumerations by the polynomial sizes on the grammar. Count the preprocessing separately, including the input scan and any work needed to determine the old word. With polynomial-time old recovery, the whole calculation uses polynomial time and fair bits even on failing inputs. All the position routines may recompute the exterior tables with the same coins. They do not get another routine's probe results.

## A read at every physical position, and a repeated-address control

The [signed test](../experiments/probing_the_old_store_separately_at_each_changed_position.py) at `263d98dea` compares two full reduced prints with 1,236,892 names and 5,118,749 signed clauses each. Both use the 37-name unique odd system with 222 old clauses. The preprocessor takes these clauses, using their odd parity equations. The receiving routines get the unaltered exterior and the indicated reads. The generator's answers and permutation are used for separate verification.

The reduced parameter has eight latent positions, four visits and a single site per group. The first experiment initializes the same two latent positions at every address. The second uses the original random polynomials. All 65,280 nonzero increment and initialization pairs passed the weight formula independently. In the first print the 32 old keys give eight distinct changes, of weights six, eleven and eighteen. In the second there are 32 distinct changes of weights from six to 23. The code verified both original assignments on all clauses and checked both representative readings on every retained clause at every key. Complementing exactly the old clauses to the indicated representatives gave 32 genuine old settings on each print. The constant initialization is a small test of repeated columns and the weight minimum. It does not use the asymptotic supply of unused suffixes.

Here the test draws a uniform row on the three recovered root coordinates, including zero. At distinct roots the two row values disagree with probability one half, including when one root label is zero. Thus a substituted key in the same root class retains the entire true gain, and the others average to zero gain. The test verifies the fair directions separately on every different change. For all 32 true keys in both runs the separation probabilities are
```math
        \Pr(\text{real})=33/64,\qquad
        \Pr(\text{substituted})=257/512,\qquad
        \text{difference}=7/512 .
```
The stores use 37, 85 or 638 bits, with largest probe costs five, two or one respectively. The latter two use all nonempty parities on chunks of length three or seven.

On the 37-bit store, replace every separate list of reads by the prefix of the full list of exactly the same length. No position's cost changes on any tape. The maximum ratio of distinct probes between these routines is eighteen on the first and 22 on the second. Both attain the change weight for some tape. The effective question after these repeated reads is either zero or has weight at most five. Every nonzero combination of the five key rows has weight at least eleven. Consequently over the full uniform old flips a nonzero effective question is independent of the key. The zero question makes the response independent of the old word. Both possibilities give zero signed difference. The code checks this cancellation on every key by conditioning the uniform flips on that key. Merely summing the lengths of the paths would miss this distinction.

Both checks passed from the signed archive. Lean used 4.19 at trust zero with the standard axioms. The signed test concerns the projection and the stated store, with no general acquisition of the old solution.

```sh
python3.13 -B experiments/probing_the_old_store_separately_at_each_changed_position.py --signed
D="$PWD"
(cd ../math && ~/.elan/bin/lake env lean --trust=0 -DwarningAsError=true "$D/lean/SeparateProbesOnTheChangingArray.lean")
```
