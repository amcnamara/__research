# Can one false public challenge per claim defeat every list?

December 16, 2026 · `MISS` · r1869 · Family 947.

**Change to the test.** In [the three-cycle experiment](which-of-three-public-answers-can-be-certified-again.md) one bad challenge for each fixed claim can account for **every** discrepancy. Here one public SAT search must return many claims at once. The two sides read the same matrix with opposite signs. Now one bad challenge per fixed claim cannot suffice for large lists. In fact a small constant times the inverse square root of the shorter list length still forces a constant fraction of failed searches when every task is nonempty. The false challenges may differ arbitrarily between targets, with different proofs chosen after seeing every input bit.

**Unresolved operation.** Construct checkers with the stated property for the bits of the actual search on the checkers' own printed tasks. No such fitting construction is supplied. A direct prepass below rules out even local proof generators that can use short answers from an arbitrarily powerful adviser. A larger constant times the same inverse square root admits an explicit, fully successful public reader. Thus the result changes how often a *fixed target* must be exposed. It does not by itself give an unconditional disagreement.

## What is printed and what is claimed

Take $n$ a power of two at least two. Use a public sign matrix $A$ of $`K=2n^2`$ rows and $n$ columns, as specified below. Give ordinary Boolean circuits checking a proof for one sign $y$ at a named cell $`(i,j)`$, separately for the left and right tasks. Include every proof bit and gate. On the left a challenge is one row $i$, and the targets are all columns $j$. On the right a challenge is one column $j$, with all rows $i$ as targets. At each target choose a sign and any accepting proof. Independently chosen proofs compose by concatenation. Optionally allow at most a fraction

```math
\rho=\frac{1}{32\sqrt{3n}}
```

of the positions in the task to carry a sign with no proof. Round down the number of these exceptions. This condition can be tested by integer squaring. There is also a version with no exceptions.

Build one public circuit with pins for side and address, the two proof banks, gates recomputing every check and a count of the exceptions. Disable the unused bank. A proper three-clause-width encoding uses the usual gate variables and padding. For example one can include all $`2Kn`$ copies of a local check of size at most $s$, then gate the requirements by the address. The fixed truth of a pinned address and each passing proof word can be checked in polynomial time, including the computed sign below. Use a single base table, auxiliary conventions and padding for all addresses. No oracle input or hidden evaluation of the reader occurs. Public coordinate pins, slot labels and source operations are available to the reader.

Let $S$ be the deterministic, total [nested search](restarting-only-at-a-discarded-sat-prefix.md) for the proposed public menu. Allow any specified polynomial candidate procedure before it, with actual verification before returning. For the comparators with proof generators, publish the circuit boundaries as part of the public input, or use a fixed parsable syntax. Incorrect descriptions cannot cause unverified returns. Choose the mode clock and the common polynomial padding on the actual printed inputs. Invoke $S$ **once per address**. Denote left returned signs by $`L_{ij}`$ and right returned signs by $`R_{ji}`$. Define the actual output bits in sign notation by

```math
u_i=\mathrm{sgn}\left(\sum_j A_{ij} L_{ij}\right),
\qquad
v_j=\mathrm{sgn}\left(-\sum_i A_{ij} R_{ji}\right).
```

Zero scores and missing returns give $+1$. Each left claim asserts $`v_j`$ and each right claim asserts $`u_i`$. These truth values are external comparisons with a completed run, including the default for a miss. They are not supplied in the cells. In particular changing a single circuit can change the truth to be certified. The full comparison costs $`K+n`$ executions of $S$ plus polynomial arithmetic and checking.

**Hypothesis on a proposed construction.** Every task has a solution. For each column $j$, on at most a fraction $\rho$ of rows $i$ does the left check accept **any** proof of $`-v_j`$. Require the corresponding bound for each $i$ on the right about $`-u_i`$. A bound with the proof itself fixed before sampling the challenge is insufficient here. One can weaken the hypothesis to the same average bounds on **the actual proved false signs returned**, counting unsuccessful tasks as zero. Neither version requires independence of answers within a task.

**Consequence.** Choose the side uniformly and an address uniformly on that side. With probability at least $`1/192`$ the search misses a satisfiable task. At every such miss, the nested search's list contains a genuine transcript on which every mode has equal replies at two opposite forced positions. The true transcript may be different for each address. One address suffices for simultaneous failure on a common source at a single size. The new list-score bit itself need not be forced. We obtain forced positions from the entire failed SAT search. Treating the score as a promised history would not justify this step.

## Cost of being wrong in both directions

Grant [Azrieli and Shmaya, equation (2) and Lemma 4.1](https://arxiv.org/abs/1107.1520) for cancellation of the two untruncated rewards in matching pennies and the existence of unbalanced square sign matrices. Their lemma, transposed if needed, gives total absolute margin above $`n\sqrt n/60`$ on one side for every opposite sign word, for some square matrices and sufficiently large $n$. We keep the sizes and signs explicit here to bound both the margins at missing tasks and the number of false challenges that a single target can absorb.

**Matrix.** Index columns by field elements $`t\in\mathbb F_n`$. For every binary linear form on the coordinates of $`(1,t,t^3)`$ include one row with that form as sign exponent. All columns are four-wise independent fair signs under a uniform row. Odd dependencies are impossible by the first coordinate. Two distinct columns differ. A sum of two distinct field elements and the sum of their cubes determine the unordered pair, since for $`h=x+y\ne0`$,

```math
xy=(x^3+y^3+h^3)/h.
```

Thus four distinct columns cannot sum to zero either. One can find the field by trial of monic polynomials of degree $`\log_2 n`$ and their possible divisors, polynomial in the printed length. Repeated rows are permitted and retain their distinct public names.

For every fixed $v$, even one selected after looking at the full matrix, let $`z=Av`$. Summing over the **whole** matrix gives

```math
\sum_i z_i^2=Kn,\qquad
\sum_i z_i^4=K(3n^2-2n),\qquad
\sum_i |z_i|\ge K\sqrt{n/3}.
```

Indeed the fourth moment counts one equal index four times or two pairs. For the last inequality sum $`2t^3 x\ge 3t^2x^2-x^4`$ for $`x=|z_i|`$, $`t=\sqrt{3n}`$, using $`x(x-t)^2(x+2t)\ge0`$. Write $`w=-A^\mathsf T u`$. The columns are orthogonal of squared norm $K$, so $`\sum_j w_j^2\le K^2`$ by projection.

**Tally.** A true signed payoff at the left is $`u_i z_i`$. On the right it is $`v_j w_j`$. The totals cancel. On a returned task the signed payoff computed with the reports is nonnegative. Each incorrect report could increase it by at most two. If the true signed payoff is negative, its absolute value exceeds it by twice its magnitude. Thus that excess is at most four per wrong report. Charge a missing task twice the absolute true margin as an upper bound. With $F$ wrong reported cells on both sides and $`B_L,B_R`$ the sets of tasks with no return,

```math
K\sqrt{n/3}\le \sum_i |z_i|+\sum_j|w_j|
\le 4F+2\sum_{i\in B_L}|z_i|+2\sum_{j\in B_R}|w_j|. \qquad (1)
```

Even all unproved positions together cost at most $`2\rho Kn`$ errors. Hence $`F\le 4\rho Kn`$, so $`4F\le K\sqrt{n/3}/2`$. Writing $`d_L=|B_L|/K`$ and $`d_R=|B_R|/n`$, Cauchy bounds the two missing sums together by $`K\sqrt n(\sqrt{d_L}+\sqrt{d_R})`$. Consequently

```math
\frac{1}{4\sqrt3}\le \sqrt{d_L}+\sqrt{d_R},
\qquad \frac{d_L+d_R}{2}\ge\frac1{192}.
```

No single term is sampled in place of a full search here. Empty tasks would count among missing returns, so any empty mass must be subtracted.

**Forced versus flexible.** Suppose all the true vectors themselves have proofs. A returned task with strictly negative true signed payoff admits both output signs, from the reported vector and the true vector. In (1) one can instead charge nothing on nonnegative payoffs and twice the absolute margin on all negative payoffs. The same calculation with no error allowance gives mass at least $`1/48`$ of tasks either flexible or missing. So requiring every score forced and every search successful is already impossible under this stronger completeness condition.

## A direct search that the checker would have to defeat

Take the version allowing unproved positions. Fix an integer $`d\ge1`$ before fixing the search. At actual public bit length $M$ try **each cell independently**, both signs, all binary programs of length at most $`\lfloor d\log_2 M\rfloor`$, and all possible answer tapes of that length. Give the program the public task, target and sign. Simulate up to $`M^d`$ steps. Each step asking for an outside bit gets the next bit of the tape. Truncate on overflow. Keep any verified local proof. Designate positions with none as unproved. If they fit the exception allowance, fill them arbitrarily and recompute every auxiliary bit. Return only a verified full assignment. Otherwise continue with the nested search.

This costs at most $`4M^{2d}`$ program and tape pairs per target before the two sign choices, with ordinary polynomial simulation, writing and validation costs per pair for fixed $d$. The prepass works even on false claims and hostile code. It assumes only local verification and assembly, not any way of deciding which signs are true. Tapes can simulate logarithmically many adaptive bits from an arbitrary oracle. Different cells can use mutually inconsistent answers because the verified proofs compose.

Call a cell inaccessible at this budget if neither sign has any such program and tape yielding a passing proof. For **any** checkers meeting the hypothesis for this particular $S$, more than a fraction $\rho$ of positions in each missed task must be inaccessible. Therefore

```math
\Pr[\text{inaccessible cell}]\ \gt\ \rho/192
```

for a uniform side, uniform address there and uniform position in that list. If all true claims have proofs, these are actual hard witness searches even given the true sign. A proposed construction with a prover fitting the budget on every true claim cannot work. This applies even if that prover first asks for the truth bit and later reads more bits of the actual search table within the allowance. A prover that needs a long trace of $S$ or whose exponent grows with the prepass is not eliminated. The argument fixes $d$ once. It does not give a single program simulating all polynomial clocks.

For comparison, with no requirement that **one** execution determine each bit there is a simpler high-repetition test. Define a bit as the complement of the majority of the reported signs at all the challenges to that bit, with fixed defaults. At least half of those entries are then wrong or missing. That truth uses many calls to the solver and depends directly on the very list of reports about itself. It does not supply the one-call, opposite-address checkers used above.

## Ordinary escape at the same scale

The allowance for false challenges cannot be raised to an arbitrary constant times $`1/\sqrt n`$. Put no unproved positions in this example. Force all left entries to $+1$, so $`u=\mathrm{sgn}(A\mathbf 1)`$. On the right allow the truthful $`u_i`$ always. Additionally select a public set of cells on which the other sign passes. A direct reader takes the alternate sign whenever permitted.

Set $`g=A^\mathsf T u`$. To get $`v_j=+1`$ at every right address it suffices, when $`g_j\gt0`$, to reverse $`\lceil g_j/2\rceil`$ terms with $`A_{ij}u_i=+1`$. This makes the new signed sum on the right nonnegative. Thus the proposed truth is indeed the actual truth. For each column choose eligible positions of lowest current reversal count, breaking ties by name. The eligible count is $`(K+g_j)/2`$. As $K$ is even, at least $`K/2`$ eligible positions remain unchosen. The total number of reversals is at most

```math
\frac{\sum_j |g_j|+n}{2}\le\frac{K\sqrt n+n}{2}.
```

At a row's last selection at least $`K/2`$ unselected rows had at least its previous count. Thus no row receives more than $`1+\sqrt n+n/K\le 2+\sqrt n`$ reversals. For each fixed right-side assertion about $`u_i`$, the false sign can pass on at most that many of the $n$ challenges. No false left assertion passes. There is no proof dependence and no unseen row. The generator can sort the explicit rows at each column and disclose the whole allowance table. Direct inspection and recomputation of the gates take polynomial time. All addresses have honest solutions and the reader misses none. The two constants in the sufficient and adverse bounds are different.

## Verification on actual rows

[TwoSignedPublicAnswerLists](../lean/TwoSignedPublicAnswerLists.lean) at `550ef0133` and `24647f1cf` checks the signed cancellation, charges for missing rows, moment inequality, Cauchy on omitted terms and the final $`1/192`$ arithmetic. Lean 4.19 at trust zero reports only `propext`, `Classical.choice` and `Quot.sound`. The field construction, orthogonal projection, search compilation and proof-generation argument above are handwritten.

The [checker](../experiments/testing_claims_in_both_directions_of_a_public_list.py) at `bdf717317` and `24647f1cf` tests all sign words through eight columns and 48 words per larger size through 64. For 8,192 rows and 64 columns the direct construction uses 26,944 exceptions, with at most four for any single target. The combined absolute margin is 107,776, exactly four times the error count.

For the signed test take four rows and three columns. The first row is all positive. The other three have their only positive at the diagonal. This smaller matrix also has the required moments. On the right allow one reversal in each column at the next nonzero row cyclically. The left signs are then $`(+,-,-,-)`$ and right signs are all positive. Three right errors pay exactly for both margins, six on each side. The right scores tie and have actual witnesses for both signs. Block all three exceptions by one common pin. Every right output becomes negative. All twelve left entries are now false, and every marker is forced. Keeping the old truth would miss this change.

The nine-name source has 25 proper clauses. The first four names encode the side, address and exception pin. The next four give the signs with one leading positive pad on the left. Name nine flags a nonzero left address. The common marker is the parity of names six through nine, with either displayed sign. On the left this equals the required row sign. On the right exactly zero or one of names six through eight is true, so this parity reads the tie rule. No output oracle is given to the prepass. In the small test it tries words in descending order on the received conjunction. The logical address zero on the right is disabled and counted separately.

Both signed layouts on this body use 17,799 names and 69,600 base clauses. The checker recovers the source and pins and enumerates the nine-bit options. It tests 132 original signed completions including rejected controls, with 34 passes. Removing the prepass and using the earlier three weak modes on the projected nine-name predicates yields twelve misses across the two signs for each pin value. A true path is checked at every such miss. The marker comparison uses the signed body itself. The nested comparison does not print another menu verifier. Separately all 1,024 patterns of optional choices and missing rows satisfy the charges.

```sh
python3 -B experiments/testing_claims_in_both_directions_of_a_public_list.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/TwoSignedPublicAnswerLists.lean)
```

The proof still needs ordinary checkers meeting the hypothesis after fixing the actual reader. Claiming those checkers by appealing to an unchecked computation of that same reader would assume the missing step.

## Checking the four actual positions at a missed address

The [signed replay](../experiments/replaying_the_public_list_deletions_on_original_signed_rows.py) at `973a430c4` takes the projected comparison one step further. Keep the same 17,799 names and 69,600 base clauses. For each of the fourteen live address and permission settings on each polarity run the nested search twice. First use the three weak modes. Then replace their third member by a direct reader.

The four address pins leave at most one old bit undetermined in the satisfying set. A left address fixes all the signs. A right address allows only its designated exceptional position to vary, possibly fixing even that one. The address and public layout alone give a line containing the candidates. On this line any Boolean function $f$ has the affine representation

```math
f(x_0+t e)=f(x_0)+t\big(f(x_0)+f(x_0+e)\big).
```

For a point use the constant term. For each reached menu use this interpolation for invalidity as the fifth row set to zero. Independently interpolate the requested code bit on valid entries with zero on the rest to obtain the mask. Use the old-coordinate part of the tag and its constant. Four legal enabled settings of the second header number identify the three first columns and the sole possible later column. In particular the index of a hypothetical deletion is never passed as the answer. The weak modes use the sign, position and earlier answers. All printed calls including false branches admit the same interpretation.

The checker shares the identical sparse tail between the two trials, decodes from a blank layout, and checks every reached mask against the projected predicates. It enumerates the nine-name words from the supplied signed clauses and forms every completion in each pinned candidate set at both trial values. It checks the literal offsets over the two primes with the fixed inactive entries, comparing also to the original printer and individual verifier on the first four trials. The full-cost comparison allows caching by the complete public history. There were 5,856 weak-mode calls including recertification and 4,032 calls in the comparison with direct inspection. Of 366 distinct histories, 112 were dead, ten flexible and 244 forced. Of 940 full completions, 294 passed.

The weak menu missed 24 of the 28 live tasks. For each miss there were four distinct forced positions with one common word, and four of these paths admitted two common words. Their true bit sequence was $`z,1-z,z,1-z`$ at public polarity $z$. On this sequence each of the three modes gave equal answers at opposite labels. Direct inspection returned a valid source word in all 28 tasks. The cheap line reduction itself reveals a two-candidate direct search. Its success here gives no construction of such a line for a general formula.

```sh
python3 -B experiments/replaying_the_public_list_deletions_on_original_signed_rows.py
```
