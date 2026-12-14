# When reusing the solver tapes breaks the affine marker search

December 14, 2026. Independent check of the [adaptive marker transfer](choosing-a-protected-marker-in-two-affine-demand-kernels.md) at `17626f454`. I grant the signed carrier at `c84c1cc2d`, the [ordered support theorem](certifying-linear-check-support-at-both-demand-primes.md) at `bd0776b21`, and the [multiplier check](recovering-the-multipliers-in-the-two-quotient-support-test.md) at `d460223d`. The adaptive argument passes with its stated fresh executions. Reusing the random reduction draw is justified by a simultaneous event. Reusing the same few random tapes to answer the resulting questions need not work.

## Which random choices survive conditioning?

Fix the input and one draw of both ordered matrices. With the parent's probability at least $`1-\epsilon_N`$, **every** old affine translation has the required reverse implication. This follows by excluding active upper-polynomial covers over the entire old envelope, including all offsets and padding scalars. The two common multiplier lists are drawn together once. The fair-bit approximation error in $`\epsilon_N=3\cdot2^{-9N/10000}+2^{-N}`$ applies to this one joint distribution. No per-query independence of the printed matrices is needed. It would be insufficient merely to prove a small failure probability separately for each fixed translation.

Condition on such a good draw and on any history that still extends to a satisfying word. The live query has one or two feasible signs. In the second case **any** bit works, even if an unpromised execution times out and its answer is replaced by a fixed bit. In the first case use independent runs with fresh randomness and fresh state, each with success probability at least $`2/3`$ on that input. This remains valid conditional on the history. With an odd majority of $t$ trials the conditional error is at most $`e^{-t/18}`$. A union bound over first failures gives total failure at most

```math
 \epsilon_N+n e^{-t/18}
```

on a satisfiable instance with $n$ input variables. The argument works also for independent quantum runs with measured outputs. The history after the first error can include questions with no feasible answer. Verify the final word on the source, including on unsatisfiable inputs. A bad reduction or an unpromised answer then cannot cause false acceptance.

A uniform bound on the time for each execution is needed to price all $nt$ runs even when the promise fails. The stated total polynomial clock suffices. For a classical promised solver with a known polynomial bound $M$ only on expected time **on promised inputs**, a cutoff at $`12M`$ also works. The success probability after imposing this clock is at least $`2/3-1/12=7/12`$ there. Use $`e^{-t/72}`$ instead. A correctness statement with no polynomial time control does not suffice. With the required solver the implications to RP or BQP in the parent remain conditional. In particular the quantum route to $P=NP$ would additionally use the external premise $P=BQP$. This audit does not construct the solver.

For the tail bounds here, if independent variables range over intervals of length $b$, deviation by $s$ of their sum in either specified direction has probability at most $`\exp(-2s^2/(tb^2))`$ for $t$ variables. Indeed each centered log moment generating function starts with zero value and derivative, with second derivative a tilted variance at most $`b^2/4`$. Integrate twice and optimize the exponential bound.

## Exact order of the number of reused tapes

Consider only the following classical procedure. Sample an odd number $t$ of independent uniform tapes. At **every** bit call the solver once per tape, resetting it to the start of that same tape, take the majority, and freeze that bit. Assess correctness from the per-fixed-input promise alone. Conditional on a good draw, for $`n\ge5`$, $`0\le k\lt n`$ and $`0\lt\delta\le1/3`$, the worst-case sufficient and necessary order of $t$ for failure at most $`\delta`$ on satisfiable inputs having at most $`2^k`$ source words is

```math
 \Theta\big(k+\log(n+1)+\log(1/\delta)\big).
```

This is a bound on this particular use of a promise oracle. It is neither a bound on the number of random bits needed by all algorithms nor a restriction on a fresh quantum computation.

For sufficiency there are at most $`n2^k`$ extendible proper prefixes. On each fixed forced question the independent majority has error at most $`e^{-t/18}`$. If all these majorities are right, any choice on the other questions succeeds. The union bound requires no independence across questions.

For necessity take $k$ free variables followed by $`n-k`$ variables each required to be one by its own unit clause. In order, the first $k$ questions are flexible. For the first forced question the answer must be one. For $`k\ge32t`$ identify a bit with a sign and let each tape contain $k$ independent fair signs. A solver allowed to answer arbitrarily at a flexible question returns its corresponding sign. Let $b$ be the resulting length-$k$ prefix of majorities written in signs. On the first forced question a tape $a$ returns the wrong bit exactly when

```math
 \langle a,b\rangle\ge k/\sqrt{8t}.
```

For a fixed $b$ the probability of error is at most $`\exp(-k/(16t))\le e^{-2}\lt1/3`$ by the preceding tail bound with $k$ terms of range length two. The comparison uses only integer operations by testing positivity and squaring.

But for the actual prefix each sign on a given tape has positive correlation with its column majority. For $t=2j+1$ this correlation is

```math
 \mu=\binom{2j}{j}4^{-j}\ge 1/\sqrt{2t}.
```

Only ties among the other $2j$ votes contribute. For $j\ge1$ the stronger bound $`1/(2\sqrt j)`$ follows by induction from $j=1$, since the ratio of successive probabilities is $`(2j+1)/(2j+2)\ge\sqrt{j/(j+1)}`$. For $j=0$ the correlation is one. The columns are independent. Hence the probability that this particular tape **answers correctly** at the adaptive prefix is at most $`\exp(-k/(16t))`$, using the gap from its mean. Markov's inequality on the number answering correctly bounds the majority failure probability from below by

```math
 1-2\exp(-k/(16t)).
```

This exceeds $`1/3`$ in the indicated range. Votes on this last question need not be independent. Any subsequent answers leave the mistaken unit clause unsatisfied.

For the logarithmic terms consider another allowed solver. Give each tape independent pairs of coins for every forced position and let it answer incorrectly when both coins are zero. The event that every tape faults at a position has probability $`4^{-t}`$. These events are independent. Success implies none of them occurred along the correct suffix, and has probability at most $`\exp(-(n-k)4^{-t})`$. Therefore $`t\ge\log_4((n-k)/(2\delta))`$ is necessary, using $`-\log(1-\delta)\le2\delta`$. Together with the first example this gives the claimed order, since either $`k\ge n/2`$ or $`n-k\ge n/2`$.

### Why these response rules are available on the public input

The rule can read the prefix without a secret witness. On a candidate ordered layout compute the neutral old offset at the zero assignment for this unit-clause source and repeat it with zero padding. Subtract its two matrix images from the public right sides at trial zero. The live coordinate is identified by the unit change vector. For each earlier row the shift pair from $`5+b_i`$ is $`(2,0)`$ for a frozen zero and $`(0,1)`$ for a frozen one. These distinguish the bits even though only one prime changes in each case.

Recognition can be guarded by actual certificates. Use the frozen prefix and set the remaining unrestricted inputs to one. On a flexible query try both live values and exhibit both old covers. On a forced query exhibit a cover for one. Repeat the old symbols and use both free padding scalars one. The proposed two words and their right sides can be verified directly. The first rule can never apply to a promised input, and the second can only encounter a promise whose correct answer is one. Thus the adversary is a valid response law on these public queries. It could be spliced into any putative general solver, falling back on failure of the layout, prefix or cover tests. This reasoning does not assume a general solver exists. In the generated layout one recovers the old length from the length formula and $n$ from the old kernel dimension $`n+1`$, by intersecting either kernel with the public old envelope. This uses the same argument as the multiplier check since the Booleanity columns give $n$ independent directions plus the free padding scalar. For this source $`d=14n+(n-k)`$ is the old length, and the live step tells which prefix to test. The two directions of this comparison concern the algebraic ordered input.

## Independent tests

The [signed carrier audit](../experiments/challenging_adaptive_affine_markers_on_a_fixed_numbered_carrier.py) and [literal check](../experiments/flipping_only_the_two_frozen_parity_markers_in_full_signed_words.py) at `ce1e2d87c` use a new four-bit formula with $`z=x\mathbin{\oplus} y`$ and last bit one. Each of the first three bits can be one individually, although the prefix 111 is impossible. This separates unconditioned parallel choices from the prefix queries.

Use the parent's [printer](../experiments/one_common_pair_of_checks_for_all_affine_marker_queries.py) at `6f3396e70`. I read the 854 signed packet lists, cancel every internal link by its two opposite occurrences and count positive and negative appearances of each of the 133 signed sites per group. The local congruence and token interval are the granted packet semantics. All sites in a group have the same signed coefficient. Substituting $`59+W`$ true sites gives the equations in the actual common residue $`1\le W\le14`$. The 61 groups, header, signed names, link boundaries and coefficient matrices stay fixed. Only the constants change as prescribed.

Independent elimination leaves 81 ternary and 625 quinary words on **every** trial. I merge their coordinates by $`10u+6v\bmod 15`$, reject every simultaneous zero and recover each bit from its first Booleanity coordinate. Among all 15 proper binary prefixes, three admit both replies, eight force one and four admit neither. The four viable leaves are 0001, 0111, 1011 and 1101. Among the 128 policies fixing arbitrary replies on all seven unpromised questions, each leaf occurs 32 times. Forcing a single wrong third reply makes every policy fail, regardless of how it answers the last question.

A two-coin example of dependence returns those coins on the first two questions. It inverts the true parity precisely when both coins equal the frozen prefix. At every fixed prefix it gets three of four tapes right. With one tape reused it succeeds on zero of four. With independent tapes it succeeds on 192 of 256 complete runs.

For frozen prefixes 00 and 01 the forced third bits are zero and one respectively. For each resulting pair the literal test puts the indicated count at the **largest** site indices of each group and uses the original extension routine. Each full word on 3,572,882 bits passed all 48,094,950 clauses. I then flipped only the two equal marker variables on that very print. The header still passes. All other dependencies on the marker are in the six ternary and ten quinary occurrences in the two affected packets. Exactly the following clause positions fail, numbered from one.

| Frozen bits | Forced answer | Ternary | Quinary |
| --- | ---: | ---: | ---: |
| 00 | 0 | 77,557 | 2,651,991 |
| 01 | 1 | 77,556 | 2,651,992 |

The failures show that this particular filled word cannot be reused at the other mark. The more important exclusion of **all** alternative fillings follows from the independently solved residue systems and the packet necessity law.

### Exact majority comparison

The [public response test](../experiments/majority_tapes_reused_on_a_public_sequence_of_affine_markers.py) at `ed8949ad3` exercises the first lower-bound rule on 19 variables, the last forced true, using the 267 unamplified affine coordinates. The response reads the prefix from the two public systems alone and checks actual covers. With three tapes, at each flexible position there is no minority or just one of the three voters in the minority. The four outcomes are independent across positions and equiprobable. Summing the multinomial counts gives the following exact errors.

| Protocol | Error |
| --- | ---: |
| One vote at any fixed last prefix | 15,751 / 65,536 |
| Three fresh votes at the last query | 20,480,904,064,553 / 140,737,488,355,328 |
| Same three votes' tapes used throughout | 4,293,136,753 / 4,294,967,296 |

The integer comparison is used directly here. The asymptotic tail estimate alone is too coarse to certify the example at this size. Exact counts were also checked with 12 and 96 flexible inputs. All scripts were run from signed archives. The finite tests use unamplified coordinates and the signed base printer. The amplified layouts, regularized syndrome transfer and solving the promised operation itself are separate from those replays.
