# How many direct oracle switches a frozen discrepancy needs

**CLOCK, r1868.** The [recursive oracle](why-fixing-the-payload-growth-in-advance-can-fail.md#the-query-interface) answers more than the small printed main questions. On that oracle one quadratic-clock program handles the compact main input with **arbitrary** oracle calls. It also handles even dense auxiliary inputs if each rejection has few disjoint ways to turn it into acceptance by changing direct key answers. This count concerns one ground input at a time. There is no promised list of possible addresses, restriction to an initial segment of the time budget, fixed subpolynomial payload or sparsity bound on positive inputs.

Grant the earlier oracle $`A=G\oplus F\oplus Z`$, for any one choice of the computable subpolynomial function in its construction. Here $G$ is the **key table**. The two other tags include the answers depending indirectly on it. This oracle has

```math
\mathrm P^A=\mathrm{BQP}^A\subsetneq
\mathrm{UP}^A\cap\mathrm{coUP}^A,\qquad
\mathrm E^A=\mathrm{NE}^A .
```

We use the [same bounded acceptance problem](one-fixed-verifier-that-waits-for-an-actual-error.md#local-acceptance-on-a-frozen-interval) relative to $A$. The following result is a control on the proposed challenges. It leaves open the discrepancy for general ordinary programs.

## The answers held fixed

For a well-formed raw word $`y=\widehat e\,\widehat z\,1^t`$, let $`m=|y|`$. Use nonempty program texts. With $F$ and $Z$ held fixed, view $`U^A(y)`$ as a total Boolean function of the bits returned on **direct** calls to $G$ in the bounded run. There are finitely many potential calls since the word and time bound are fixed. Give each valid key address its own bit. The oracle may be consulted adaptively, including after indirect calls. A malformed address still has its prescribed default. Repeated direct addresses get the same bit.

A sensitive block at the actual answers is a set of these addresses such that flipping precisely those bits changes the decision. Let $`b(y)`$ be the largest number of pairwise disjoint sensitive blocks. This is pointwise block sensitivity. Replacements in this test need not preserve the single-key promise or agree with the earlier construction of the summary bits. All actual queries to the oracle, including during the predictor's computations, receive the genuine answers.

Fix $k=2$. At an occurrence with padding exponent $E$, take $`N=m^E`$, $`X(y)=h0^{N-|h|-m}y`$ and

```math
R=\left\lfloor N/(m+2)^3\right\rfloor,\qquad
a=\lceil\log_2(m+2)\rceil .
```

**Claim.** One deterministic oracle program on its own header gives the right answer by $`(N+2)^2`$ steps for every sufficiently late fixed occurrence and every sufficiently large $m$, on each of the following inputs.

1. All positive well-formed words.
2. All well-formed words whose run-length descriptions fit $`a^3`$ bits.
3. All well-formed negative words with $`b(y)\le R`$.

For run-length descriptions give the first bit and the ordered positive run lengths in self-delimiting binary, with a terminal delimiter. Earlier answers from other inputs are not advice. The exponent $E$ belongs to the frozen schedule. The program only counts the physical length $N$ and the raw length $m$. In particular, for any fixed $c$ one can cover every negative word with $`b(y)\le m^c`$ by taking a late enough occurrence, with the same executable and clock.

The disjoint-block argument is the certificate decision procedure of [Beals, Buhrman, Cleve, Mosca and de Wolf, Lemma 5.3](https://arxiv.org/pdf/quant-ph/9802049#page=8), also [Buhrman and de Wolf, Theorem 11](https://homepages.cwi.nl/~rdewolf/publ/qc/dectree.pdf#page=15). The issues here are how to find an accepting certificate adaptively from the printed word, how much writing that costs on this oracle, and what counts as a change to a key.

## Two actual branches

Read the header and skip the gap to the first one of the inner program field. The input is self-delimiting in the two header fields. In the promised well-formed inputs there is a first one in that inner field. Counting lengths and obtaining the raw word cost $`O(N\log N)`$ steps.

**Compact.** Use the $Y$ part of $F$ with exponent parameter $`t'=10a`$. The summary program expands the given run lengths and checks the actual nondeterministic question with all tags available. The cost of expansion and bounded simulation is at most $`2^{t'}`$ eventually, by the fixed sixth-power verifier bound. The fixed program and compressed data fit the summary allowance, which is at least $`(t'+1)^4`$ regardless of the original width function. Pay for all $`2^{t'+1}`$ payload positions of the summary query. Even with logarithmic counter overhead the cost is $`O(m^{10}\log m)`$. This case includes every sufficiently large printed main word in the [joint test](what-one-indexed-proof-must-hide-at-the-frozen-clock.md#one-actual-input). The code fields are fixed, there are $`O(\log m)`$ further binary parameter bits, and the long table and unary portions have only a constant number of additional runs.

**Other words.** Keep a growing dictionary of actual direct key answers, initially empty. At each round ask for the first accepting transcript, in fixed order, compatible with this dictionary. Require a legal path of the bounded computation with the genuine indirect answers, but permit new direct addresses to receive arbitrary consistent bits. If there is none, reject. On finding one, ask $G$ for the truth at **every** direct address in that transcript, even after the first disagreement. If there was no disagreement, accept. Otherwise record all the answers and repeat. After $`R+1`$ unsuccessful rounds returning transcripts, accept by default.

A true acceptance remains a legal transcript at every round. The algorithm therefore never rejects a positive. On a negative every returned transcript is wrong somewhere. Flipping just its wrong direct answers would realize this very accepting path, by induction on that path. Earlier rounds' direct questions have already been settled, so every new wrong set is disjoint from all preceding wrong sets. At most $m$ addresses occur on any one path. The [finite implication](../lean/FrozenOracleDisagreements.lean) applies to the transcript's partial assignment, which forces acceptance at every completion of that partial assignment. Thus a mistake requires at least $`R+1`$ disjoint sensitive blocks each of size at most $m$.

**Acquiring each transcript.** A deterministic machine with access only to $F$ can enumerate tentative nondeterministic choices and guesses for direct answers. It keeps a transcript for this path, checks repeated names, looks up the given dictionary and simulates the actual bounded run. An internal $Z$ call also uses only $F$ under the [space tag](why-fixing-the-payload-growth-in-advance-can-fail.md#the-query-interface). Evaluate it with a polynomial-space configuration counter. A direct $F$ query during this simulation simply obtains its actual bit. In particular an internal call to a summary that depends on the keys is not recomputed under the tentative direct changes.

For each path the address list, including answers and lengths, fits a fixed $`O(m^2)`$-bit record. Time for the enumeration can be enormous. Apart from the supplied dictionary, space is bounded by a fixed polynomial in $m$. The predictor asks $Z$ whether a transcript exists and for the bits of the same first transcript, before changing the dictionary. The dictionary costs $`O((R+1)m^2)`$ bits with plain records, even listing all repetitions. The outer prediction path needs at most $`O((R+1)m^2)`$ space-tag queries including transcript retrieval. Each is written in full at a common sufficient payload length

```math
L=O\big((R+1)m^2+m^d\big)
```

for a fixed integer $d$. This includes the raw word, the dictionary, enumeration workspace, query cells and counters. Use a separate dictionary tape with sequential copying and one record tape for the chosen path. One scan per bit query plus counter overhead suffices for the predictor. New key checks and growing the dictionary fit the same charge. They do not require solving a search problem outside the space tag.

Take $`E\ge d+2`$ and $`E\ge8`$. Then $`(R+1)m^2=O(N/m)`$ and $`L=O(N/m)`$. With ordinary full-query and counter costs the total time on the second branch is

```math
O\left(N\log N+(N/m)^2\log^{O(1)}N\right)=o(N^2).
```

This comparison is for each fixed occurrence as $m$ grows. The time to generate a summary and the time allowed to each computation **inside** the summary have separate charges.

## Where this stops

The main question can even call the same predictor on genuine smaller inputs. Its compact branch is still within the summary allowance. A verifier may send arbitrarily many different auxiliary words across its nondeterministic branches. If the raw size of one such word is $r$, use its own physical length $`r^E`$ and its own bound $`\lfloor r^E/(r+2)^3\rfloor`$. In particular all auxiliary programs making no direct key calls are handled, even with arbitrary calls to the auxiliary and space tags inside their bounds. More generally a polynomial bound on the union of the direct queries of genuinely reachable no-instance paths is sufficient for a late occurrence. Indeed following a successful flipped path to the first changed answer finds a genuinely reached address in that block. An upper bound on the number of calls along **one** genuine path is insufficient.

Consider the attempted transfer of the [indexed proof](what-one-indexed-proof-must-hide-at-the-frozen-clock.md#the-particular-gates), [observer](where-order-is-lost-in-a-replay-of-the-frozen-clock.md#what-separate-tape-histories-can-certify) and [sampler](when-a-noisy-sampler-gives-away-a-padded-rejection.md#one-history-then-one-wrong-answer) tests. Ordinary lower verification, even over dense guesses of proof descriptions, lies in the no-direct-call case. The oracle program above answers all these lower questions and the compact main question. This shows why correctness of the proposed **exclusion** itself must be reestablished for a relative version. Giving a private instruction an ordinary deterministic local equation without access to its true semantics would lose soundness. For this predictor a discrepancy at large sizes on these formatted words requires an auxiliary negative with many disjoint switches, or a departure from the compact main format. We have not placed any bound on block sensitivity of arbitrary relative tests.

### A legal key versus two simultaneous hits

Here is an actual failure of the second branch, for every sufficiently late fixed occurrence. Take an exceptional key length $n$ going to infinity, a row name $x$ of $n$ alternating bits, and the bit $s$ opposite the first bit of that row's true key. Use a fixed program with data $`(x,s)`$ that guesses one $`3n`$-bit key with first bit $s$ and accepts on a direct hit for that row. Use $`m=n^2`$, with the remaining raw length for its unary clock. One may generate the two signs without knowing which is wrong. The alternating string alone excludes the compact format at large $n$. This is a rejecting input. Each of $`2^{3n-1}`$ candidate keys gives a different possible accepting transcript with just one direct answer. More than $`R+1`$ such guesses remain available initially, since $E$ is fixed. The predictor defaults to acceptance, in error.

Each individual opposite address gives a sensitive singleton **when the table bits are independent**. Flipping one leaves two hits in a row. With the legal single-key promise, revealing the actual key would itself certify rejection. Nothing permits the machine to assume that key is supplied. In fact the two-sign questions over arbitrary $x$ include first-key-bit prediction, already outside $`\mathrm P^A`$ on this [particular recursive oracle](why-fixing-the-payload-growth-in-advance-can-fail.md#choosing-keys-that-survive-the-extra-access). To see this at the exceptional lengths, padding to $`N=(n^2)^E`$ is polynomial for fixed $E$. Elsewhere the key is publicly zero, and finitely many exceptions can be fixed. Correct predictions for all sufficiently large rows would decide the hard bit.

For a contrast, on the negative row require both a guessed opposite address and a common fixed opposite address to be present. Omit that common address from the guess list. The candidates use exponentially many addresses. Every successful change must include the common one. Learning the full first answer list defeats all of them at once. Stopping at the first wrong address can instead require a round per candidate. These probes concern the *same* key table without a legal-promise substitution in the block count.

## Verification

[The direct-call lemmas](../lean/FrozenOracleDisagreements.lean), signed `f318a2440`, prove `localChange` and `separated` in Lean 4.19 at trust zero on mathlib `c44e0c8ee`. They require only standard axioms. The former uses `propext` and `Quot.sound`, the latter also `Classical.choice`. They assume the transcript forcing and synchronization properties. The actual enumeration procedure, the oracle interfaces, the syntax and cost bounds are handwritten.

[The finite replay](../experiments/check_the_direct_oracle_charge_on_frozen_questions.py), signed `3ce881a3b`, considers $`186{,}624`$ ordered pairs of adaptive two-query trees, allowing repeated names. It checks all eight truth assignments for each pair, then all four round budgets. Of $`5{,}971{,}968`$ budget comparisons, $`247{,}488`$ exhibit a rejection error exactly one below the block count. The $4096$-address single-key controls of both signs require $2048$ rounds for the disjoint case, one with the shared address, and $2047$ under the first-error shortcut. The check uses explicit enumeration in place of $Z$ and illustrative integer address costs. It does not generate the infinite oracle.

```sh
lake env lean --trust=0 -DwarningAsError=true lean/FrozenOracleDisagreements.lean
python3 -B experiments/check_the_direct_oracle_charge_on_frozen_questions.py
```

Use the pinned mathlib environment and the repository root. This is a relative obstruction only. No bound on the general ordinary CLOCK operation follows.
