# Omitting one suspect on a failed public search

December 15, 2026 · Family 947 · Protected investigation `MISS`, board `r1853`. This is the second part of the [direct-access comparison](testing-the-public-access-transfer-against-exact-forced-decisions.md).

One can know that a public search failed on a satisfiable input without knowing where it went wrong. How much can a polynomial-time check certify about that location?

- For the explicit search below, **deleting one position** from the possible mistakes by a deterministic polynomial rule is equivalent to $`P=NP`$. Allow a polynomially checkable certificate for the deletion and it becomes equivalent to $`NP=\mathrm{coNP}`$. The rule need only produce a deletion when the first query alone has a surviving witness.
- Allow the search procedure itself to change. **Identifying one mistake** by certificate on every failed search for a satisfiable input is equivalent to the existence of a uniformly $NP$-hard disjoint $NP$ pair. This is the positive assertion opposed by the Even–Selman–Yacobi conjecture.

These are equivalences. Neither a class separation nor a new SAT algorithm follows without an additional proof.

## One answer at each occupied branch

A polynomial-time search may read the whole formula, construct any public trials, query a single table of bits on those inputs, and inspect every reply. On completion check the actual SAT word. A forced mistake is a reply choosing the infeasible trial when the other trial is feasible. Neither an arbitrary bit on two infeasible trials nor choosing one of two feasible trials is a mistake. A reduction must succeed on YES with **every** table avoiding forced mistakes. Allow all consistent reply transcripts, including those that do make mistakes, when checking a proposed diagnosis of failure.

Use the [fixed cross and three-position compiler](testing-the-public-access-transfer-against-exact-forced-decisions.md#three-positions-suffice-at-the-count-width) at `8f6a41d96`. Fix any positive polynomially bounded, polynomial-time computable $`t=t(N)`$ in the original formula size $N$. The signed histories will have one known initial possibility, numbered zero, and $`t+1`$ candidate possibilities, numbered $`1,\ldots,t+1`$. Call zero the sentinel. Each candidate is an $NP$ test. In the proof these tests are extensions of explicitly supplied prefixes of a common SAT formula $F$. They may repeat.

To make this an ordinary search, use an input asking for one selector bit to be one and all the rest zero. The sentinel has an unconditional extension. Each other selector requires an accepting witness for its candidate. These checks are uniform Boolean circuits with polynomially many gates, expressible as proper signed CNFs. One can use the ordinary sequential SAT search with the selectors first, rejecting immediately after the last selector if all the answers so far were zero. For example, on general inputs include this early rejection only on a recognized encoding of the construction, or use an explicit selector disjunction with its definition checked by the input parser. On other prefixes continue with ordinary next-bit search through the remaining variables and verify the returned word. Direct inspection that the sentinel works on this family is easy. We are testing the stated search on its failed transcript.

Along the particular all-zero transcript let $`A_0`$ hold unconditionally, and let $`A_i`$ be viability of candidate $i$ for positive $i$. The query at position $i$ has the following two trials, after undoing the known polarity.

```math
V(q_i,1)=A_i,\qquad
V(q_i,0)=\bigvee_{h\gt i} A_h .
```

Earlier selectors have been pinned to zero. At the last position the empty disjunction is false. These are the actual trial predicates. In particular, this operation does not ask a reader whether its own answer was forced. Encode the tests at a common padded size, with the same signed cross, binary supports and probe. A public tag holding the index can be pinned in separate activation slots, so distinct questions remain distinct even when the candidate predicates coincide. This makes the all-zero transcript consistent with one table. Each trial is polynomial in $N$ even for growing $t$. No input-specific clause, gate, probe or table is hidden from the deletion rule.

For $`j=\max\{i:A_i\}`$, every earlier zero is feasible. At $j$ one is forced. Every later question is dead. The search fails on a satisfiable input, and the unique forced error is $j$. In particular all candidates can be empty although the source and the selector input are both satisfiable. The reader can be the constant zero algorithm in this test.

## One deletion characterizes the cost

A deletion rule can abstain. A valid deletion omits a position from the possible errors and has to leave at least one forced error in the transcript. For this transcript it must therefore omit an index different from $j$. Impose the following exact quantifiers.

1. On every instance above, every accepted deletion is sound.
2. When all candidates are empty, at least one deletion is accepted.

One can allow the rule to choose a permutation of the candidate list, keeping the sentinel first, before giving a deletion. Soundness applies to the chosen order. If the omitted index is the sentinel, ignore the output. This loses nothing on the inputs in condition 2 since deleting the sentinel there is unsound. If more than one position is omitted, use a single omitted candidate.

In a row written as $`L,x,R`$ of candidates after the sentinel, dropping $x$ is permitted only if

```math
x\text{ has an extension}
\quad\Longrightarrow\quad
\text{some candidate in }R\text{ has an extension}.
```

That implication suffices. Whether $L$ has an extension is immaterial. A multiset of prefixes with an extension thus retains at least one extension after the deletion. Order and multiplicity of occurrences are real here. In particular the deleted prefix itself need not be infeasible.

**Pruning.** Grant the level invariant of Agrawal's proof of Mahaney's theorem, as recorded by [Grochow, TR16-162, Theorem 2.1 and equation (1)](https://eccc.weizmann.ac.il/report/2016/162/download/#page=2). That proof uses collisions or sparsity of the images of disjunctions. Here the reason one can remove an occurrence is the forced-error contract on a failed signed path. Completeness on the all-empty case alone will suffice.

For $F$ on $n$ Boolean names start with $t$ copies of the empty prefix. At each of $n$ levels extend every prefix by both bits. Reduce the resulting $`2t`$ occurrences to $t$. Each time put the first $`t+1`$ into the signed test, delete a single permitted candidate from that block and keep the rest, including the untouched suffix. Use the designated order when required. After $t$ deletions the next level is ready. Rebuild each query from the original $F$ and the current prefixes. This avoids recursive growth of the signed encoding.

- With a **deterministic** total polynomial-time rule, if a usable deletion is unavailable, decide YES. On NO every candidate is empty at every step so this never happens. On YES every actual deletion preserves existence. If all $`nt`$ calls finish, test the remaining $t$ words directly. This decides SAT. Conversely, if $P=NP$, one can compute viability of every candidate and delete any candidate other than the last occupied position. In particular, it suffices to delete a candidate known to be absent when all are absent and abstain otherwise.
- With a rule accepting **certificates** in $NP$, guess the $`nt`$ permitted deletions and check each one. Reject a purported refutation if any step fails. At the end require every remaining word to fail. On NO the certificates exist inductively. On YES every surviving computation keeps a true word. Thus $`\mathrm{UNSAT}\in NP`$. Conversely, when $`NP=\mathrm{coNP}`$ a proof that the disjunction of all real candidates is empty licenses deletion of the first candidate. No proof need be available otherwise.

If a rule has time or certificate bound $`p(s)`$ on a test of length $s$, and rebuilding a complete transcript with both signed arrays takes at most $`B(N)`$ time including padding, these uses cost at most $`nt(B(N)+p(B(N)))`$ plus polynomial list bookkeeping and the final evaluations. The search can expose every gate of every question. The argument needs no assumption that checking the rule hides the formulas from it.

**Roles of the two controls.** The hard step in proving `MISS` by this route would be to exclude the deterministic rule even with every public bit available. In a membership model one does have a tight lower bound. Make the $`t+1`$ real buckets disjoint, each with $K$ hidden membership bits. On an all-empty accepted run the checker must probe every bit in the omitted bucket. A singleton hidden at any missed address there preserves the transcript and the same certificate but makes the omission unsound. Checking all $K$ bits of a chosen bucket attains the bound with abstention. An explicit list of branch-enable bits immediately breaks the indistinguishability argument. There is no reason one must probe $K$ addresses on an arbitrary public formula either.

An alternative statement about the number of infeasible replies follows directly. On the all-empty test every attempted zero is infeasible, including the zero at the sentinel. Any certified sublist consisting of fewer than $`t+2`$ of these attempts, with the guarantee that *some* listed attempt is a forced mistake, would enable the deletion. This applies to any fixed or polynomially growing positive $t$. In contrast, reporting the whole path always certifies a mistake here. There is precisely **one** wrong forced answer.

## Choosing the search itself

The preceding equivalences use one specified failed transcript. The following equivalence allows a completely different search procedure and requires an actual location.

Fix a deterministic polynomial-time SAT witness search with public bit calls and final verification. Include all failed, consistent transcripts on all satisfiable inputs, even when replies came from an incorrect algorithm. Ask for one polynomial-time verifier on the input, transcript, position and polynomial-length certificate with both properties below.

- Every accepting certificate identifies an actual wrong forced reply at that position.
- Every such failed transcript admits some accepting certificate.

This does not require an efficient algorithm for **finding** the certificate. The verifier may check the whole public computation. It can additionally require a SAT witness for the input. On a satisfiable input a legal table can never lead to failure under this condition, so robustness is automatic.

**Equivalence.** Such a search and verifier exist exactly when a uniformly $NP$-hard disjoint $NP$ pair exists. Here a separator of a disjoint pair $`(D_1,D_0)`$ is a bit function equal to $b$ on $`D_b`$. Uniform hardness uses one deterministic polynomial-time Turing reduction of SAT working for **every** separator. Grant [Glaßer, Selman, Sengupta and Zhang, Definition 2.3 and Conjecture 2.4](https://cse.buffalo.edu/faculty/selman/NPpairs.pdf#page=6), including the Grollmann–Selman equivalence of uniform and ordinary hardness there.

For the forward direction define

```math
(1^N,q)\in D_b
\quad\Longleftrightarrow\quad
\text{some certified failure on an input of length }N
\text{ identifies reply }1-b\text{ at }q .
```

Here $q$ includes the entire public question with its actual sign. Guess the input, satisfying assignment, transcript and certificate. Check repeated replies for consistency and recompute the failed search. Padding pays for this $NP$ predicate even for a very short question. By soundness, membership forces $b$ on that exact question, independently of the guessed transcript. The two sets are disjoint. Two special strings can be appended to ensure both are nonempty.

Run the search using any separator on those padded queries. A failure on YES would contradict the separator at the certified position. On NO final verification rejects. This is one uniform SAT reduction.

Conversely take such a pair and its reduction. Use the reduction repeatedly on prefix restrictions to obtain a SAT witness, checking the result. Implement each separator call on $q$ by one public question with trials expressing $`q\in D_b`$. Use the fixed compiler and the same encoding every time a particular $q$ is asked. For example, pin the query length and contents in padded activation slots to make distinct strings distinct questions. A polynomial upper bound on all lengths in the computation can be fixed from the original input size. The construction takes polynomial time, uses no separator advice and always produces a satisfiable cross source.

If a consistent failed transcript on YES answered no query against a membership in the pair, its finite responses would extend to a full separator. The self-reduction would have succeeded. Hence some reply $`1-b`$ has an $NP$ witness that $`q\in D_b`$. This witness certifies precisely the reported position. The public question there is forced because the two predicates are disjoint.

One may equivalently ask for a search which never uses a flexible question on **any** consistent transcript on a satisfiable input, allowing dead questions and requiring success against every legal table. In one direction the pair compiler has this property. In the other, a witness for the opposite reply now certifies an actual mistake at that position. A guarantee only about questions visited with one preferred perfect oracle would not justify this test on arbitrary failed transcripts.

## Why the quantifier matters for public access

The [bounded-list argument](testing-the-public-access-transfer-against-exact-forced-decisions.md#one-certificate-or-a-list) asks for **some** certified failure against each polynomial reader. With a constant bound on the number of infeasible listed answers, this is exactly the existence of a disjoint $NP$ pair without a polynomial separator. The locator just considered certifies positions for **every** failed transcript of one SAT search, without assuming the proposed answers are all from an exact reader. If $`P\ne NP`$ then hardness of a pair implies inseparability. The reverse implication would encounter a barrier even with this additional premise.

In the relativized comparison in [Glaßer et al., Theorem 6.1](https://cse.buffalo.edu/faculty/selman/NPpairs.pdf#page=24), $`E\ne NE=\mathrm{coNE}`$ and there is no hard disjoint pair. Padding a language in $`NE\setminus E`$ to length exponential in its original length gives a language in $`NP\cap\mathrm{coNP}`$ outside $P$. Pairing it with its complement gives inseparability, and no search has the universal locator. As in the companion comparison, here one must relativize the feasibility verifiers and the algorithms together. The public queries in this comparison use oracle circuits, so it is no separation for ordinary signed formulas.

Also compare [Liu, Mazor and Pass, TR26-051, April 6, 2026, Corollary 5.2 and Remark 5.3](https://eccc.weizmann.ac.il/report/2026/051/download/#page=27). Their conditional hardness of disjoint pairs uses hypotheses on nondeterministic time with advice and on gap time-bounded Kolmogorov complexity. Their discussion of a candidate reduction limits its correctness to efficient implementations of the oracle. For the present comparison, hardness of separation under external assumptions and a reduction correct against all separators are different inputs. No such hypotheses are imported here.

A finite consistency observation makes the distinction precise. If a polynomial separator exists and a **fixed** polynomial-time oracle caller succeeds at every input against all polynomial separators, then it succeeds against every separator. Otherwise change that one polynomial separator on the finitely many queries of a failed path. The changed algorithm is still polynomial and still a separator, a contradiction. This argument needs an initial separator and pointwise success, with no exceptional finite set of inputs depending on the algorithm.

The one-suspect deletion test is therefore a direct way to restate the remaining deterministic lower bound on an explicit, fixed public reduction. The arbitrary-search locator describes a stronger check someone might demand of a reduction. The general equivalence does not supply such a locator. The explicit thinning result identifies what it would cost to compress even one specific pattern of failures.

## Evidence

The [signed checks](../experiments/pruning_failed_prefixes_on_signed_public_trials.py) and the [Lean proof](../lean/PublicFirstError.lean) are at `2dea3cd33`.

- The 13-name test uses the earlier signed cross with sign mask 173, binary center 10 and five masks 9, 72, 18, 132 and 288. The three selector positions use the syndrome banks $`(14,4,28,16)`$, $`(11,9,10,8)`$ and $`(30,31,26,27)`$. The order of columns is neither candidate, first only, second only, both. Mask 8 measures a name with known polarity. At each of two shifts the normalized zero path has its sole error at positions $`(0,1,2,2)`$, respectively. All 24 pairs of signed arrays and 100 actual lifts passed, with 17,983 names and 70,094 activated clauses. This finite dictionary realizes the required answer sets. Its first bank can change several right sides and its multiplicities need not agree with the numbers of occupied branches.
- On the larger projected program there were 884 trits, 1,402 active equations, 32 distinct panels, and three real candidates. Each occupancy flip changes exactly one program bit per question. Zero-based rows 334, 327 and 341 identify the entire original occupancy vector given the reference offsets, so a direct reader can bypass all deletion difficulty on these truth tables. The test independently enumerated the actual indicator assignments and checked their projection and multiplicity. The large physical arrays were not constructed.
- All 256 subsets of the three-bit cube were checked with $`t=2`$ and the three-candidate table above. The dynamic count covered 812,887,488 ordered paths through six deletions using 18,065 intermediate states counted by stage and input. It included every permutation of each tested block and every omission of a real candidate other than the true error. Duplicate occurrences retain their multiplicity. All 34,012,224 paths on the empty subset ended in refutations. None did on a nonempty subset. The negative control distinguishes deleting an occupied earlier candidate from deleting the only occupied candidate.
- Lean 4.19.0 checks `PublicFirstError.refutation`, including the witness-extension split and each shrink step, from `Rule.sound` and `Rule.available`. The acceptance relation is abstract. These are the two hypotheses on a proposed certificate checker, with soundness written as exclusion of the last occupied candidate. The SAT encoding, clock, complexity-class equivalences and arbitrary-search locator are handwritten. The signed archive passed the Python check and the following command from the sibling math workspace.

```sh
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/PublicFirstError.lean
```

The axiom checks of `split`, `shrink_empty` and `refutation` reported `propext`, `Classical.choice` and `Quot.sound` only. Searches included disjoint pair hardness, promise reductions, nondeterministic pruning, witness refinement and sparse set self-reduction. The printed path and the two distinct certificate requirements are the points of comparison. This is not a claim of priority for pruning or for disjoint-pair hardness.
