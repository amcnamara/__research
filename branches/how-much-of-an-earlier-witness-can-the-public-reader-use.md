# How much of an earlier witness can the public reader use?

December 16, 2026 · `MISS` · r1869 · Family 947.

**The attempted step.** After a search succeeds on one public question, move to new rows. Try to force each reader to contradict a previous answer. What if the search on the first question supplies the data needed to search all the others? There are two different sources of these data.

* A reader can retain all work it performed itself, including any witness it actually found. Replaying that work from its earlier public inputs and replies costs at most another polynomial. This is already allowed in the [balanced test](balanced-forced-answers-against-every-public-reader-at-once.md).
* Supplying a legal word after a reader **could not find one** is an external operation. The amount of information in those corrections changes the obstruction. A reader never receives the current truth before answering.

Here are three results. First, with logarithmically many extra bits over the whole adaptive path, existence of universal adverse transcripts is still equivalent to $`P\ne NP`$. Second, with arbitrary full earlier words, a short common collision question on the ordinary signed inputs is exactly a learning question for exclusive SAT. Third, for **every** prescribed superlogarithmic allowance there is a recursive oracle with $`\mathrm P^O=\mathrm{BQP}^O\ne\mathrm{NP}^O`$ in which **two** uniform modes collectively escape every such test at one size, even with arbitrarily many questions. The oracle uses one paid receipt. This is a different world from the [many-key construction](one-more-address-bit-in-an-adaptive-public-challenge.md), where full earlier words are insufficient.

The point of the second and third results is to locate the obstruction to using corrections as ordinary public work. They do not separate the ordinary classes.

## A budget for messages on the actual signed inputs

Use the [two public trials](testing-the-public-access-transfer-against-exact-forced-decisions.md#which-promises-must-survive) with all clauses and gates visible. Every question in a test is forced. At each question a deterministic reader sees the current question, the earlier questions and their true labels. It may keep arbitrary polynomial state. A collision means equal replies on two different true labels. Different readers can have different pairs. Use a polynomially generated menu with a common polynomial bound on all inputs, including impossible transcripts. Let $N$ be the common padded input size. Supply any additional binary messages of at most $B$ bits in total, one possibly empty message per earlier question. There is no other timing channel.

On $t$ questions, even allowing a final message and free boundaries, at most

```math
L(t,B)=\sum_{i=0}^B 2^i\binom{i+t-1}{i}
\le 2^B\binom{B+t}{B}
```

message tapes are possible. Expand each reader into a mode for each tape. The modes can use the earlier true labels when simulating the history. This step allows the messages to have been computed from the reader's own actions. It even tolerates adversarial choices of tapes differing between readers.

If $`B=O(\log N)`$ and the menu size is $`G=N^{O(1)}`$, there is a sufficiently large even $`t=O(\log N)`$ such that

```math
2G L(t,B)\lt\binom{t}{t/2}.
```

Indeed the log of the binomial in the upper bound on $L$ grows at most as $`B\log_2(e(1+t/B))`$ for positive $B$, while $`\log_2\binom{t}{t/2}\ge t-\log_2(t+1)`$. The coefficient of $`\log N`$ in $t$ can be chosen after bounding the menu and messages. All tapes can be enumerated in polynomial time. With fixed fractions of errors in both orientations one can instead multiply the left side by the corresponding lower binomial tail and increase the coefficient of $`\log N`$.

Apply the balanced test with this larger menu, using the same initial padding independent of the exponent. On every satisfiable $F$ one gets a verified word or a polynomial list containing a true balanced transcript on which every reader collides **for every possible tape**. The procedure is total and never accepts a false solution. Consequently, if $`P\ne NP`$, there are arbitrarily large such tests against every menu, on one source per test, using just the allowed public row changes. Conversely a SAT decider reads trial one. This proof uses the old search alternative. It does not show that a search ever fails on YES.

## Exactly which teacher is needed with full feedback?

Give each reader a legal completion of each earlier trial after it answers, including the full old word. Allow any completion, chosen adaptively. The reader sees no future questions. The following equivalence is unconditional.

1. There is a polynomially generated menu, with $`g=2^{\ell+1}-1`$ modes at size $N$ and $`\ell=O(\log N)`$ a nonnegative computable parameter, for which **every** forced sequence of length at most $`J=\ell+3`$ at that size has a mode with no collision. The menu, generation of $`\ell`$ and evaluation are polynomial time. It is enough to have this at all sufficiently large designated sizes on the single universal source described below.
2. A uniform deterministic learner can propose polynomial-size bit circuits for pairs of SAT instances of length at most $n$, with $`O(\log n)`$ corrections. Only pairs with **exactly one** satisfiable member are used. A correction names a pair on which the current circuit chooses the wrong side, the true side and **any** satisfying assignment for that side. The learner must work for every valid sequence of corrections. The circuit after a maximal sequence is correct everywhere on this promise. All generation and all circuit sizes are polynomially bounded, with default behavior on malformed histories.

This is about a promise on the teacher. The learner does not have to check that the other trial is empty. An external correction word need not be efficiently constructible from its public instance.

**Coding the questions.** For each size use the ordinary fixed verifier with parameters for two circuit descriptions and an arm bit. Check the proposed assignment in the indicated circuit. Use fixed binary Boolean gates with deterministic extension and convert their constraints to proper triples, padding shorter clauses with all signs on fresh spare names. Put a disabled setting in the source and pin it off in each active question. Pin the program description by unit rows, as in the [fixed verifier](deleting-the-least-supported-public-witness-index.md#what-the-readers-see). The marker reads the arm bit. Include a polynomial reserve of unused positions before computing the menu size. A polynomial counter in these positions suffices to distinguish repeated pairs if required. This uses the same source at every step and only the right sides of the fixed pins need change. Any satisfying assignment on the right side lifts by circuit evaluation to an honest old word and signed trial completion. Spares can use a fixed value. The stipulated coding has polynomial length, so $`\log N=O(\log n)`$. Conversely turn both actual signed trials into two ordinary SAT instances. A supplied completion yields an assignment for the corresponding instance. Both directions charge the full print. Dead and flexible inputs to a circuit are permitted to give arbitrary answers.

**From modes to a learner.** Add the complement of each mode and the two constant functions. A collision-free mode on a sequence using both labels must always match the truth or always invert it. On a monochrome sequence a constant suffices. Thus one of $`2g+2=2^{\ell+2}`$ predictors is exactly right throughout every allowed sequence. A complemented predictor simulates the original internal state and complements only the output.

Use [Littlestone, Algorithm 1 and the mistake-only update on page 290](https://ai.stanford.edu/~pabbeel/depth_qual/littlestone1988.pdf#page=6). Store the previous corrections as the whole transcript. For the next hypothesis use the majority on the current public pair among the predictors still consistent. Simulate all earlier steps with their legal words, leaving the current word unknown. On an error at most half survive. A history of $`\ell+3`$ errors would leave none, contradicting coverage. This is a polynomial circuit generator even when the teacher picks new pairs after seeing the circuit. The learner need only simulate its own correction history, without a record of any hidden intermediate tests. Handle finitely many smaller sizes by exhaustive search.

**From a learner to modes.** Bound the number of changes by an integer $`d=O(\log N)`$ at the length including the compilation of the trial pair. Take $`J=4d+8`$ and $`\ell=J-3`$. Run the learner online and supply it the earlier true words only when its hypothesis was wrong. A mode guesses which positions are errors in advance. It flips exactly those outputs and updates the learner from the actual transcript using the unflipped prediction. One guess works for the entire transcript, whatever the earlier words. There is room since

```math
\sum_{i=0}^d\binom Ji
\le 3^d(4/3)^J
=(4/3)^8(256/27)^d
\lt 2^{J-2}-1.
```

Pad with repeated modes. Scheduling these mistakes uses no circuit for finding a missing correction. This direction applies to arbitrary public signed sources.

### Search circuits and the first false correction

Grant [Carmosino, Kabanets, Kolokolova and Oliveira, Remark 3.11 and Theorem 3.12](https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/CKKO21.pdf#page=28). Their Search-SAT equivalence teacher can supply **any** satisfiable instance on which the proposed search circuit fails, with a satisfying assignment. Their complexity consequence is for that teacher. A learner for Search-SAT with $d$ such corrections suffices here. On a pair, have its current circuit try to find a word satisfying the disjunction with an explicit side bit. Verify the proposed word. Failure on a promised pair is visible before one must give the answer. On failure guess the side and update from the subsequent word. Thus $`2^d`$ modes suffice for **any polynomial length** at one size, because only the outcomes of these detectable failures need to be guessed.

The reverse use of this teacher has a gap. Run an exclusive-pair hypothesis bit by bit to try to build a satisfying assignment. If the attempt fails on YES, a forced mistake occurred somewhere. A returned satisfying assignment can first differ from the proposals at a **flexible** question. Consider the two viable strings $`00,11`$ and proposals zero then one. The first question admits both answers. The second one, after fixing the first zero, admits only zero. The legal correction $`11`$ for the original search is illegal for that second question. The next section even permits a warm solver after an arbitrary correction without giving a uniform cold solver. The first-divergence example invalidates that particular reduction to the learner. It is no proof against other reductions.

## One delayed disclosure in a sparse oracle

Take any nondecreasing integer $B$ computable in polynomial time on unary sizes with $`B(N)/\log N\to\infty`$. We construct a recursive oracle $O$ with

```math
\mathrm P^O=\mathrm{BQP}^O\ne\mathrm{NP}^O,\qquad
\mathrm{UP}^O\cap\mathrm{coUP}^O\not\subseteq\mathrm P^O.
```

At every size, two explicit readers cover every forced transcript with one correction of at most $`B(N)`$ bits in total. Here cover means that **one fixed reader is exactly right at every position**. The same argument works for general adaptive public search circuits, given the same correction access. It is essential to relativize the verifier as well as the challenger.

Take the tagged join of true quantified Boolean formulas and an equality test with one key at each tower length. Use

```math
n_0=16,\qquad n_{i+1}=2^{n_i},\qquad
k(n)=\min(n,\max(1,B(n))).
```

At such a length the equality input consists of the prefix $`1^n 0`$ followed by the $`k(n)`$-bit guess. All other equality inputs return zero. The set of positive equality strings is sparse. Grant the [sparse extension theorem](sparse-extensions-preserve-deterministic-promise-quantum-simulation.md) with the quantified formula oracle as base. This gives the quantum assertion without making the hidden key available to a direct solver. For finitely many sizes where the budget is zero hardcode the small keys.

Separate the first-bit tally language by the usual diagonal. On tower inputs the two sides are witnessed unambiguously by the whole key. Use a fixed easy negative label off the tower. Visit each deterministic machine with each fixed polynomial clock infinitely often. On its current $`1^n`$ use a stage only if the clock is smaller than the next tower length and smaller than $`2^{k(n)-1}`$. Both inequalities hold eventually for each clock. Simulate with the current equality replies all zero. In the half with first bit opposite its prediction at least one key was not queried. Choose the least such key. Fill unused stages with zero keys. No later choices change this computation. This proves the claimed uniform separation. In particular, even with full public descriptions a single supposed exact reader for all forced inputs could be asked about the bit using a proper circuit containing one equality gate, a contradiction.

**All ordinary operations inside the oracle model.** Use explicit signed inputs of size $N$ in which every oracle argument has length at most $N$, charging all argument wires. A size convention with a fixed polynomial overhead can equally use a correspondingly smaller key schedule. Only the largest tower index length $`n\le N`$ can be an unknown key. Every earlier length $u$ has $`2^{k(u)}\le 2^u\le n`$. Enumerate all its keys directly. A size with no tower in range is easy.

Temporarily take the active equality replies all negative. The resulting search problem on the received input can be solved in polynomial space, including all deterministic checks, by enumeration with the shorter keys written down. Calls to the true quantified formula tag are evaluated in ordinary polynomial space. This gives an external deterministic polynomial-time solver with that tag by the standard PSPACE-completeness reduction. It can ask for a witness bit by bit. The same holds with a supplied active key. This step is specific to the oracle.

Try the solver on the joint trial predicate, leaving both answer values available.

* If a candidate is found, replay its check against the actual oracle. If no active equality answer changes, the word verifies. If one changes, the successful probe itself gives the entire key. Resolve again with that key. There is no charge to the teacher in either case.
* If no candidate is found, mark an abstention now. One reader answers zero and the other one. After this answer, **every** true correction word must cause a positive active equality query when its verification is replayed. Otherwise it would verify in the temporary model. Give both readers the successful query's payload. This is at most $`B(N)`$ bits. No timestamp needs to be encoded because both readers recognize the abstention. All remaining questions can be solved using the key.

The modes never guess at different positions. One always matches this sole missing sign. The common helper only needs the honest completed word at the abstention and can replay its verification in polynomial time. Cover holds for arbitrary adaptive rows, both polarities and any admitted correction, including for circuits with auxiliary work and negative uses of equality. The same empty-reference search learns general satisfiable inputs with one Search-SAT correction at that size. A second forced failure cannot be assumed merely because the first bit has a hard tally diagonal. In particular a proof of a general implication from the uniform separation to simultaneous collisions *with* this correction interface cannot relativize in this way.

## Checks and limits

[OneDisclosure.Public.two_modes](../lean/OneDisclosedKeyAtTheForcedReader.lean) formalizes the entire transcript for any deterministic verification tree with a single unlearned key. It derives local discovery or necessary disclosure, one fixed good mode and at most one abstention. It assumes correct search on the negative reference and with an explicit key. Those are the two space computations just priced. The learner conversion, oracle choice and complexity consequences are handwritten. With Lean 4.19 from the matching Mathlib checkout run

```sh
lake env lean --trust=0 -DwarningAsError=true "$PNP/lean/OneDisclosedKeyAtTheForcedReader.lean"
```

The declarations `OneDisclosure.Check.replay`, `OneDisclosure.Public.cold` and `OneDisclosure.Public.two_modes` report only `propext`.

[The signed replay](../experiments/checking_prior_witness_corrections_on_the_signed_rows.py) uses the actual row receiver, supplies no source table to it and verifies the returned words on the original signed arms.

* Two one-bit predicates are encoded by four truth-table parameters. Both signs give 12 forced, 18 flexible and two dead cases. Among 256 literal lifts 64 verify. The first-divergence example above also runs on both signs.
* In a separate 271-name, 903-base-clause source there are four two-bit keys. Across 288 forced cases the initial search verifies directly 162 times, learns a key by rechecking a candidate 86 times and needs a message 40 times. The two modes cover all 48,400 ordered prior-word pairs including 400 where both requests would need a message if run separately. All 10,240 verification checks agree. **On this actual printed instance the direct reader extracts the key from the positive guard clause and never needs the message.** This finite control tests the logic and the public shortcut. It supplies no hidden information to the ordinary lower bound.

Run the replay with Python 3 and NumPy. The price of earlier corrections concerns external answers to unsuccessful searches. Work a reader already computed and can retain does not incur that price. The original `MISS` obligation grants no external corrections. We still need a public input on which arbitrary direct search fails, or an ordinary search algorithm that handles every input.
