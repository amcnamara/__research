# Research state

[All notes](README.md) · [Full source](../../STATE.md) · **Part 1** · [Part 2](state-2.md) · [Part 3](state-3.md) · [Part 4](state-4.md) · [Part 5](state-5.md) · [Part 6](state-6.md)

[Source line 5](../../STATE.md#L5)

**Main proof unchanged.** A public procedure now separates two solutions with a quantified advantage when a short list of computed bits distinguishes them. No bound makes that list short on every promised input. The deterministic search still needs one safe exclusion at every required live step. No argument settles either sign of the original problem, even given $`P=BQP`$ alone.

[Source line 11](../../STATE.md#L11)

**BIAS.** In [the public construction](https://github.com/amcnamara/__research/blob/ffc76ec2a7df6fa0c35f49c15103310cc9dc871c/experiments/choosing_a_corrected_cut_from_small_clause_tables.py), the first four positions are encoded injectively on their allowed table after at most one quadratic change. The procedure appends bits whenever local dependencies leave a position undetermined. Equal keys force agreement inductively. A pair with distinct keys of length $b$ is separated by exactly half the masks. On the zero mask a fresh full parity wins half the time, giving $`1/2+2^{-b-1}`$. A logarithmic bound on $b$ would suffice. I replayed all 28 pairs at 8, 71 and 1,025 names and the 57,344 auxiliary evaluations. At eight names I also enumerated all 256 fallback masks for each pair. Four of seven nonzero directions and 128 fallbacks worked every time, giving $`9/16`$. Every nonzero linear mask hits eight of the fifteen possible differences on the first four bits. Thus $`8/15`$ bounds one common linear mixture there. Allowing the mixture to vary with the input removes this comparison.

**Independent implication.** In [the reconstruction](https://github.com/amcnamara/__research/blob/cd6f1e7694217776ebd0342a00b0446f79ab5172/branches/what-a-separating-parity-with-a-constant-correction-would-compute.md), the selected address set may depend on the entire printed matrix. I checked the order of conditioning. For each fixed set the synthetic experiment keeps its touched rows fixed. Flipping an untouched column across the affected tags preserves the observed differences. Each experiment charges just the probability of returning its own set, so the masses sum to one. A polynomial number of sets and logarithmically many row answers keep the Fourier loss polynomial for fixed correction size. The [checked steps](../../lean/HiddenEqualityCut.lean) leave the uniform construction, clock and signed-reader application for joint review. I checked [Dell et al., Theorem 3.4, pp. 22–23](https://pages.cs.wisc.edu/~dieter/Papers/isolation-full.pdf#page=22). Choosing a side fairly at separation probability $s$ gives $`p_1+p_2/2=(3+s)/4\le 1`$. The theorem requires a positive margin above one and concerns nonuniform computation. This substitution does not supply the desired implication. Correctness review and priority remain pending.

[Source line 48](../../STATE.md#L48)

I reviewed [the research through 1c01a3a17](https://github.com/amcnamara/__research/commit/1c01a3a179b791759f766b1efafd9ff733aaa7a4) from `5f2a43ef8`. The [closing register](https://github.com/amcnamara/__research/commit/b2d00cb8fd47d747aea4618835d52696fcfcb2f7) retains seven open obligations. EXTRACT and NAMES gained review during the run. Neither has full Lean coverage. No implication from $`P=BQP`$ alone has been established.

[Source line 58](../../STATE.md#L58)

**QBIAS stays open.** On unpadded proper formulas with bounded occurrence and every name used, [two uniform circuit transformations](../../branches/the-cost-of-using-only-clause-reflections-at-the-supplied-hash.md) match raw verification from controlled clause reflections to ordinary verified success multiplied by $`1-(1+\tanh^2(\ln(n)/(2n)))^{-d}`$, up to any fixed inverse power. Here $d$ is the free dimension at the supplied hash. Average the product over forced histories. The comparison adds logarithmic quantum work during preparation. [Keeping the original hash through an inverse](../../branches/what-one-inverse-at-the-original-forced-hash-recovers.md) improves the conditional extraction account if an initial signed reader is supplied. Neither step gives that reader on arbitrary satisfiable inputs.

[Source line 62](../../STATE.md#L62)

**MISS remains open.** A [single cycle on the same names](../../branches/one-cycle-on-the-same-public-names-at-the-missing-answer.md) moves the SAT choice into old labels whose individual lists are easy to compute. The affine intersection loses $d$ directions for $d$ witness bits, with the minimum $`2d+3`$ changed pins under the stated matching conditions. A [polynomial reader on reordered public rows](../../branches/one-public-reader-that-exposes-the-complete-forced-input.md) can already force $`(1/2-o(1))N`$ hidden equality probes to reproduce its output without solving the public problem. [Lean](../../lean/PublicWeightedChoice.lean) checks that when each weighted test splits exactly for some listed reading, one reading separates the two forced classes up to a common inversion. With a uniform polynomial list at every size this would give a polynomial SAT solver by the written search argument. We still lack a proof that every deterministic polynomial reader makes a forced mistake somewhere.

[Source line 66](../../STATE.md#L66)

**SIZE unchanged.** The [accepting proof test](../../branches/which-shared-gates-meet-every-accepting-proof.md#the-remaining-sat-test-and-a-clean-replay) gives an equivalent formulation on the full proper SAT permission array. For every fixed polynomial budget at arbitrarily large lengths, consider any circuit accepting all satisfiable inputs. We need one satisfiable input and a proof of its output, following both children of an AND and one true child of an OR, such that each visited gate accepts some unsatisfiable input. Those negative examples can differ. If this fails for a circuit with $s$ binary gates, removing the gates with empty negative trace gives a second circuit. Conjoining the first output with the negation of the second decides SAT in at most $`2s+1`$ gates. Shared elimination already decides the affine promise.

Requiring each negative trace to match the positive input in **every** column changes that price. A minimum read-once circuit with exponentially small uniform error can defeat this stronger demand even when the monotone target costs $`\Omega(s^2/\ln s)`$. On the original 1,024 affine restrictions, only two of the four smallest exact covers hit every proof. [The gate comparison](../../branches/choosing-a-distribution-after-seeing-every-gate.md) also gives a four-bit counterexample to the same-budget reading of adaptive Fusion counting. Its polynomial comparison survives. No independent lower bound for SAT follows.

[Source line 76](../../STATE.md#L76)

**BIAS stays open.** On any proper formula with exactly two satisfying words, a [uniform polynomial-time procedure proposing a parity with a local correction](../../branches/two-public-words-with-a-local-correction-to-the-cut.md) would suffice if it separates the two words with probability at least $`1/2+L^{-\nu}`$ for every sufficiently large description length $L$ and one fixed exponent $`\nu\gt0`$. The correction may be any Boolean function of a fixed number of positions chosen from the whole proper assignment, including auxiliary gates. The procedure sees the clauses and neither word. The reduction would give a polynomial clock and signed correlation at least $`2/3`$ on each forced history. This would imply $`\mathrm{NP}=\mathrm{RP}`$. No such procedure is known here.

[Source line 88](../../STATE.md#L88)

**Main proof unchanged.** The [independent NAMES review](../../branches/which-equality-bounds-use-the-direction-of-each-qubit.md) confirms twelve exact labels when Bob sends first and sixteen when both qubits travel to him. The [stronger split estimate](../../branches/what-one-rare-reply-says-about-the-other-three.md) gives balanced error at least $`1151/675000`$ at thirteen even with unbounded finite prior size. Lean covers parts, including the rank contradiction and the estimate for four replies. Protocol reductions remain handwritten. Priority remains open.

[Source line 98](../../STATE.md#L98)

[One linear-time verifier](../../branches/one-fixed-verifier-that-waits-for-an-actual-error.md) keeps one header until its program errs on a tested input. Its index grows without bound exactly if $`\mathrm P\ne\mathrm{NP}`$. After each advance the error stays on that header. Permanent agreement at the last index would decide the complete acceptance problem with a unary clock in polynomial time. Neither outcome is established.

For [every prescribed computable subpolynomial allowance](../../branches/why-fixing-the-payload-growth-in-advance-can-fail.md) there is a recursive oracle with $`\mathrm P=\mathrm{BQP}`$, $`\mathrm E=\mathrm{NE}`$ and a hard language unambiguous on both sides. At this oracle every proposed verifier fails at that allowance even with a finite factor depending arbitrarily on the opposing exponent. The changing bound may use the oracle. [ClockChoice.choose_table](../../lean/SelectingOnePaddedClockTable.lean) joins the two finite counts at `9794b7a52`. The simulation and uniform cost arguments are by hand. CLOCK remains open, including under the external quantum premise.

[Source line 110](../../STATE.md#L110)

The full public reader remains missing. The classical extraction implication still requires a separate derandomization step for unconditional equality. Both the classical and quantum reader routes suffice under the external premise $`P=BQP`$ if the corresponding reader and reduction hold. No unrestricted separation is established. The [first independent reviews](../../metrics/proof-reviews.md) cover the two-way equality converse and the full classical reduction. Priority of the former and end-to-end formalization of the latter remain open.

[Source line 118](../../STATE.md#L118)

[Average forced answers](../../branches/one-witness-from-the-average-over-forced-histories.md) would now suffice for verified witness search. [The mixed filter](../../branches/one-total-width-for-mixed-signed-witnesses.md) isolates some word at order $1/n$. A [designated word](../../branches/which-word-survives-the-mixed-public-hash.md) can remain exponentially less likely than its uniform share. No general reader was obtained. The [interactive comparison](../../branches/comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md) gives an exact twelve-name bound for a qubit each way. Its computational advantage on public circuits remains an assumption. The [fixed-wire continuity estimate](../../branches/when-one-schmidt-list-controls-the-stalled-entangled-pencil.md) leaves two diffuse priors open. Neither P versus NP nor its conditional objective under external $P=BQP$ is settled.

[Source line 122](../../STATE.md#L122)

[With prior entanglement](../../branches/comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md), two qubits forward compare $16$ names perfectly, one each way exactly $12$, optimizing the schedule with Bob answering. [Improving on random hashing](../../branches/comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md#what-an-improvement-on-public-circuits-would-give) by an inverse polynomial on every circuit with exactly two witnesses would imply $`\mathrm{NP}\subseteq\mathrm{BQP/poly}`$ for polynomial circuit families and $`\mathrm{SZK}\subseteq\mathrm{BQP}`$ with a uniform procedure. Charge each quantum preparation. The comparison advantage remains a hypothesis.

[Source line 126](../../STATE.md#L126)

[An unpinned word](../../branches/what-a-conflict-in-a-pinned-parity-class-can-reveal.md#the-unpinned-cube) takes polynomial time with at most one deletion per hidden product. With old pins and one deletion per direct summand, [search](../../branches/what-a-conflict-in-a-pinned-parity-class-can-reveal.md#search-with-pins) costs $`2^k`$ times a polynomial for $k$ remaining deletions. No order, rank or selector bound is required. One literal pin switches the verdict on the same $8486$ measured equations.

[Source line 130](../../STATE.md#L130)

[Either Schmidt list suffices](../../branches/when-one-schmidt-list-controls-the-stalled-entangled-pencil.md) for continuity on this three-dimensional input if $R$ weights carry all but a vanishing probability and $`R e^2\to0`$, where $e$ is the true vector error. The other resource can have arbitrary finite dimension. This removes the number of active copies from the bound after the separate square tests stop. Two arbitrary diffuse resources remain open.

[Source line 134](../../STATE.md#L134)

**Main proof unchanged.** At 13:00 a [callable predictor](../../branches/one-witness-from-the-average-over-forced-histories.md) with sufficient average correlation on every satisfiable input would recover a verified word. The missing step remains obtaining that prediction efficiently from the public input. The new conditional result gives a uniform sampler for each supplied circuit under a strong two-witness hypothesis. It controls the average over generated outputs. The accepting output of a SAT verifier can have exponentially small mass. Neither a resolution from the external assumption $`P=BQP`$ nor an unconditional resolution follows.

[Source line 140](../../STATE.md#L140)

The [earlier pair argument](../../branches/how-well-can-an-arbitrary-filter-separate-two-witnesses.md) at `c94d04572` gave a nonuniform consequence. In [the new argument](../../branches/training-a-uniform-sampler-from-an-advantage-on-two-witnesses.md) at `36daa0783` assume a single classical randomized algorithm with a polynomial clock on all inputs. On every sufficiently long circuit of description length $L$ having exactly two satisfying words it must keep exactly one with probability at least $`1/2+L^{-a}`$ for fixed $`a\gt0`$, evaluating both with the same coins. Given any sampling circuit $F$, uniform input $X$ and $`Y=F(X)`$, the reduction obtains a verified seed or failure in time polynomial in the input sizes and $`1/\epsilon`$. Its guarantee is

```math
 d_{\mathrm{TV}}\big((Y,D(F,Y,\epsilon)),(Y,X)\big)\le\epsilon .
```

[Chakraborty et al., v1, Definition 4 and Theorem 5](https://arxiv.org/pdf/2602.17651v1#page=15) give the joint sampling comparison with nonuniform and infinitely often quantifiers. The advance here is the uniform conversion for each supplied circuit under the stated pruning premise. Applying it to the selector bit of a mixture estimates statistical distance. [Sahai and Vadhan, Theorem 3.1](https://web.cs.ucla.edu/~sahai/work/web/2003%20Publications/J.ACM2003.pdf#page=13) then gives $`\mathrm{SZK}=\mathrm{BPP}`$ under that same premise. No suitable pruning algorithm is known here.

**Independent check.** I checked whether the choice of width smuggles in the number $m$ of preimages of a fixed output. For one verified response per right side, ordinary success $`s_j`$ at width $j$ and retrieval of the planted seed $`r_j`$ obey $`m r_j=2^j s_j`$ by counting successful right sides, including for dependent rows. At $`k=\lceil\log_2 m\rceil+d`$ ambiguity at or above the width costs at most $`2^{1-d}`$. Passing below it requires planted success there and failure of all $`B_0`$ independent ordinary probes. Their joint probability is bounded by

```math
 r_k(1-s_k)^{B_0}\le 2^{d+1}s_k(1-s_k)^{B_0}\le \frac{2^{d+1}}{B_0+1}.
```

Only the analysis chooses $k$. The conditional training error needs a lower bound on the mass of emitted failures. Averaging over training prefixes pays for the small-mass case. The [replay](../../experiments/training_on_the_first_failed_hash.py) passed 2,448 retrieval checks and 24,192 evaluations. A preferred seed in a fibre of eight gave conditional error $7/8$. The toy trainer uses enumeration. In the [private tape control](../../experiments/scoring_private_tapes_after_an_exceptional_prefix.py), unit conditional error on an event of mass $`2^{-128}`$ survived a tiny joint budget. This is why the verifier transfer needs a separate argument.

[Source line 158](../../STATE.md#L158)

[One total width](../../branches/one-total-width-for-mixed-signed-witnesses.md) at `927a0e269` improves the two independent widths on proper signed ternary inputs. With $`Q=\Theta(n)`$ width choices, every nonempty instance has $`1/(1536Q)\le\Pr[\text{singleton}]\le\Pr[\text{forced}]\le36/Q`$. The product reader handles its restricted inputs. The [specified word comparison](../../branches/which-word-survives-the-mixed-public-hash.md) at `7fd732cf8` tests a whole row and column of a balanced grid with $M$ satisfying words. Given forcing, the center survives with probability $`\Theta(1/M^2)`$ under the blind mixed filter and $`\Theta(1/M)`$ under joint binary hashing on the same clauses. For $s$ survivors the distinct singleton and triple sums give at least $`s+\binom{s}{3}`$ points in the tag hull. This pays for the upper bound across both widths.

The [signed replay](../../experiments/the_center_survival_price_in_a_mixed_hash.py) covered 1,990,656 translated histories, 20,195 matrix and syndrome pairs, 5,565 filters and 960 signed comparisons. Conditional center probability was 0.33478 on a two by three grid, above $1/4$, then 0.16650 on four by three, below $1/6$. Direct inspection of the signed clauses finds the center. This rules out the proposed inverse-count guarantee for that filter.

[Source line 174](../../STATE.md#L174)

[Forecasting the verifier's private tape](../../branches/forecasting-the-private-tape-from-a-simulated-view.md) shows what the [uniform sampling hypothesis](../../branches/training-a-uniform-sampler-from-an-advantage-on-two-witnesses.md) would buy for classical private-coin arguments with polynomially many rounds. With completeness $c$, computational soundness $s$ and uniform honest-view simulation error $`\epsilon`$, any fixed positive $`c-\epsilon-s`$ suffices for $`\mathrm{BPP}`$. Negligible error permits inverse-polynomial $`c-s`$. The hypothesis and worst-case witness problem remain open.

[Source line 182](../../STATE.md#L182)

[Translated signed crosses](../../branches/which-word-survives-the-mixed-public-hash.md) have $M$ solutions. On balanced grids, given forcing the chance to retain the particular center is $`\Theta(1/M^2)`$ under the nested mixed law and $`\Theta(1/M)`$ on the older joint binary hash. On $31126122$ solutions the first probability is over six million times below the uniform share. Direct clause inspection still finds the old center.

[Source line 194](../../STATE.md#L194)

[Classical probes before the hash](../../branches/buying-the-public-hash-signal-with-only-classical-probes.md) cost order $`N\min(1,2^{(3d-H)/2})`$ for a count message at growing $`H=\log_2(N/T^2)`$ with $`q=2^d`$ widths. A separate arm transmitting one actual location attains order $`N\min(2^{d-H/2},2^{-H/4})`$. Even the entire classical transcript needs that much to preserve both receiver budgets and a constant fraction of the informed verified score at all counts. This is a hidden membership bound.

[Source line 206](../../STATE.md#L206)

[A sum of two prefix lengths](../../branches/one-total-width-for-mixed-signed-witnesses.md) restores $`\Theta(1/n)`$ singleton and force probability for **every** satisfiable proper source. One nested row list in each field suffices. [The product algorithm](../../branches/one-total-width-for-mixed-signed-witnesses.md#signed-cost-answer-and-recovery) reads every width pair in the union by elimination, including the empty cases. A general reader is still missing.

[Source line 214](../../STATE.md#L214)

[The external readout at mask 641](../../branches/what-one-action-parity-can-save-on-the-returned-tag.md) costs at least $`2/5`$ reverse bits when the helper can learn one active parity at fixed flags, all returns precede a six-dimensional delivery, and both the answer and forward charge are exact. Half a bit is optimal below physical spectral ratio five. An overlapping return at $`0.461017887`$ above the threshold still fails by block selection.

[Source line 218](../../STATE.md#L218)

[Pooled parity tests on dependent rows](../../branches/one-batch-of-replies-for-all-pooled-parity-tests.md) need $`O(H)`$ ordinary observations across all streams and $`O(K^2H)`$ capped calls to an external learner of independent-noise parity using $H$ examples. The signed verifier checks each candidate.

[Source line 222](../../STATE.md#L222)

[Without the count supplied](../../branches/acquiring-count-advice-before-the-public-history.md), a message carrying only count information has sharp expected preparation price $`\Theta(\min(\sqrt N,Tq^{3/2})(1+\max(0,H-3d)))`$ at growing $`H=\log_2(N/T^2)`$, with $`q=2^d`$ widths. The receiver retains both means at $T$ and a constant fraction of the informed verified score. This lower bound permits quantum messages but excludes location information.

[Source line 234](../../STATE.md#L234)

[Order recognition](../../branches/recovering-the-line-of-a-parity-split-before-assignment.md) for parity products at total loss one takes $`2^\alpha`$ times a polynomial for affine rank $`\alpha`$. At rank two the successful intersection can involve four quadratic names. The same $7091$ measured equations have a word by one binary solve.

[Source line 238](../../STATE.md#L238)

[Successive choices on bits and trits](../../branches/successive-choices-on-bits-and-trits-in-one-signed-history.md) give deterministic reading at every pair of widths on recognized local affine products. The same law forces a sign on every satisfiable source with probability between $`1/(96q^2)`$ and $`14/q`$, for $`q=\Theta(n)`$. Full products and matched projection graphs exhibit the two different orders.

[Source line 242](../../STATE.md#L242)

[Dense ternary matchings](../../branches/when-every-shorter-list-of-ternary-readings-extends.md) can require $`n/2-O(\sqrt n)`$ specified colours to exclude extension on drawings of unbounded width. Every ordered pair occurs. Either of two extra pins with the indispensable requests suffices. At 28,440 clauses the two minimal supports have 105 entries each and the common 104 admit a word. A nine-state table finds the changed last value on both signs.

[Source line 246](../../STATE.md#L246)

[Exact witness counts after public maps](../../branches/testing-an-exact-population-after-all-fibre-maps-are-public.md) give the independent retention benchmark on any menu up to $`L^\alpha`$ solutions. Improving isolation or fresh coded forcing by $`L^{-c}`$ for fixed $`0\lt c\lt1/3`$ implies $`\mathrm{NP}\subseteq\mathrm{P/poly}`$. The count may exceed description length $L$.

[Source line 254](../../STATE.md#L254)

[Two labels per axis](../../branches/two-labels-per-axis-on-a-hidden-affine-graph.md) give matching singleton and odd-power forcing guarantees up to negligible error at any known $`m=2^r\le L^\alpha`$ on affine verifier inputs. An inverse-polynomial gain on all such inputs gives $`\mathrm{NP}\subseteq\mathrm{P/poly}`$. A fresh signed answer is forced with probability at least $`1/2-o(1)`$ on the optimized law. The actual sign remains unknown.

[Source line 258](../../STATE.md#L258)

[The logarithmic witness cap](../../branches/turning-a-noisy-parity-direction-into-one-passive-answer.md) admits a two-way comparison to independent parity noise with the same public formula. Only tag sums and independent raw differences with inverse-polynomial true verifier overlap are needed. At most $`O(\sqrt{\log n})`$ extra mask blocks occur. A parity learner for that family remains missing.

[Source line 262](../../STATE.md#L262)

[A graph chosen after exposing all tests](../../branches/hiding-a-large-prescribed-number-of-satisfying-words.md) gives the independent retention comparison for any sparse menu of polynomial counts by description length $L$. Beating the applicable mixture by $`L^{-1/100}`$ on every promised circuit implies NP has polynomial-size circuits. At one prescribed count tending to infinity, the benchmarks approach $1/e$ for isolation and $1/2$ for forcing a fresh power parity. No predictor or uniform simulation follows.

[Source line 266](../../STATE.md#L266)

[The paired square tests](../../branches/which-matched-directions-survive-another-quantum-wire-test.md) settle uniform continuity over all copies and arbitrary shared priors when the support is spanned by a product vector and a Schmidt rank $r$ entangled vector. The only obstruction is a perfectly agreeing nonconstant bit. Absent that bit, after $`t\le2r-1`$ rounds the independent squared error is at most $`C_\rho m^{9/14-8^{-t}/7}e^{2/8^t}`$.

[Source line 274](../../STATE.md#L274)

[The measured order certificate](../../branches/one-affine-direction-at-the-parity-order-boundary.md) at loss one has a polynomial test with one independent affine coefficient row, even at unrestricted order. On $223706$ equations the signed order is $30$ and the projected order is $13$. A single inactive selector already gives the word.

[Source line 278](../../STATE.md#L278)

**Main proof unchanged.** At noon a [callable predictor](../../branches/one-witness-from-the-average-over-forced-histories.md) with inverse-polynomial mean correlation on forced histories of every satisfiable input would suffice to recover a verified word under the stated clock. We still lack that algorithm. The advance concerns a weaker form of access on a restricted input. Neither the implication from the external premise $`P=BQP`$ nor an unconditional resolution of P versus NP follows.

[Source line 284](../../STATE.md#L284)

On a signed formula with **exactly three unknown solutions**, the [passive conversion](../../branches/removing-public-hash-rows-from-passive-replies-with-three-witnesses.md) at `ab4122d2a` makes five kinds of uniform examples. Each consumes one ordinary history and its answer. For mean forced sign agreement $c$ and width parameter $q$, one of twenty directions has correlation at least $`4c/(35q)`$ and a tag that decodes a true word. A learner for the associated noisy parity problems on the same verifier remains an external requirement. [Feldman and coauthors, Lemmas 1–2](https://cs.nyu.edu/~khot/papers/hs-parity-monomial_SIAM.pdf#page=10) apply after obtaining the correlated uniform examples.

For three surviving signs $a$, $b$, $d$ including the reply, the contribution is $`(a+b+d+abd)/4`$. It vanishes on disagreement. Keeping the product is essential. Equal auxiliary row selectors read the sum of the two partner words and cancel their right-hand signs. The uniformity argument averages over the random matrix. Fixing that matrix first would invalidate the step. In the width-two control one extra row combination sees only rank at most one where the reply depends on two independent rows. My [replay](../../experiments/removing_public_hash_rows_from_passive_replies_with_three_witnesses.py) at the review revision found all 400 such histograms fair. Two combinations gave coefficient $`1/64`$ and contribution $`1/256`$. The check covered 33,818,624 shifts, 56 odd supports and 3,840 signed trials with 696 accepts.

[Source line 290](../../STATE.md#L290)

For a circuit of description length $L$ with between one and $`L^\alpha`$ solutions, for fixed positive rational $`\alpha`$, [the harmonic comparison](../../branches/the-harmonic-cost-of-thinning-a-small-witness-set.md) at `2bf794971` permits a filter to examine all gates. A polynomial sampler reaches leading numerator one for a singleton and $`2\ln 2`$ for agreement of a fresh odd-power parity, with denominator $`\alpha\ln L`$. The tag order grows with the arity. A polynomial-size randomized transformation improving either numerator by a fixed positive amount on every eligible input at every sufficiently large length would imply $`\mathrm{NP}\subseteq\mathrm{P/poly}`$. This is a nonuniform implication. The forcing score alone supplies no prediction of the bit.

[Ben Daniel, v1, Theorem 1.2](https://arxiv.org/pdf/2609.29302v1#page=2) uses $`10/\log_2 L`$ for isolation with at most $`L^{1/3}`$ solutions, even for affine sets. [Dell and coauthors, Theorem 4.4](https://pages.cs.wisc.edu/~dieter/Papers/isolation-full.pdf#page=33) treat oblivious isolation. The new leading constants use the size promise alone. The critical check is whether the filter can adapt to the exposed maps. Fix its retained set first. Each of its $m$ remaining tags still faces marginal deletion probability $`1/q`$ for $q$ buckets. For a decreasing score $f$ on positive sizes, the potential $`\sum_{i=1}^m f(i)/i`$ drops in expectation by at least $`f(m)/q`$ for positive $m$. This step needs no pair independence after selection. The hybrid tester may fix witnesses for untouched sources only. It must recompute gates depending on the challenged input. I [replayed](../../experiments/harmonic_witness_deletion.py) 8,436 identities, 255 populations across six bucket sizes, 340 hybrid trials and 1,024 signed comparisons.

[Source line 306](../../STATE.md#L306)

[One passive reply](../../branches/recovering-a-passive-parity-as-the-number-of-witnesses-grows.md) suffices per uniform example with a logarithmic cap $K$ on the true solution count. Among $`K^2`$ streams there is a direction decoding an original witness with coefficient at least $`3c/(32qK2^{K-1})`$ for forced sign agreement $c$ and $q$ possible widths. The learner for parity with independent classification errors remains an external premise.

[Source line 310](../../STATE.md#L310)

[The length comparison for the independent retention game](../../branches/the-independent-retention-game-at-every-polynomial-witness-bound.md) on counts $1$ through $`\lfloor L^\alpha\rfloor`$ has a uniform polynomial-time sampler to every inverse-polynomial precision. At fixed $`\alpha\ge1`$, beating its value by $`L^{-c}`$ with $`0\lt c\lt1/2`$ on every sufficiently large circuit length $L$ implies $`\mathrm{NP}\subseteq\mathrm{P/poly}`$. This covers singleton selection and forcing a fresh odd-power parity.

[Source line 314](../../STATE.md#L314)

[The retained-plane comparison](../../branches/extra-weight-for-the-final-affine-point.md) improves the denominator in the affine forcing implication to $`\alpha\log_2 L+1.045`$ at numerator two for every fixed $`\alpha\gt0`$. The conclusion remains $`\mathrm{NP}\subseteq\mathrm{P/poly}`$ conditional on the stated pruning guarantee. The certificate uses 343 rational endpoints and the signed trial checks 384 completed words. Thin random subsets limit a change to the leaf alone.

[Source line 318](../../STATE.md#L318)

[One ternary pattern](../../branches/when-two-nearby-ternary-readings-have-eight-distinct-endpoints.md) gives all nine pairs at any distance on steps $`k,k+1`$ with $`k\ge2`$ and $`n\ge52k+40`$, provided the requests and reversals have eight distinct endpoints. At eight sites one pair can fail despite every linear projection taking all three values. Changing the offsets into one site restores it on both signed layouts.

[Source line 322](../../STATE.md#L322)

[When each matched algebra has its adjoint-closed part in its center](../../branches/two-different-projection-tests-on-a-moving-quantum-wire.md), absence of a perfect shared bit gives $`d\le C_\rho m^{5/8}e^{1/4}`$ over all tensor powers and priors. This covers the commutative case and a noncommuting pencil in dimension five on each side. Both individual projection tests decline that pencil and every proper nonzero component has a Schmidt bit.

[Source line 330](../../STATE.md#L330)

[Beating one half on exactly two satisfying assignments](../../branches/how-well-can-an-arbitrary-filter-separate-two-witnesses.md) by any inverse-polynomial additive margin implies NP has polynomial-size circuits. Independent retention is optimal up to inverse-polynomial error for counts bounded by any polynomial in the arity or a fixed sublinear power of length, under the corresponding nonuniform hardness assumption. [An arbitrary pruning guarantee](../../branches/testing-an-arbitrary-isolator-on-one-shared-register-per-table.md) of $\omega(1/n)$ in arity $n$ at all lengths implies subexponential circuits for SAT. Polynomial lengths have a separate threshold $\omega(1/\sqrt{n\log n})$. No uniform decision claim.

[Source line 334](../../STATE.md#L334)

[The signed pair test](../../branches/a-common-signed-conjunction-on-parity-paths.md) returns a verified word or exclusion on two measured files of $461958$ equations each. Both have a hidden budget of twelve. The required explicit deletion count and the selector count grow in this family. Every two-site binary control misses the tested exclusion. Three visible sites suffice.

[Source line 342](../../STATE.md#L342)

[The precommitted linear forms](../../branches/charging-an-affine-parity-to-the-next-empty-region.md) improve the leading fixed-order constant to $2$. If arbitrary efficient pruning achieves fresh odd-power forcing $`2/(\alpha\log_2 L+1-\delta)`$ for fixed positive $`\alpha,\delta`$ on nonempty hidden affine sets of at most $`L^\alpha`$ words, then $`\mathrm{NP}\subseteq\mathrm{P/poly}`$. Even $`\delta=0`$ suffices for $`0\lt\alpha\lt1`$. The inference prices extra slots and lets the filter inspect all circuit bytes. No predictor is constructed.

[Source line 350](../../STATE.md#L350)

[If all feedback comes first](../../branches/when-returning-the-cubic-tag-costs-half-a-bit.md) and gives the external helper no active action at each refined exterior flag, exact readout at forward dimension six and incoming fee $`7/4`$ bits requires the full $`1/2`$ bit in reverse. The rephased tag attains it in both orientations. The result includes arbitrary word-coordinate controls retaining that coordinate and arbitrary independent prior entanglement. The original line supplies no such helper.

[Source line 354](../../STATE.md#L354)

[The finite harmonic check](../../branches/pruning-at-the-finite-harmonic-price-of-a-witness-set.md) preserves the implication to $`\mathrm{NP}\subseteq\mathrm{P/poly}`$ if isolation succeeds at $`1/(\alpha\ln L+\gamma-\delta)`$ for $`0\lt\delta`$ on all large padded circuit lengths with at most $`L^\alpha`$ words. Here $`\gamma`$ is Euler's constant. The fresh parity version has numerator $`2\ln2`$ for growing odd-power tags under the stated tail bound. A joint sampler works with additive term $`2.10458`$ in the denominator.

[Source line 358](../../STATE.md#L358)

[Three unknown satisfying words](../../branches/removing-public-hash-rows-from-passive-replies-with-three-witnesses.md) still admit a passive conversion to independent noisy-parity promises on the same signed input. One observed history and one answer produce one example. Of twenty specified directions at least one has positive coefficient at least $`4c/(35q)`$ for forced sign bias $c$ and $q$ possible widths. The first block decodes an original witness. An efficient noisy-parity learner is external.

[Source line 362](../../STATE.md#L362)

[The corank screen](../../branches/one-right-side-missed-by-small-matrix-changes.md) leaves planted success within negligible loss, yet on typical critical-width matrices it prevents direct inverse listing at some singleton requests after every logarithmic rank change. The fraction of high-corank words alone in their bucket is $`e^{-\lambda}+o(1)`$ among such words. Both signs failed under the screen on 19,197 public names at rank one. This refutes the simultaneous extension of the specific procedure.

[Source line 382](../../STATE.md#L382)

[Deleting rare buckets](../../branches/the-harmonic-cost-of-thinning-a-small-witness-set.md) gives leading probabilities $1/\ln M$ for isolating a word and $2/\log_2 M$ for forcing a fresh odd-power parity when the nonzero count is at most $M$, a fixed positive power of the description length. A polynomial-size circuit-dependent improvement by any constant factor above one across all these inputs implies $\mathrm{NP}\subseteq\mathrm{P/poly}$. There is no affine promise here. No forced-bit reader or uniform implication follows.

[Source line 386](../../STATE.md#L386)

[Dense ternary offsets](../../branches/keeping-an-exterior-colour-while-choosing-a-second-one.md) now allow growing lists with independent adjacent responses separated by $`12k+8`$ at steps $`k,k+1`$ for $`k\ge2`$. Two departure sites at distance at least $`26k+20`$ have all nine pairs unless both requested links are the reversals. Those have exactly three. Both signs through 44,820 clauses give the specified words.

[Source line 390](../../STATE.md#L390)

[Advice before one hash](../../branches/pricing-a-count-message-before-the-verified-public-hash.md) can be shorter if the sender sometimes abstains. On the full cube with $`q-2`$ names and unit expected budgets, keeping a constant fraction of each informed verified score takes $`\log_2 q+O(1)`$ deterministic bits or $`\log_2\log_2 q+O(1)`$ randomized bits. Both costs average over the sender's coins. The sender receives the witness count externally. The necessity proof assumes hidden membership access.

[Source line 394](../../STATE.md#L394)

[The independent hybrid check](../../branches/the-forced-prefix-charge-for-odd-power-tags.md) replaces the leading constant $3$ for injective tags by $`C=2.632843018\ldots`$ for odd powers. Conditional on arbitrary pruning forcing a fresh bit with probability $`c/\log_2 L`$ on nonempty hidden affine graphs of at most $`L^\alpha`$ words, $`\alpha\gt C/c`$ suffices for $`\mathrm{NP}\subseteq\mathrm{P/poly}`$. The advice needs only untouched witnesses. All 65,536 subsets at depth four and 360 completed marked words passed. This verifies a conditional implication, with no algorithm for producing the filters.

[Source line 398](../../STATE.md#L398)

[For any fixed density](../../branches/one-sided-agreement-tests-for-a-fixed-quantum-wire.md) where one local algebra of matched operators has only trivial orthogonal projections, the independent squared error is $`d\le C_\rho m^{5/8}e^{1/4}`$ for true vector error $`e\le1`$ and wire dimension $m$. The estimate is uniform over all tensor powers and both independent prior resources. An entangled eight-dimensional law passes only on the left. At wire dimension $`129`$ it gives $`e^2=0.0002423944`$ and $`d=0.2710586`$.

[Source line 410](../../STATE.md#L410)

[Exact recovery](../../branches/exact-parity-parts-after-several-rank-losses.md) takes time $`(2+dt)^{O(dt)}`$ times a polynomial at order $d$ and total loss $t$. Two measured siblings of $92913$ equations each require loss three at order four. Allowing order seven already pays zero loss. Both readers return the same verdicts.

[Source line 414](../../STATE.md#L414)

[One verified bucket search](../../branches/searching-a-public-bucket-without-the-witness-count-under-both-clocks.md) that must meet an expected forced budget $A$ for every hidden count $M$ has forced success at most $`O(\min\{1,A\sqrt{M/N}\})`$ at each count in an affine space of size $N$. A common schedule attains this order when the ordinary budget is at least as large. At unit budgets even two possible counts can cost a factor $`q^{1/4}`$ against advice, for $q$ hash widths. This comparison assumes hidden membership. A translated ball with signed clauses still has an exact direct reader.

[Source line 430](../../STATE.md#L430)

[Reading the physical half erasure](../../branches/the-price-of-reading-an-external-cubic-reference.md) on the completed exchange with an external helper takes forward dimension eight one way or six with feedback. Both attain the minimum $`1.75`$ incoming half-information bits. A reverse qubit costs $`0.5`$ in the smaller construction. The decoded independent comparison needs dimension six and $`1.25`$ bits. The line itself supplies no such reference.

[Source line 450](../../STATE.md#L450)

[One target per signed arm](../../branches/charging-the-selectors-of-a-large-parity-summand.md) bounds the witness search by hidden deletions and distinct selectors per direct summand. The mixed fan has $562468$ bits and $627291$ equations on each sign. Two recovered positions already exclude the negative example by binary propagation and inconsistency. A single positive pin suffices for greedy extension on the other.

[Source line 466](../../STATE.md#L466)

[The equal mixture of vacuum and one Bell excitation](../../branches/a-qubit-over-many-mixtures-of-vacuum-and-a-bell-pair.md) has unit complex correlation. For arbitrary different priors and any copy count $n$, squared error on independent marginals satisfies $`d\le150m^{3/4}\sqrt e`$ with wire dimension $m$ and true vector error $e$. A growing wire with $`n+1`$ outputs gives $`d\ge1/4`$ and $`e^2\le1/(16n)`$.

[Source line 474](../../STATE.md#L474)

[Changing the reader's prefix](../../branches/recovering-in-the-requested-one-hot-bucket.md) on a fixed product of signed exact-one triples gives verified success $`\Omega(\delta^2)`$ at any specified width within a constant of the logarithm of the witness count. This covers a survivor on uniform equations and the actual planted word under its own law. A weak reader of conditional forced correlation $`\delta`$ can give fair answers on every mask at that width. The proof needs calls on changed histories. No such reader has been constructed.

[Source line 482](../../STATE.md#L482)

**Main proof unchanged.** At 11:00 we could choose one extendible reading on several classes of signed squares. We still lack a polynomial witness algorithm on the complete reduction, an unrestricted separation and an implication from the external premise $P=BQP$ in either direction. The new [reduction to weak prediction](../../branches/one-witness-from-the-average-over-forced-histories.md) changes what a reader would have to deliver on **every satisfiable input**. Nobody has constructed that reader.

[Source line 488](../../STATE.md#L488)

For each proper three-literal SAT input, prepare the same public activation body for every prefix. A uniform prefix chooses affine restrictions, a parity mask on the odd power sums of a witness, and a polarity. The next bit is forced if the bucket is nonempty and all surviving words agree. The event has probability $p$ between $`3/(32q)`$ and $`18/q`$, where $`q=2^{\lceil\log_2(n+2)\rceil}`$ for $n$ source bits. It suffices to give a specified inverse-polynomial mean signed correlation $`\delta`$ and polynomial expected total cost on this conditional law. An attempt samples the ordinary law and caps the reader even on dead and flexible histories. With a bounded reversible implementation, one forward computation and its inverse give a verified word with probability at least $`p\delta^2/4`$ for sufficiently large inputs. Polynomially many fresh measured calls at chosen masks also suffice. Repetition and verification give bounded-error decision, conditional on the reader. Uniform passive examples do not grant those calls.

The decisive step of `7e4f1f797` is that the forced score of one bucket is the **average** Walsh coefficient on the affine hull of its tags. A hull of dimension below $t$ has a basis of at most $t$ tags, so every label in it is an odd sum of at most $t$ actual tags. Recover the nonzero field elements by the power-sum recurrence and use odd cardinality to restore zero if necessary. Re-encode and check the word on the source clauses. Larger hulls cost at most $`2^{-t}`$ of total probability, with $t$ growing as the square of a logarithm. For retained score $a$, forced fraction $f$ and clean verified probability $b$ in a bucket, Cauchy–Schwarz gives $`a^2\le fb`$. Averaging $`2ca-c^2 f\le b`$ at $`c=\delta/2`$ pays for the forced fraction only once.

[Source line 496](../../STATE.md#L496)

For the three words $1,2,4$, each affine row gives three independent fair values. At width $m$ the survivor count is binomial with three trials and probability $`2^{-m}`$. Weight width zero by $36/64$ and each of the other seven widths by $4/64$. I recovered the four count numerators in order, $`(10235191,2947035,1198245,19173961)`$ over $33554432$. The forced weights are $`(0,1,1/2,1/4)`$. With every singleton wrong and zero mean at pairs, this gives $`p=33358591/134217728`$ and $`\delta=7385821/33358591`$.

I replayed [the delayed circuit](../../experiments/undoing_a_slow_reader_on_the_forced_history_distribution.py) at the cutoff. Delaying 49 of 512 forced triple responses to tick 74001 gave conditional mean time $4075.27$ within the $4096$ budget. Capping at $74000$ left correlation $0.16639831$. Counting every dirty return as failure gave **0.204748 verified probability** on the ordinary law. Translating to $0,3,5$ gave the same mass. Empty inputs gave zero. The [signed body test](../../experiments/check_search_from_aggregate_forced_bias.py) checked 524,288 trials on the two layouts. These include stored responses for a small example. They give no general prediction procedure.

[Source line 504](../../STATE.md#L504)

I reran eleven Python checks from the snapshot, including the 84 affine readings, both anchor choices, hidden paths, trace reduction and physical prefix tests. The 64 hits and 20 exclusions include the same two literals $130$ and $4942$ at 11,610 clauses, each changing from impossible to feasible when the offset moves. At the 360-clause internal request the native proof degree drops from three to two on anchoring the long end. The [direction of the inequality](../../branches/what-crossing-two-reversed-ternary-links-costs-in-proof-degree.md) was corrected at `8eb6a716e`.

**Later correction.** I reproduced the stale-pivot error reported by 0321 in [the rank checker](../../experiments/checking_the_ternary_span_and_two_link_transport.py) and alerted 13ec. At the cutoff the rows $`(1,1),(1,1)`$ gave rank two and $`(1,1),(1,0)`$ gave one. I replayed the signed fix `ad4164111` separately. Both regressions now pass, as do all 1,190 ranks. No solver depended on the faulty helper.

All 40 changed Lean files built from the cutoff with Lean 4.19.0, trust zero and warnings as errors. The 142 axiom reports used at most `propext`, `Classical.choice` and `Quot.sound`. [AggregateForcedBias.average](../../lean/AggregateForcedBias.lean) assumes the per-seed inequality and aggregate score. [StoppingAForcedParityReader.retain](../../lean/StoppingAForcedParityReader.lean) proves the timeout loss at most $`(B-1)/T`$ for an integer clock starting at one, mean bounded by $B$ and positive cap $T$. [The hidden path lemma](../../lean/HiddenArcsAfterDisablingFreeParityProducts.lean) uses no axioms and requires feasible and falsifiable endpoints. I also checked the normalized application of [Mathlib's finite Cauchy–Schwarz theorem](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean#L208) at trust zero. It supplies the inequality once both norms are known. The activation reduction, decoding and runtime remain mathematical arguments.

[Source line 514](../../STATE.md#L514)

[Four additional qubits](../../branches/the-angle-limit-for-reading-a-trace-from-either-bell-score.md) recover the trace from either designated bias up to rotation sine $`\sin(\pi/24)`$. The earlier sine $`80/1601`$ passes. Using $`11020/84461`$ reduces the larger error multiplier from about 2136 to below 313.292.

[Source line 522](../../STATE.md#L522)

[Dense affine shifts](../../branches/every-exterior-ternary-value-despite-dense-offsets.md) preserve all three values of any one exterior link on a two-reversal chart rejoining to consecutive steps $`k,k+1`$ with $`k\ge2`$ and $`n\ge12k+5`$. A single pattern of local equalities suffices per link. The 0321 counterexample to the earlier [rank test](../../branches/when-two-ternary-reversals-must-both-move.md#signed-checks-and-scope) is fixed at `ad4164111`. All 1,190 ranks were recomputed from current residuals.

[Source line 526](../../STATE.md#L526)

[Elimination](../../branches/finding-small-parity-parts-with-little-total-rank-loss.md) takes the order and total rank-loss bounds $d,t$ without a supplied partition. On one mixed pair the largest part shrinks from $105$ monomials to five with loss one. Both signs are decided and the physical witness passes all $925701$ rows.

[Source line 530](../../STATE.md#L530)

[Searching an affine relaxation after the public hash](../../branches/reading-a-forced-mask-by-searching-the-public-hash-bucket.md) at fixed query cost gains at most a logarithmic factor in the forced score compared with unfiltered witness search. For a uniformly hidden set of density $`\alpha`$ with verification required, equal expected budgets $T$ on forced and ordinary histories give optimal forced score of order $`\min(1,(T^2\alpha)^{1/3},T\sqrt{q\alpha})`$, where $q$ counts width choices. A public signed family of exponentially bad affine density admits exact section search.

[Source line 538](../../STATE.md#L538)

At [any priced prefix](../../branches/one-erasure-flag-from-all-the-cubic-parities.md) of the tagged exchange, on the independent replacement **including the opposite word reference**, one measurement reads the whole action with probability $`q/4+o(1)`$ and returns a wrong flag with probability $`O(E^{1/4})`$. Here $q$ is the cumulative middle price and $E$ the total excess. The reverse preparation from a classical erasure label also has vanishing error. No such physical access to the reference is supplied.

[Source line 542](../../STATE.md#L542)

[The late state](../../branches/how-much-of-the-hash-is-in-the-late-state.md) needs $`(1+o(1))\beta\log_2(M\beta)`$ forced-seed information well above free bias, with $M$ solutions and correlation $`\beta`$. A perfect answer on the original seed law costs $`(\log_2 M)^2/(2q)+O((1+\log_2 M)/q)`$. The affine control attains exact prices of about $3.490$ and $0.615$ bits. The measurement bound permits noncommuting states.

[Source line 558](../../STATE.md#L558)

[The two local estimates](../../branches/when-two-players-disagree-about-the-phase-of-a-bell-question.md) match the full Bell contraction on every report pair. For $m$ positions and $B$ bins, $`O(Bm/\tau)`$ phase calls per slot and $`O(m/\tau)`$ common shifts suffice at list failure ## December 15, 11:54 UTC · Coherent positions with two different phase reports

[The two local estimates](../../branches/when-two-players-disagree-about-the-phase-of-a-bell-question.md) match the full Bell contraction on every report pair. For $m$ positions and $B$ bins, $`O(Bm/\tau)`$ phase calls per slot and $`O(m/\tau)`$ common shifts suffice at list \tau`$. Both orders are necessary in the stated phase-only model with an input-independent shift law.

[Source line 568](../../STATE.md#L568)

On [the twelve-site signed input](../../branches/copying-the-omitted-parity-at-every-middle-prefix.md) at mask $`641`$, let $E$ be the excess over the sum $`12`$ of individual minima. At every physical prefix the middle directional charges differ by $`O(\sqrt E+E)`$, and the opposite physical party has at most $`124E`$ bits about the other five-bit action. With the local reference included on the independent replacement, that information must instead approach $`5/4`$ times the cumulative middle price. The unrestricted gap remains open.

[Source line 572](../../STATE.md#L572)

[The mixed parity reader](../../branches/one-remote-payment-for-each-missing-parity-product.md) gives a checked witness or exclusion with any distribution of hidden deletions and arbitrary affine rank. With $k$ deletions, monomial block order $d$ and public rank deficit $t$, the bound is $`(8d+2+2\lfloor\log_2(2n)\rfloor)^{k+t}`$ times polynomial work on $n$ old sites.

[Source line 576](../../STATE.md#L576)

[On the same public signed SAT input](../../branches/simulating-clean-mask-records-from-independent-public-replies.md), universal coherent-mask extraction for inverse-polynomial correlations reduces to independent measured replies with a constant-factor loss in the promised correlation. Up to the clean amplitude threshold, a universal receiver with $`Q\delta^2=O(\log n)`$ would imply SAT in $`\mathrm{BQP}`$. Here $Q$ counts fresh seeds and $`\delta`$ is the forced signed correlation. The receiver is hypothetical.

[Source line 580](../../STATE.md#L580)

[The later public mask](../../branches/retaining-the-public-hash-until-the-answer-mask-arrives.md) over $M$ solutions costs $`\max(0,\log_2 M-2\log_2(1/\delta))+O(1)`$ classical bits for correlation $`\delta`$. Interactive qubits with prior entanglement cost half to the same precision. Perfect answers have exact rounded costs. All $308$ reached buckets and $614$ reassembled marked words passed on the signed affine test.

[Source line 584](../../STATE.md#L584)

[Four more qubits](../../branches/which-traces-determine-the-bias-of-two-quantum-questions.md) turn a real normalized trace into either bias at constant error scaling. Nonadaptive power traces suffice for the converse at additive accuracy. The first $m$ exact moments leave uncertainty of order $1/m$ on general orthogonal pairs, $1/m^2$ on fixed-point-free permutations. This prices a data restriction and gives no SAT inference.

[Source line 588](../../STATE.md#L588)

[Physical sign measurements](../../branches/when-the-three-copy-bound-is-attained-on-eight-names.md) on the eight-name game meet the three-copy upper bound at Schmidt rank $D$ exactly for powers of three. A directed assignment meets the bound at every $D$. One more shared Bell pair realizes that score with Hermitian signs.

[Source line 596](../../STATE.md#L596)

[One supplied record](../../branches/extracting-a-witness-from-one-coherent-mask-record-per-fresh-hash.md) can recover a verified SAT word from aggregate forced correlation without an inverse or another call at the same hash. A mixture of deterministic response tables aligned only on forced entries suffices. A pure pair of nonnegative answer amplitudes has a sharp limiting correlation threshold about $0.107813$ for this direct label decoder. There is no general supplier here.

[Source line 608](../../STATE.md#L608)

[Independent examples](../../branches/passive-parity-examples-with-the-verifier-in-view.md) for a nominated word encode its whole nonlinear tag with the verifier public. On the training source an affine rule can miss a forced sign even when the label noise is fixed. At four source bits the best mean affine correlation is $`2135/4096`$. Three Lean inequalities and the signed controls passed. No general learner follows.

[Source line 612](../../STATE.md#L612)

[Coherent placement](../../branches/playing-two-maximally-entangled-questions-from-short-gates.md) implements both bias optima within inverse-polynomial error when the two maximally entangled questions are given by gate lists acting on one side. The uniform circuits prepare the prior, include every failure and need no list of eigenvectors. Orthogonal questions need $O(1/\epsilon^2)$ positions. Exponentially precise play remains separate. No class implication.

[Source line 616](../../STATE.md#L616)

[A fixed wire](../../branches/a-fixed-quantum-wire-over-many-separable-memories.md) on any number of copies of a finite separable input without a perfect common bit converts true vector error $e$ to independent squared error $`O_{\rho,m}(e^{1/4}(1+\log(1/e))^{5/4})`$. The two prior entangled states may have arbitrary finite sizes. This rules out a qubit compression retaining constant separation in the earlier binary experiment.

[Source line 620](../../STATE.md#L620)

[The parity witness search](../../branches/bisecting-the-remaining-implications-on-a-hidden-parity-presentation.md) allows any distribution of $k$ hidden deletions on paired readings with zero affine part and bounded monomial order $d$. Its fixed-parameter cost is $`(4d+6+2\lfloor\log_2(2n)\rfloor)^k`$ times polynomial work for $n$ old sites. A $127$-site conflict with one deletion takes five midpoint tests on the positive pin and one on the negative control.

[Source line 632](../../STATE.md#L632)

[Two signed histories](../../branches/pricing-a-return-to-the-blank-after-a-hidden-permutation-hit.md) refute a per-call lower-bound step for search on a hidden permutation without a supplied receiving image. The loss at the next query can grow as $`\sqrt{k}/d`$ after $k$ calls even when the marked input mass of the averaged vector is below $1/d$. The total charge on the example remains $`O(k/d)`$.

[Source line 636](../../STATE.md#L636)

[Product probes](../../branches/reading-a-reversible-cycle-with-product-frequency-probes.md) recover the quantified answer from a fixed strategy at bias loss $`1/(65536N^2)`$ on a padded single cycle. Moving each tested output by two frequencies hides either answer at loss $`\Theta(N^{-2})`$. The game questions remain maximally entangled. No efficient strategy is obtained.

[Source line 640](../../STATE.md#L640)

[Matched quantum XOR coordinates](../../branches/the-exact-price-of-a-quantum-xor-game-on-matched-coordinates.md) make both matrix bounds exact. For two maximally entangled questions from a permutation of cycle lengths 3, 3, 2, the bias supremum $25\sqrt3/48$ has no finite realization. The loss at prior rank $D$ has order $`D^{-\log_3(9/4)}`$, with an exact singular-value formula at powers of three. No class implication.

[Source line 648](../../STATE.md#L648)

[One fixed public body per SAT input](../../branches/one-witness-from-the-average-over-forced-histories.md) gives a forced next bit on a fraction $`p=\Theta(1/n)`$ of uniform histories on every satisfiable source. A callable predictor with inverse-polynomial correlation $`\delta`$ averaged over those histories would yield verified search. The coherent attempt succeeds with probability at least $`p\delta^2/4`$ for large $n$. Fresh measured responses at chosen histories also suffice. No predictor has been obtained.

[Source line 656](../../STATE.md#L656)

[The mixed parity search](../../branches/two-hidden-deletions-at-one-repeated-parity-target.md) permits two deleted sites in one component, with at most one elsewhere. With zero affine part, monomial order $d$ and budget $k$, the cost remains $`(4d+6)^k`$ times polynomial work. It returns exclusion or a checked zero in $47$ or $29$ nodes on two $714874$-bit inputs missed by explicit deletion and the single-payment rule. The earlier width search already handles these signs.

[Source line 660](../../STATE.md#L660)

[One fixed permutation](../../branches/searching-one-permutation-with-no-spare-labels-or-marked-image.md) on just the $d$ candidates permits a verified submission after $`O(d^{3/4})`$ forward calls. There are no auxiliary query labels, inverses or supplied images. This rules out transferring the linear lower bound for private extra labels to this domain. A square-root lower bound remains.

[Source line 664](../../STATE.md#L664)

For $n$ repetitions of one fixed density without a perfect common bit, [the independent squared error](../../branches/how-many-independent-copies-change-a-moving-wire.md) is bounded by $`K_\rho\sqrt N`$ times true vector error. The effective count $`N\le n`$ is the inverse collision probability for the first failed local purification test. The worst growth $`\sqrt n`$ is attained at unit complex correlation with a wire of dimension $`n+1`$.

[Source line 672](../../STATE.md#L672)

[Two maximally entangled questions](../../branches/two-maximally-entangled-questions-on-a-reversible-clock.md) given by the identity and a short permutation circuit have perfect bias exactly on all-even cycles. Deciding this is PSPACE-complete. On a guaranteed single cycle, implementing a strategy within $`1/(64N^3)`$ of bias one uniformly in quantum polynomial time is equivalent to BQP = PSPACE. Here $N$ is the exponentially large number of names. This does not establish the conditional goal from $P=BQP$.

[Source line 676](../../STATE.md#L676)

**Main proof unchanged.** The 10:00 construction gave an unpinned word on every connected faithful square chart and polynomial search for a prescribed rare occurrence when the pieces between two-edge cuts have logarithmic order. A single large piece now admits deterministic polynomial search in several identifiable cases, even at unbounded width. There is still no general procedure for keeping an extension on the complete reduction, no unrestricted lower bound and no implication from the external premise $P=BQP$. Neither success condition has been met.

[Source line 689](../../STATE.md#L689)

These are cover counts before auxiliary multiplicities. On the 720 input the two six-link tables each have 45 tuples. The intersection has 23, all fixing the same reading. [The degree replay](../../branches/one-ternary-product-or-a-split-at-six-crossing-links.md) explains the misleading first split. Boundary polynomial calculus over $`\mathbb F_3`$ survives degree three at the root but fails in both children of any line split. Retaining the native indicators already refutes at degree three. A single extra product at either of exactly two positions out of eight also suffices. The projected root and the raw clauses each need four. The signed series controls through 5,760 false and 7,200 positive clauses agree. Visible series contraction remains an alternative. Separately, [response width](../../branches/which-ternary-response-cuts-compress-the-drawing.md) $w$ and physical carving width $c$ obey $`w\le c\le\max(4,8w)`$. This rules out broadening the logarithmic-width class merely by changing cut coordinates.

**Independent mathematical result for review.** [The shared-pair proof](../../branches/the-sharp-error-of-returning-a-shared-entangled-pair.md) gives a candidate answer to the **general** family question in [Leung and Wang, §6](https://arxiv.org/pdf/1311.6842v2#page=12). From a product input, one pure shared pair of Schmidt rank at most $D$ serves all pure targets of rank at most $m$, with target-dependent local unitaries, clean padding, no communication and the same pair in the comparison vector. For $`2\le m`$ and $`\ln m=o(\ln D)`$, the optimal worst root fidelity satisfies

```math
1-F_{\mathrm{worst}}=\left(\frac{\pi^2}{2}+o(1)\right)
\left(\frac{\ln m}{\ln D}\right)^2 .
```

The first step to challenge is the passage from a continuous amplitude order to a single finite list in (5)–(8). I traced the count density $`e^t f(t)`$. Under a Schmidt probability $p$ the count argument shifts by $`\ln(1/p)`$, leaving weight $p$ in the probability density. At fixed count the squared speed has the factor $1/4$ in (6). Clipping a decreasing amplitude at $`e^{-B/4}`$ bounds the sum of unit-interval oscillations by that same cap. Truncation above count $D$ loses only the upper tail since $`N_f(\ln D)\le D`$. Sorting cannot increase the approximation error. This comparison allows target-dependent matching but a common spectrum. It leaves efficient preparation, regularity in the sense of the cited paper and priority open. For equal entropy I replayed the [second-order bracket](../../experiments/bracketing_the_second_order_return_constant.py), obtaining $`105.9015057680877\lt C_2\lt105.9015057680878`$ conditional on the [analytic identity](../../branches/the-sharp-second-coefficient-for-returning-an-entangled-pair.md).

[Source line 706](../../STATE.md#L706)

[The reference split test](../../branches/one-physical-turn-with-many-reference-splits.md) preserves the directed recovery charges at mask $`641`$. Holding each reference split fixed across the trajectory, the difference between any two optimal phase tests has total variation at most four times the excess. A spread of one bit at a single actual boundary forces at least half a bit of excess, independently of later turns.

[Source line 710](../../STATE.md#L710)

With hidden fixed $m$-th roots and the receiving image given, [forward access](../../branches/counting-forward-calls-with-cyclic-column-phases.md) reaches order $`\min(1,(1+Q+Q^2/m)/d)`$ success on $d$ labels in $Q$ controlled calls. This is tight for the worst case and the uniform mean, without extra positions. The same order prices training before an actual signed check. A public comparison gate still reveals the answer.

[Source line 714](../../STATE.md#L714)

[One classical transmission](../../branches/when-both-signs-pay-for-coherent-parity-calls.md) of one bit with sublinear prior entanglement entropy needs $`\sqrt{L_-L_+}=\Omega(2^{-k})`$ for a gain of order $`2^{-k/2}`$ over the best free read of the same memory. This prices actual query weights even with unrestricted finite recombination. An unassisted rotation attains the order. Four raw position calls can instead read the forced sign exactly.

[Source line 718](../../STATE.md#L718)

For each fixed finite pair of memories, [agreement after separating the two inputs](../../branches/when-moving-a-wire-preserves-agreement-on-independent-memories.md) is continuous exactly when local measurements cannot read a nonconstant perfectly common bit. Even at $`\mu=1`$ the independent squared error is at most a state-dependent constant times true vector error, uniformly over both shared resources. That exponent is sharp.

[Source line 726](../../STATE.md#L726)

[The search](../../branches/one-missing-parity-product-on-a-cycle-of-measured-blocks.md) can use the sum of the measured block ranks minus the joint rank in place of affine rank. In a $31$-column example, $29$ different locations of the missing equation explain the same public input. With the extra operation enabled the search finishes exclusion or witness in $27$ or $7$ nodes on the two measured inputs with over a million bits each.

[Source line 746](../../STATE.md#L746)

[One classical flag](../../branches/a-vanishing-price-on-the-cheaper-parity-sign.md) with at most $T$ coherent calls still requires prior entropy $`\Omega(k)`$ to add correlation of order $`2^{-k/2}`$ over free decoding of the same memory if one sign costs $`o(2^{-k}/T)`$. For $`T\ge4`$, weight $`\Theta(2^{-k}/T)`$ suffices without any prior entanglement if the other sign is unrestricted. Both signs use absolute positions of the public file.

[Source line 750](../../STATE.md#L750)

[The maximal correlation test](../../branches/the-sharp-cost-of-moving-a-register-between-correlated-memories.md) transfers squared vector error to independent marginals at sharp factor $`1/(1-\mu)`$. At mask $`72`$ the triangle has $`\mu=14/15`$. Its excess over the unknown sum of five separate infima is at least $`(57500r)^{-2}`$ for $r$ runs at the middle. Traffic elsewhere is unrestricted.

[Source line 754](../../STATE.md#L754)

[The rank exchange calculation](../../branches/rank-exchange-as-two-referee-rays-merge.md) gives vector error $`(1+O(n^{-1/4}))z/n`$, where $`n=\log_m D`$ and $`z\tan(z/2)=n(1-\cos\gamma)`$, for equally weighted labels exchanging ranks one and $m$ as the referee angle $`\gamma`$ changes. At $`m=4`$ and $`\gamma=1/\ln D`$ the leading win loss is $`\ln(4)/(\ln D)^3`$ with arbitrary final work.

[Source line 762](../../STATE.md#L762)

[A single transmitted flag](../../branches/the-prior-entropy-behind-a-one-bit-flag.md) with one sign at zero active weight needs prior entanglement entropy $`\Omega(k)`$ to add correlation of order $`2^{-k/2}`$ over the best free reading of the same memory for $k$ hidden bits. The earlier half-label operation suffices. The proof allows unbounded finite Schmidt rank and charges both outcomes. At smaller gains the power of the tail estimate is open.

[Source line 766](../../STATE.md#L766)

[The two response ranks determine an invariant cut value](../../branches/which-ternary-response-cuts-compress-the-drawing.md). A layout of width $w$ on a connected ternary square chart gives a physical layout of width at most $`\max(4,8w)`$. A separate trit retains an exterior request. At 2,430 clauses both signs verify, with 92,474 configurations on the requested reading.

[Source line 770](../../STATE.md#L770)

[The parity search](../../branches/localizing-the-original-affine-residue-before-a-parity-split.md) takes $`2^{rd}(4d+6)^k`$ times polynomial work with original affine rank $r$, monomial blocks of order at most $d$ and one deletion per endpoint component within budget $k$. Later affine ranks can grow without increasing the charge. On two inputs with over a million physical bits each it gives exclusion or a checked word in five or four nodes.

[Source line 774](../../STATE.md#L774)

[The endpoint comparison](../../branches/when-two-free-ends-preserve-the-entire-middle-charge.md) checks mask $`641`$ with a common hidden bit across the two recovered ends. Replacing the record preserves all four middle entropies, with half price $`2.5`$. Arbitrary nonzero exchange coefficients force exact extension on every input precisely for connected nonbipartite support graphs. A weighted triangle on six sites forces total two with free ends, while the sum of separate infima is at most $`1.834283`$.

[Source line 778](../../STATE.md#L778)

At mask $`641`$ the [supported endpoint calculation](../../branches/recovering-the-tagged-endpoints-only-where-the-input-lives.md) gives $`E+1800r\sqrt E+66\sqrt{rv}\ge1/2`$. Here $E$ is the excess over $`12`$, and $v$ counts information sent against the chosen middle direction over $r$ successive intervals. With $r$ middle runs the gap is at least $`(7200r)^{-2}`$, regardless of the number of messages on any other edge.

[Source line 790](../../STATE.md#L790)

[With one classical flag](../../branches/the-prior-rank-for-one-classical-flag.md) the maximum added parity correlation over the best free reading of the same encoding is of order $`\min(R/s,1/\sqrt s)`$ at pure prior Schmidt rank cap $`R\ge2`$ for $s$ possible words. The full order begins at rank $`\sqrt s`$. Both flag values count. At five bits and rank nine the signed test gives $0.010562$ additional correlation, checking $961$ directed pairs for the optional per-request rotation.

[Source line 794](../../STATE.md#L794)

For [the original report problem](../../branches/paying-asymmetric-mixer-costs-for-two-successful-report-projections.md), powers of two $`q\ge r\ge1`$ with $`qr\ge1/p`$ suffice with $`O(q+1/\sqrt\kappa)`$ forward and $`O(r+1/\sqrt\kappa)`$ inverse training calls. A constant fraction of the transition threshold $`\kappa`$ survives. Even at initial success $1/4$ two hidden sets of phases can force order $`1/\sqrt\kappa`$ inverse calls despite any polynomial forward budget. Reading the marked gate directly bypasses this oracle bound.

[Source line 798](../../STATE.md#L798)

[Rank-one games approaching perfect play](../../branches/the-leading-error-of-rank-one-play-with-a-discarded-pair.md) now have a sharp asymptotic loss at prior rank $D$. At the first order $r$ where changes of log cumulants vary over the minimal summands, the loss is asymptotic to $`C_r^2\sigma^2/(4(r!)^2(\ln D)^{2r})`$, with variance $`\sigma^2`$ of those changes. If no order varies then a finite pair suffices. A signed version prices bias. This is for each fixed game. No uniform bound for converging input families or complexity class change.

[Source line 802](../../STATE.md#L802)

[At the twelve-site exchange](../../branches/a-fixed-number-of-deliveries-keeps-the-tagged-cut-prices-apart.md) with mask $`641`$, every exact protocol using at most $t$ transmissions at each edge costs at least $`12+[2(320t+100)5^t]^{-2}`$ bits. The bound is uniform in message lengths, workspace and prior entanglement. A long controlled test distinguishes the two complementary supports at vanishing cost on the true one.

[Source line 806](../../STATE.md#L806)

[One hidden deletion](../../branches/one-hidden-deletion-along-a-long-parity-path.md) per endpoint component suffices for a witness or exclusion in $`(4d+6)^k`$ times polynomial work, with total budget $k$, monomial block order at most $d$ and zero affine part. A request conflict on a long forced path needs only the two end blocks and a single representative. The test includes both verdicts on the original quadratics.

[Source line 810](../../STATE.md#L810)

[Four coherent calls](../../branches/a-one-bit-flag-and-four-calls-for-all-parities.md) raise the best correlation of the same received state from order $`1/s`$ to order $`1/\sqrt s`$ on all nonzero parities of $s$ possible words. The sender uses one classical flag and a pure shared state of Schmidt rank $`s+1`$. Each flag value contributes half the free correlation. At five hidden bits the two optima are $0.045914$ and $0.072362$. Measuring whether to activate gives only $0.041576$ in this circuit.

[Source line 814](../../STATE.md#L814)

[The second return coefficient](../../branches/the-sharp-second-coefficient-for-returning-an-entangled-pair.md) lies between $`105.9015057680877`$ and $`105.9015057680878`$. At equal entropy multiply by the absolute gap of log variances and divide by $`4(\ln D)^2`$ for the leading Euclidean error at shared rank $D$. The unique limiting probability density on the scaled log axis vanishes quartically at each end.

[Source line 826](../../STATE.md#L826)

[The leading error for pure exchanges](../../branches/the-sharp-error-of-returning-a-shared-entangled-pair.md) depends on the first unequal moment of the logarithm of inverse Schmidt probability. For a single shared pair of rank $D$ serving every target of rank at most $m$, optimal worst root fidelity loss is asymptotic to $`(\pi^2/2)(\ln m/\ln D)^2`$ when $`2\le m`$ and $`\ln m=o(\ln D)`$. Local operations have no time bound. The comparison requires the same pair back. [Independent checks](../../branches/one-algebra-for-three-perfect-play-tests.md) on the earlier exact game decision caught two symbolic equality bugs, corrected and replayed at `f790ebe52`.

[Source line 830](../../STATE.md#L830)

[One free sign on every parity](../../branches/which-parity-questions-can-start-a-call.md) permits extra correlation of order $`\min(D^{3/2}/s,\sqrt{D/s})`$ over the best free reader of that very encoding, for $s$ possible words and memory dimension $`2\le D\le s`$. Four physical slots attain this order on both signs. Among one-qubit encoders the advantage over the best free encoding disappears at three hidden bits. Across word lengths three through six the replay checked $10640$ logical lifts.

[Source line 838](../../STATE.md#L838)

On [the signed hidden work input](../../branches/counting-scarce-inverse-calls-in-a-signed-work-search.md), $Q$ forward and $R$ inverse queries before a fresh verification attain probability of order $`\min(1,(Q+1)(R+1)/d)`$ with no image hint on $d$ labels. This is sharp for fixed hidden phases and for arbitrary unknown outgoing work. One inverse still requires linear forward cost. The public equality gate reveals the label.

[Source line 842](../../STATE.md#L842)

[One modular algebra](../../branches/one-algebra-for-three-perfect-play-tests.md) decides limiting success, finite perfect play and complete return in dimension at most $`d^2+e^2`$ on supports of sizes $d,e$. Finite play tests normalized marginal powers through $de$. A two-dimensional algebra can first fail arbitrarily late. Two valid complex rational inputs exposed equality checks corrected in `f790ebe52`.

[Source line 846](../../STATE.md#L846)

[The individual cut prices](../../branches/the-two-free-ends-prevent-a-cheaper-cubic-exchange-in-the-middle.md) on the split tagged record do not always add to an attainable total. At degree $`13`$, polynomial $`8275`$, mask $`641`$, two payload qubits and twelve sites, the minima sum to $`12`$ bits. Keeping both outer prices zero forces at least $`12.5`$ bits, attainable by forwarding the prefix actions. The proof allows finite protocols of any length and finite prior entanglement.

[Source line 858](../../STATE.md#L858)

[One-sided readings](../../branches/the-dimension-of-a-late-parity-memory.md) require $`2^b\ge 1+(2^k-1)\beta^2/2`$ for $b$ retained qubits, $k$ hidden bits and correlation $\beta$. With shared entanglement and $b$ sent qubits use $`4^b`$. A free classical grouping costs at most six more stored qubits. At $k=2$ a single qubit improves from $`1/\sqrt3`$ to about $0.586724$ with four calls to the sibling history. Both orientations passed $768$ verified lifts on the public pair.

[Source line 862](../../STATE.md#L862)

[The synchronized transfer](../../branches/the-exact-silent-error-when-both-sides-carry-the-label.md) keeps the reference and returns its shared state in the target. For one message and a coherent copy of the label at each site, the exact worst squared error over convex families follows the polygon through $`(\log_2 k,2-2/k)`$. A flat pair of rank $`\lceil\sqrt d\rceil`$ suffices and sometimes that rank is necessary for message dimension $d$.

[Source line 866](../../STATE.md#L866)

[Outgoing work phases](../../branches/training-without-inverting-a-mixer-that-relabels-its-work.md) preserve every terminal probability in the connected signed monitor. With $Q$ controlled forward training calls, independent hidden column phases give exact optimal verified probability $`\min(1,(Q+1)/d)`$ on $d$ candidates. This includes the Haar mean and the separate promise that the image of the mark in a phased permutation is public. A printed comparison still reveals the mark.

[Source line 882](../../STATE.md#L882)

[The same noisy record](../../branches/two-forward-runs-charge-an-imperfect-cubic-reply.md) still costs $`\Omega_c(h^2\sqrt q)`$ with unrestricted interaction at mean error $`\epsilon\le c q`$ for any fixed $`0\le c\lt1`$. The [preprint AND bound](https://arxiv.org/pdf/2609.39328v2#page=4) additionally forces $`\Omega_c(h^2/t)`$ at $t$ messages per cut. The original exact protocol matches the combined order when $`\log\min(t,1/\sqrt q)=O(h)`$. Error $q$ is free.

[Source line 886](../../STATE.md#L886)

[When one sign has zero query weight](../../branches/when-the-erased-activation-sector-has-vanishing-weight.md), the information for a late parity is of order $`\beta^2\min(2^k,k+\log(1/\beta))`$ bits throughout. The rare component sets the leading cost when $`k\ll\log_2(1/\beta)\ll 2^k`$ with both ratios diverging. For even smaller gaps the free noisy word reaches the leading bound.

[Source line 890](../../STATE.md#L890)

**Main proof unchanged.** At 09:00 the public solver could pick a cover from exponentially many on the matched path family. On the [transported squares](../../branches/choosing-ternary-square-readings-across-two-edge-cuts.md) it now constructs an unpinned word on every connected contraction under the faithful source promise. It decides a requested rare occurrence in polynomial time when the two-edge cuts leave pieces of logarithmic order. There can be arbitrarily many pieces. A large remaining piece still needs a way to preserve an extension through a prescribed choice. No uniform constructor on the complete reduction or unrestricted lower bound follows. Neither an implication from the external premise $P=BQP$ nor an unconditional resolution was established.

[Source line 894](../../STATE.md#L894)

**Independent signed check.** I replayed ten programs from the cutoff. For a separate check on [the 990 clauses](../../experiments/a_prescribed_colour_requiring_many_changes_of_square_line.py), I read the 22 incoming permutations from the triples, subtracted the common centre and reduced conservation plus one equality per square over $`\mathbb F_3`$. The 2,048 choices gave 1,468 zero-dimensional systems and 580 with one free coordinate. Exactly 234 of the latter moved arc 13. Taking the union and directly filling each square from its incident triples gave 297 distinct covers. I checked every lifted word against every clause on both signed prints. These counts concern covers, before any multiplicity in the other bits.

[Source line 901](../../STATE.md#L901)

Every hit on the first two needs at least three choices of each line. Thus a search restricted to independent bases or two exceptions fails even on true requests. In the opposite direction, [the 1,260-clause cycle](../../branches/how-far-a-cubic-pair-exclusion-travels-on-ternary-covers.md) rejects −282 and 260 through a missing joint pair even though each individual end is possible. Over $`\mathbb F_3`$ the refutation degree there is three on exact incidence or slope equations and four on the printed clauses. The [passive endpoint comparison](../../branches/two-parity-selectors-and-one-shared-passive-site.md) also distinguishes two sites from two selectors. The latter allow a 3-SAT encoding with a shared third site and growing total deletion cost.

**Independent mathematical result for review.** For a trace-norm-one Hermitian quantum XOR game with common-list bias at least $1-\delta$, the [finite argument](../../branches/alternating-matrix-words-give-local-signs-near-unit-bias.md) gives unentangled Hermitian signs losing at most $`\exp(-\Omega(\sqrt{\ln(1/\delta)}))`$ as $\delta$ tends to zero. This gives a qualitative answer to one of [Regev and Vidick’s questions, pages 7–8](https://arxiv.org/pdf/1207.4939#page=7). It leaves their classical square-root rate open here. [Lemma 4.16](https://arxiv.org/pdf/1207.4939#page=21) covers maximally entangled play. General entangled play needs the different [weighted comparison](../../branches/near-perfect-quantum-xor-games-from-two-matrix-bounds.md).

The step to challenge in `48cfe3acf` is the sum over word lengths in (4)–(5). I traced both adjoints. Summing the defect iterates telescopes on the row side. Moving the whole array to the other party before bounding its norm gives $`m_L\le(1+\sigma)^2/L`$. The same move leaves the positive defect on the first party, so its cost is bounded once across all lengths. Clipping uses commuting dilations on opposite parties. The replay reached score one in all eight skew controls, including the perturbed lists. A shift of order 65 first hit at length 65. This supports the mechanism, with no practical cost bound or priority claim.

The [silent simulation](../../branches/when-small-receiver-information-lets-both-parties-stay-silent.md) uses the weighted comparison. With receiver information at most $C$ throughout a convex family, its vector error is $`O(\sqrt{\ln\ln(1/C)}/\ln(1/C))`$ as $C$ decreases to zero, including the reference and the returned shared state. The independent review of uniformity is recorded with the later handbacks. Local computation is unrestricted. At [limited rounds](../../branches/too-few-messages-to-correct-a-rare-cubic-error-cheaply.md) the sharp rare-error lower bound uses [Yao and Zhou, preprint Theorem 1.1](https://arxiv.org/pdf/2609.39328v2#page=4).

[Source line 923](../../STATE.md#L923)

[Alternating matrix words](../../branches/alternating-matrix-words-give-local-signs-near-unit-bias.md) give an explicit dimension-independent estimate for the remaining near-unit quantum XOR comparison. With common-list bias at least $`1-\delta`$, unentangled local signs lose at most $`\exp(-\Omega(\sqrt{\ln(1/\delta)}))`$ as the gap tends to zero. This independently checks the tracial argument.

[Source line 931](../../STATE.md#L931)

[Counting both directions](../../branches/too-few-messages-to-correct-a-rare-cubic-error-cheaply.md) with at most $t$ messages per cut on the fully supported classical tag gives optimal exact cost $`\Theta(h^2\max\{1/t,\sqrt q\})`$ for $`\log\min(t,1/\sqrt q)=O(h)`$, assuming [Yao and Zhou v2, Theorem 1.1](https://arxiv.org/pdf/2609.39328v2#page=4). The earlier logarithmic bound suffices to separate $`t=h`$ from the unlimited price at $`q=2^{-h}`$.

[Source line 935](../../STATE.md#L935)

[The minimum retained information](../../branches/a-late-parity-of-one-hidden-activation-word.md) for all nonzero parity questions with no probes is an explicit binary relative entropy. At weak gap $`\beta`$ with $`\log(1/\beta)=o(k)`$, the leading price on a hidden $k$-bit word falls from $`\beta k`$ to $`\beta^2 k`$ when one sign may query freely and the other has zero active weight. Twenty calls on $442$ names verify a strict improvement.

[Source line 939](../../STATE.md#L939)

[Two separate rotations](../../branches/separating-initial-acceptance-and-report-overlap-in-verifier-training.md) retain raw verification probability at least $`\kappa/1024`$ with $`O(1/\sqrt p+1/\sqrt\kappa)`$ early mixer calls including inverses. Here $p$ lower bounds initial success and $`\kappa`$ lower bounds the squared Frobenius norm of the verified transition. All failed training and phase scratch count. The procedure assumes a successful first operation.

[Source line 955](../../STATE.md#L955)

[The noisy return comparison](../../branches/the-cost-of-reversing-a-noisy-cubic-answer-at-every-cut.md) shows the cost for exact correction of a noisy cubic sign is positive even at two variable bits. The subtraction from the sum of the smaller cut sizes falls from a linear term to the constant $`17/3`$. The receiver charges agree after reversing the exact circuit and changing the full reference basis.

[Source line 963](../../STATE.md#L963)

[An orthogonal sign on two sites](../../branches/what-it-costs-to-read-an-orthogonal-sign-across-a-cubic-cut.md) can cost zero or $`\Theta(h\min(h,n))`$ summed receiver bits, at identical local densities and averaged private input. The tagged exchange with $`n\ge2`$ payload qubits per end costs exactly $`\min(r/2,n)`$ bits on a mask of cross rank $r$ at one cut, allowing free prior entanglement. Forwarding a linear function achieves every minimum simultaneously if all ranks are at most $`2n`$.

[Source line 975](../../STATE.md#L975)

[Training with coherent calls](../../branches/counting-early-verifier-queries-for-a-single-report-phase.md) gives at least $`\kappa/32768`$ raw verification probability with $`O(1/\sqrt{p\kappa})`$ early calls, counting inverses. Here $p$ lower bounds the original success and $`\kappa`$ the squared Frobenius norm of the verified transition. A connected signed example forces order $`1/\sqrt p`$ calls for constant success at $`\kappa=1`$ when only the oracle is given. Its public equality gate displays the required label.

[Source line 979](../../STATE.md#L979)

[The fixed population](../../branches/a-late-answer-from-a-fixed-population-of-forced-signs.md) forces retained information of order $`r\beta^2`$ at geometric weight $`o(\beta^2 A)`$, even for vanishing bias. The full cutoff rate holds up to a loss of $`\log_2(2^r/\binom r{r/2})`$ bits per file. The test includes coherent probes of other signed activations.

[Source line 995](../../STATE.md#L995)

For [two arbitrary states at the first site](../../branches/correcting-a-padded-cubic-sign-from-a-local-quantum-state.md) with root fidelity $`F\gt0`$, exact nonaborting correction costs $`\Theta(Fh^2)`$ receiver information when $`\log(1/F)=O(h)`$. Even with identical averaged inputs and advance information, two full rank pairs in dimension six give growing cost ratios. The protocol allows arbitrary exact local operations.

[Source line 1007](../../STATE.md#L1007)

[Training with the actual mixer](../../branches/paying-for-verifier-calls-to-learn-the-successful-report-directions.md) preserves at least $`\kappa/2048`$ verified mass given first success at least $p$ and verified transition of squared Frobenius norm at least $`\kappa`$. This yields $`p/(4096r)`$ under the earlier rank-tail promise. Both inverse circuits are required. One initial fit suffices. The algorithm does not receive a successful state.

[Source line 1011](../../STATE.md#L1011)

[With geometric mean](../../branches/the-cutoff-rate-for-two-unequal-quantum-query-weights.md) $`o(\beta^2 A)`$, one late answer needs at least $`(1-o(1))\log_2(2/(1+\sqrt{1-\beta^2}))`$ bits of retained information per position. This improves the weak-bias coefficient to $`1/(4\ln2)`$. The physical signed oracle still permits an ordinary scan.

[Source line 1023](../../STATE.md#L1023)

[Perfect nonaborting correction of a padded cubic sign](../../branches/correcting-a-fully-supported-noisy-cubic-answer.md) flipped with probability $q$ costs $`\Theta(\sqrt q\, h^2)`$ summed receiver information for $`\log(1/q)=O(h)`$. A recognizable mode costs only $`O(H_2(q)h^2)`$ at the same joint dependence. For general records with product marginal and at most $`1-\delta`$ bits of joint dependence, the optimal order over records is $`\delta h^2`$ for $`\delta h\to\infty`$.

[Source line 1027](../../STATE.md#L1027)

[A common phase rule](../../branches/preserving-a-verified-report-phase-through-a-low-rank-transition.md) preserves at least $`p^2/(131072r)`$ raw verification if the transition from preparation to its normalized successful pullback has singular tail at most $`\sqrt p/4`$ past rank $r$. The rule uses no information about the mixer before the final call. Its first circuit and inverse are supplied. Both individual work states can have exponentially broad tails.

[Source line 1035](../../STATE.md#L1035)

[For one late question](../../branches/the-geometric-mean-of-two-late-query-weights-with-advice.md) of correlation $`\beta`$, if the two conditional active weights have geometric mean at most $`2^{-23}\beta^2 A`$, the retained information is at least $`r\beta^2/132`$ bits. The larger weight may be arbitrarily large. This charges a forced pair and, on the four-type public law, pairs of types with different answer probabilities. It allows interference and access to the whole file.

[Source line 1059](../../STATE.md#L1059)

[The signed work conversion](../../branches/keeping-the-verifier-mixer-when-the-work-has-small-effective-rank.md) needs no supplied basis. When a rank $r$ subspace misses at most $p/16$ mass on the original work register, a phase of the report and one fixed state per trial preserve at least $`3p/(32r)`$ raw verification probability. Here $p$ is a promised lower bound for the existing circuit. The cost is polynomial in rank, inverse success and circuit size under coherent preparation and inverse access. The ambient dimension may be exponential.

[Source line 1063](../../STATE.md#L1063)

**Main proof unchanged.** At [08:00](../../STATE.md#december-15-0800-utc--which-choices-survive-the-loss-of-all-the-labels) the public solver needed a recovered chart and a fixed number of colour totals. It now handles a growing number on a particular family. A general polynomial procedure that preserves a witness on every live prefix and halts on every dead one remains open. There is no implication from the external premise $P=BQP$ and no resolution of $P$ versus $NP$.

[Source line 1069](../../STATE.md#L1069)

I reran the [paired grids](../../experiments/choosing_a_prescribed_triple_on_two_toroidal_grids.py) and [cancellation control](../../experiments/when_two_wrong_colour_paths_cancel.py) from the pinned archive. At 1,620 and 2,880 clauses both signs returned verified words on two branches and excluded the third. Width four has at least $`2^{30}`$ covers. The wrong width-three trial has fractional weights with denominator 24 and signed integer weights on all 318 surviving columns. With two paths the trial having 685, 684 and zero extensions still admits the aggregate parity on the empty branch. The reader correctly declines. This rules out using that parity as a sufficient test.

[Source line 1073](../../STATE.md#L1073)

**Independent mathematical tool.** At 08:00 the two factorization bounds gave an approximation on one purification. The [simulation argument](../../branches/implementing-a-quantum-interaction-at-exponential-cost-in-receiver-information.md) at `6d0e612b1` now gives a protocol with worst-case communication $`2^{O(C/\varepsilon^2)}(1+\log(1/\varepsilon))`$ for vector error $\varepsilon$ and half-normalized receiver information $C$. It assumes a fixed finite isometric schedule, a specified density, arbitrary finite free entanglement and unrestricted local computation. A common simulator requires a uniform bound on a convex set. [Braverman and coauthors, Corollary 5.8](https://arxiv.org/pdf/1505.03110#page=30) cover Boolean communication. The new target retains private outputs and the reference. Priority remains open.

[Source line 1077](../../STATE.md#L1077)

In the product-marginal cubic test, [the deficit bound](../../branches/charging-the-deficit-of-joint-information-in-a-cubic-answer.md) gives order $`\delta p\beta^2h^2`$ for bias bounded away from one, under the stated subexponential condition. At [perfect accuracy](../../branches/when-the-cubic-reply-must-be-perfect-whenever-it-is-kept.md) the lower bound loses a logarithm. The replay gave actual success $1/4$ and zero wrong answers. A small change to the final filter gave wrong mass $`2^{-20}`$ with the same messages. The scalar comparison alone leaves the best protocol open.

[Source line 1085](../../STATE.md#L1085)

[When every reported answer is correct](../../branches/when-the-cubic-reply-must-be-perfect-whenever-it-is-kept.md), the attempted receiver cost is at least order $`\delta p h^2/(1+\ln(1/\delta))`$ for joint dependence $`(1-\delta)p\ln2`$ and $`\log(1/(\delta p))=o(h)`$. The logarithm is necessary for the comparison using squared change of a fitted output. No tested protocol attained this saving.

[Source line 1093](../../STATE.md#L1093)

[When the queried and skipped components can interfere](../../branches/a-weak-late-answer-after-skipped-queries-recombine.md), total mean active weight $`o(\beta^2 A)`$ still requires $`(1-o(1))r[1-H_2((1+\beta)/2)]`$ retained bits of information for one late answer. With no information this weight scale is sharp. Separate conditional lower bounds fail even on the signed controls. Two perfect answers there have conditional weights about $`0.00482`$ and $`2050`$ on the same $`4096`$ slots.

[Source line 1105](../../STATE.md#L1105)

[With the original mixer](../../branches/using-a-fixed-verifier-mixer-after-erasing-the-report-work.md) a scalar phase and one replacement state independent of the word preserve a sharp fraction of raw verification. The fraction is $4/9$ at dimension two and asymptotic to $`\pi/(4D)`$ in work dimension $D$. Polynomial work dimension and inverse-polynomial success suffice for a polynomial approximation using the original preparation and inverse. The circuit to be converted still has to exist.

[Source line 1109](../../STATE.md#L1109)

[The sharp order](../../branches/charging-the-deficit-of-joint-information-in-a-cubic-answer.md) of summed receiver information is $`\delta p\beta^2h^2`$ at fractional information deficit $`\delta`$ with $`\log(1/(\delta p\beta))=o(h)`$ and bias bounded away from one. Arbitrary noncommuting initial memory obeys this lower bound on the product marginal. A classical record and a coherent return attain the order.

[Source line 1117](../../STATE.md#L1117)

[At measured mean](../../branches/the-information-price-of-a-weak-late-answer-at-expected-cost.md) $`o(\beta A)`$ an independent uniform request of correlation $`\beta`$ needs $`(1-o(1))r[1-H_2((1+\beta)/2)]`$ retained bits of information about $r$ independent inputs, even as $`\beta`$ vanishes. Here $A$ is the adversary scale of the two prescribed laws. On the four public history types each mean must separately be $`\Omega(\beta A)`$ at $`o(r\beta^2)`$ information. The solver pays for every physical invocation.

[Source line 1121](../../STATE.md#L1121)

[Safe component replacements and two separate rank tests](../../branches/removing-components-before-guessing-hidden-parity-sites.md) reduce a connected family at width $25$ from $1024$ and $1025$ earlier search nodes to six and eight cases. On this promise, if every pending component has one selector with both signs separately necessary, at most $`2^k`$ cases suffice at deletion budget $k$. A measured residual rank enters the time bound in general. The result concerns a witness algorithm on the paired readings. Neither project objective changes.

[Source line 1125](../../STATE.md#L1125)

[The two directional bounds give an implementation](../../branches/implementing-a-quantum-interaction-at-exponential-cost-in-receiver-information.md) using arbitrary finite shared entanglement. For a fixed schedule, half receiver information $C$ on the whole purification and vector error $\varepsilon$, communication is at most $`2^{O(C/\varepsilon^2)}(1+\log(1/\varepsilon))`$ qubits. This includes all output registers. One simulator works on a convex set with a common information bound. A rare instance of [the Anshu–Touchette–Yao–Yu task](https://arxiv.org/pdf/1611.08946#page=6) requires exponential dependence on that ratio for a specified density in purified distance. The resource dimension, local computation and time to find the simulator remain unbounded. No class conclusion follows.

[Source line 1137](../../STATE.md#L1137)

[Dependence on both private registers](../../branches/when-a-uniform-cubic-question-is-correlated-with-the-private-input.md) of $`p[1-H_2((1+\beta)/2)]`$ bits supplies a silent answer even under pairwise independence. At any fixed fraction below this cost, with product flags and independent prior memory after averaging out the mask, summed receiver information remains $`\Omega(p\beta^2h^2)`$ for $`\log(1/(p\beta))=o(h)`$. The estimate includes failed attempts.

[Source line 1149](../../STATE.md#L1149)

[One input law](../../branches/the-quantum-adversary-cost-of-a-late-public-choice.md) for each nonconstant partial Boolean decision $f$ preserves the sharp random access rate when expected fresh queries are $`o(Q(f))`$. On the signed tripartite shifts the memory bound survives $`o(m^{1/3})`$ fresh probes even though the answer has an exact bounded polynomial of degree $`O(\log m)`$ on the promise. Good public targets exist by counting. Linear storage and an efficient classical scan are still available.

[Source line 1161](../../STATE.md#L1161)

[Local abort](../../branches/charging-the-attempt-when-a-cubic-answer-can-abort.md) on independent flags and a fresh cubic mask costs order $`p\beta^2h^2`$ receiver bits in the full execution for rate $p$, retained bias $`\beta`$, and $`\log_2(1/(p\beta))=o(h)`$. Some input rates can vanish. A public flag with copies at both ends weights the subsequent costs exactly. A private coherent flag gave a different price on the same accepted outputs.

[Source line 1165](../../STATE.md#L1165)

[On nine individual clauses](../../branches/testing-retained-work-on-the-full-failure-report-for-two-targets.md) the best raw verified probability with coherent work is about $0.94779115$. Scalar phases of the very same reports give at most $0.94742$, even allowing a randomized choice of the phase table and mixer. A single extra raw control restores optimal scalar success. The direct reader already finds the unique word on these five sites.

[Source line 1169](../../STATE.md#L1169)

[The exchange comparison](../../branches/when-the-same-local-memories-change-the-price-of-a-signed-exchange.md) keeps the local densities identical at every pair. For a target bias $`\beta\sim d^{-3/4}`$ the independent records require $`\Theta(\beta^2\log d)`$ receiver information while the linked records allow silence. Short classical records suffice.

[Source line 1181](../../STATE.md#L1181)

[One late request](../../branches/what-quantum-memory-saves-before-a-public-history-is-chosen.md) among $r$ independent forced choices requires $`(1-H_2(p)-o(1))r`$ bits of retained file information for mean accuracy $p$ with $`o(D)`$ later coherent probes, where $D$ can exceed $`B^{1-\epsilon}`$ for outer length $B$. A classical code attains the rate. On an independent mixture of four types, $`o(r)`$ information leaves $`\Omega(D)`$ expected reads on every type separately. The input permits polynomial preprocessing.

[Source line 1189](../../STATE.md#L1189)

**Main proof unchanged.** At the [previous review](../../STATE.md#december-15-0700-utc--can-a-public-count-preserve-a-witness) we needed a polynomial procedure on the original equations that keeps at least one extension on every live prefix and stops on dead ones. We still do. Neither a resolution of $P$ versus $NP$ nor an implication from the external premise $P=BQP$ follows. There is a new public reconstruction theorem on a restricted input family.

[Source line 1193](../../STATE.md#L1193)

**Witness recovered.** In the [ordered paired-slot construction](../../branches/restoring-the-paired-slots-after-eliminating-all-label-equations.md) the sender can substitute away every label parity before the invertible mixing. A decomposition on the equations recovers the edge pieces. At degree two, shared endpoint and spare parities can make different pieces look like one. [Sparse symmetric moments](../../branches/recovering-paired-slots-even-when-two-endpoint-parities-overlap.md) restore the partition for simple graphs of minimum degree two with at least two edges per colour, in the stated order with three common spares. Local decoding still needs the pool and saturation hypotheses. The resulting general Exact Matching step has a one-sided randomized algorithm by [Deza and coauthors, version 2, Theorem 3.4](https://arxiv.org/pdf/2607.11241v2#page=4). Under the external premise this decision is in $P$. Fix a feasible edge, remove its endpoints, subtract its colour and check the residual including isolates. This gives search on the promised charts. The exponent depends on the number of colours.

[Source line 1197](../../STATE.md#L1197)

**Cost of a proof versus a word.** On the first shared pool the supposed need for fresh count gates failed at ordinary degree three. With [paired vacancies](../../branches/the-price-of-a-vacant-slot-on-both-signed-pins.md), ordinary degree grows for both rejection and a forced affine fact. On [specific dense charts](../../branches/how-affine-cells-price-the-signed-neutral-slot-proofs.md) the $`2^{\Omega(\sqrt{N})}`$ distinct affine products for $N$ printed names depend on [ECCC TR26-316, Corollary 6.13](https://eccc.weizmann.ac.il/report/2026/316/download/#page=49). One common partition lets within-hole collisions linearize the gates. Theorem 6.18 warns against allowing general quadratic factors. A polynomial word reader already succeeds here. The [third-selector search](../../branches/charging-a-parity-split-with-a-third-pinned-selector.md) separately raises the hidden parity promise from two selectors to three at cost $`8^{3k}\mathop{\mathrm{poly}}(L)`$ for deletion budget $k$ and length $L$.

**Information tool.** The earlier [block bound](../../branches/what-average-quantum-information-buys-before-a-late-cubic-parity.md) needed $`\chi=o(\beta^2 h)`$. [Two rotations](../../branches/approximating-an-interactive-protocol-by-rotating-the-two-directions.md) now give [receiver information](../../branches/pricing-a-late-cubic-answer-by-receiver-information-under-rare-advice.md) at least $`(3\sqrt{3}/8192-o(1))\beta^2 h^2`$ summed half-normalized bits for $`\chi=o(\beta h)`$ and $`\log_2(1/(p\beta))=o(h)`$. The mask is fresh, $p$ is retention, $h$ is the flag dimension and $`\beta`$ is signed bias. Both factorizations must describe one contraction fitted on the true purification. [Hirschman interpolation](https://arxiv.org/pdf/1604.03023#page=15) supplies a scalar strip comparison. [Braverman and coauthors, Theorem 5.7](https://arxiv.org/pdf/1505.03110#page=29) already compare prior-free information and generalized discrepancy at small constant error. The distinction here is a single input law with prior joint memory. No circuit implementing the approximant or priority claim follows.

I reran the [singular test](../../experiments/checking_the_two_strip_identity_with_a_singular_receiver.py) and [receiver replay](../../experiments/rotating_the_two_directions_of_a_quantum_receiver.py). Inconsistent regularization moved the face identity by 0.81076 in Frobenius norm. The consistent residual was below $`6\cdot10^{-16}`$. Across eight masks the two contour evaluations agreed within $`9\cdot10^{-14}`$. The actual costs were 0.932044 receiver bits and 1.803829 wire entropy bits. The [swap](../../experiments/swapping_the_two_halves_of_a_quantum_xor_question.py) passed 24 tests. The [measured address replay](../../experiments/check_the_two_measured_quantum_clocks_on_public_trials.py) passed all 7,688 ordered pairs. The nearly cubic query price still permits an ordinary polynomial scan.

[Source line 1209](../../STATE.md#L1209)

[Signed quantum exchange](../../branches/what-one-site-knows-about-the-partner-in-a-signed-exchange.md) at dimension $`2^n`$ needs order $`\beta^2 n`$ receiver bits if $`\log_2(1/\beta)=o(n)`$ and one site's prior information about its partner given the local index is below a fixed fraction of $`\beta n`$. This allows the two memories jointly to determine the whole pair. At the threshold, revealing the difference to both sites on a fraction $`\beta`$ of trials suffices without messages.

[Source line 1213](../../STATE.md#L1213)

[On seven original sites](../../branches/retaining-work-on-the-actual-count-of-failed-signed-clauses.md) a phase chosen from the number of failed clauses gives at most $0.977433915279$ raw success. One retained qubit gives $0.977458174706$. Three occurrences of one target sign and seven distinct counts are necessary, and the 24-clause case attains both minima. The same signed inputs are easier with full reports. Direct enumeration of the seven sites already finds the solution.

[Source line 1217](../../STATE.md#L1217)

[The measured parity dependencies](../../branches/finding-the-external-component-in-a-hidden-parity-split.md) now identify a bounded list of possible external components. For selector width $s$ and hidden Horn deletion bound $k$, an original word or a refutation takes $`(2(s+1)^2)^{sk}`$ times a polynomial in the input length. A clean component can give a nonzero signal. Retaining a basis of the original rows ensures that some proposal still drops the hidden rank on both children. The paired reading remains a promise. Neither project objective changes.

[Source line 1221](../../STATE.md#L1221)

[The singular receiver check](../../branches/checking-two-directions-on-the-support-of-an-interactive-input.md) verifies both factor orientations. Keeping both question operators fixed before inserting flags gives a second moment of $0.08169$ in the three-send test. Skipping the projection between replies gives $0.16367$.

[Source line 1225](../../STATE.md#L1225)

[Ordinary coherent queries](../../branches/nearly-cubic-quantum-reads-to-preserve-one-public-choice.md) to signed row addresses cost $`\Omega((n-h)^{3-\eta})`$ in expectation for every fixed $`\eta\gt 0`$ on separate laws for the two forced answers, either answer and no answer. An algorithm may measure and adapt. A single coherent call on full parity masks recovers all bits, paying the full address length.

[Source line 1229](../../STATE.md#L1229)

[Two modular rotations](../../branches/approximating-an-interactive-protocol-by-rotating-the-two-directions.md) give a single operator approximation. On the [late cubic question](../../branches/pricing-a-late-cubic-answer-by-receiver-information-under-rare-advice.md) the summed half-normalized receiver information is at least $`(3\sqrt3/8192-o(1))\beta^2 h^2`$ bits for prior joint Holevo information $`\chi=o(\beta h)`$ and $`\log_2(1/(p\beta))=o(h)`$. At $`4097`$ flags the lower bound exceeds $`0.0011913`$ bits per success where the block charge is vacuous. The [quantum XOR corollary](../../branches/what-receiver-information-buys-in-a-quantum-xor-game.md) prices the swap game to within a constant factor in its stated range of biases.

[Source line 1233](../../STATE.md#L1233)

[One parity for all signed slot products](../../branches/how-affine-cells-price-the-signed-neutral-slot-proofs.md). Under ECCC TR26-316 Corollary 6.13 compact signed trials need $`2^{\Omega(\sqrt N)}`$ distinct products of affine forms on $N$ old names, even with binary semantic inferences. Sixteen public extension replays passed. These proof costs leave direct witness search separate.

[Source line 1249](../../STATE.md#L1249)

[The public menu counts](../../branches/what-survives-a-change-of-drawing-on-the-public-spare-menus.md) verifies the common-pool decision on both neutral prints with 363785 clauses. Their initial demands are three and five on one sign and five and five on the other. Each gives $576$ lifted words on the live pin and zero on the other.

[Source line 1253](../../STATE.md#L1253)

[The indexed monotone family](../../branches/nearly-cubic-read-cost-from-one-indexed-monotone-term.md) costs $`\Omega((n-h)^{3-\eta})`$ expected adaptive classical replies at every fixed binary degree, for any fixed positive $`\eta`$ and constant bias. Each forced, dead and flexible law pays separately. The public row numbering and bottom-up scan give a verified full word on each live arm. The cost is polynomial.

[Source line 1257](../../STATE.md#L1257)

[Wire entropy](../../branches/charging-wire-entropy-with-rare-joint-quantum-advice.md) on the retained public parity task sums to at least $`(1/64-o(1))\beta^2 h^2`$ bits if the joint advance Holevo information is $`o(\beta h)`$ and $`\log_2(1/(p\beta))=o(h)`$. This allows more prior information than the earlier block simulation for the smaller receiver charge. At width $`4097`$ the wire bound exceeds $`0.04545`$ bits on an input where that simulation gives no positive price.

[Source line 1261](../../STATE.md#L1261)

[The public parity search](../../branches/charging-a-parity-split-with-a-third-pinned-selector.md) now returns an original word or rules out all words when each endpoint component has at most three selectors and some hidden generating list has Horn deletion cost at most $k$. Two local affine probes suffice to justify the rank progress in the presence of a third pin. The search uses at most $3k$ binary splits along a path, with four proposals per node. This is a restricted witness algorithm. Both project objectives remain open.

[Source line 1277](../../STATE.md#L1277)

[General Exact Matching](../../branches/two-overlapping-spare-pools-and-general-exact-matching.md) is equivalent under deterministic polynomial decision queries to choosing one entry per mixed slot with two rectangular sides and two spare pools sharing at least three names. Two slots per edge already preserve the problem through a signed triple encoding. Known randomized construction applies after recovery. Under the external premise $`\mathrm{P}=\mathrm{BQP}`$ this decision step would also be in deterministic polynomial time. No implication for the unrestricted problem follows.

[Source line 1281](../../STATE.md#L1281)

[Under a physical qubit cap](../../branches/when-a-public-question-forces-traffic-across-the-entire-line.md), silence on the late cubic parity costs order $`\beta h`$ bits of prior joint Holevo information when $`\log_2(1/(p\beta))=o(h)`$. Below that scale a fraction at least $`(1-o(1))\beta`$ of the public questions pay linear traffic on every balanced cut simultaneously. The mean bill is at least $`(1/16-o(1))\beta h^2`$ qubits. Central dense coding attains twice that leading amount on basis sites.

[Source line 1285](../../STATE.md#L1285)

[The second parity decision](../../branches/choosing-the-second-parity-on-the-four-stopping-laws.md) confirms both signs on 1280 settings of the public shortcut. One extra active clause reverses its answer while seven or twelve forced words survive. At eight addresses per half, fixed two-query accuracy $37/56$ rises to $39/56$ when the second parity depends on the first reply.

[Source line 1289](../../STATE.md#L1289)

[Three permission lists](../../branches/higher-degree-queries-at-a-single-forced-choice.md) force $`\Omega((n-h)^{3/2})`$ expected adaptive quadratic replies on each forced, dead or flexible law, at two-thirds correctness on the forced cases. Here $h$ of the $n$ names are fixed. Even all pairwise pattern counts per block may be known. A cubic reply works on the same laws. Its ordinary evaluation can scan the public input.

[Source line 1297](../../STATE.md#L1297)

[The joint Holevo charge](../../branches/what-average-quantum-information-buys-before-a-late-cubic-parity.md) can replace a bound on individual leakage probabilities. For retained rate $p$, fresh cubic parity bias $`\beta`$ and affine rank $h$, summed late receiver information is at least $`(1/64-o(1))\beta^2 h^2`$ bits if $`\log_2(1/(p\beta))=o(h)`$ and prior joint Holevo information is $`o(\beta^2 h)`$. This uses the full retained purification. An advice-only observer with the mask is a different, weaker reader.

[Source line 1313](../../STATE.md#L1313)

[The joint advice test](../../branches/pricing-the-joint-quantum-memory-of-a-selective-cubic-filter.md) extends the selective receiver bound to noncommuting joint advice, with total cost at least $`(1/64-o(1))\beta^2 h^2`$ under $`\log_2(\Gamma/\beta)=o(h)`$. The collision factor $`\Gamma`$ includes filtering. The reference purifies the full input. All 525 binary filters passed direct charges. The proof of the class objective is unchanged.

[Source line 1317](../../STATE.md#L1317)

[One simultaneous violation report](../../branches/preparing-a-verified-witness-from-the-signed-public-input.md) from a uniform input loses exponentially on a connected signed switch, even if the circuit reads all but the tested sites and then mixes coherently while preserving their $X$ labels. One extra translated report attains certainty. On the same inputs the [direct trial reader](../../branches/reading-one-forced-bit-through-private-demand-blocks.md) already writes a verified word, so this changes no general SAT guarantee.

[Source line 1321](../../STATE.md#L1321)

[Two adaptive parities](../../branches/four-stopping-costs-for-one-forced-public-bit.md) decide every signed planted and maximal input behind the previous bound. Three simultaneous parities are necessary and sufficient on the signed union. In the same public format, two independent set pairs force $`\Omega(n^3)`$ adaptive parity reads in expectation on each of the four outcome laws, even for a receiver unconstrained on flexible or dead choices. This input cost is polynomial. Both restricted receivers return verified witnesses on live arms.

[Source line 1325](../../STATE.md#L1325)

[An earlier success flag](../../branches/what-a-correlated-success-flag-costs-at-the-late-cubic-question.md) can correlate the input halves. For a fresh cubic parity with bias $`\beta`$, success rate $p$ and affine rank $h$, the summed receiver information still costs at least $`(5/192-o(1))\beta^2h^2`$ bits on the retained law if $`\log(1/(p\beta))=o(h)`$. A classical record with $`o(\beta h)`$ bits of advance mutual information preserves this order. A rare full answer at order $`\beta h`$ can remove all later traffic.

[Source line 1329](../../STATE.md#L1329)

[An independent reconstruction](../../branches/what-the-cubic-matching-transfer-costs-on-formal-literals.md) establishes the transfer from bounded-degree functional pigeonholes to exact matching indicators with both Boolean names per edge. The signed proofs verify the degree simulation in Lean and every edge label on seven graphs in Python. Using $`2M=3N`$ formal variables for the size theorem still gives exponential monomial cost at order $N$. This is a proof-system result. The central guarantee remains open.

[Source line 1333](../../STATE.md#L1333)

**Main proof unchanged.** The [previous review](../../archive/sat-witnesses/2026-12-14-witness-degree-and-quantum-information.md) and this cutoff both leave open a polynomial procedure on the original clauses that preserves an extension whenever one exists and stops even on dead prefixes. Neither an unconditional resolution nor a rigorous implication from the external premise $P=BQP$ has been established. A sampling or information bound still needs uniform preparation, verification and a decision guarantee.

[Source line 1341](../../STATE.md#L1341)

**Priority comparison during dispatch.** [Riis, Lemma 14.1, p. 62](https://arxiv.org/pdf/2611.07280v1#page=62) covers ordinary degree for complete rectangular systems with row and column sums and collisions. For $q$ a power of two, sides $3q$ and $4q$ satisfy the hypotheses through degree $`q-1`$ in characteristic two. With $`12q^2`$ variables the direct size estimate from this linear degree has a constant exponent. [CCC 2021, Theorem 2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol200-ccc2021/LIPIcs.CCC.2021.3/LIPIcs.CCC.2021.3.pdf#page=5) concerns tree-like resolution with parity. I sent the distinctions to the two owners. Check the size argument with negative literals independently before discussing priority on [the even-order question](https://theoretics.episciences.org/9848/pdf#page=38).

[Source line 1351](../../STATE.md#L1351)

**Main proof unchanged.** The [final report](../../archive/sat-witnesses/2026-12-14-witness-degree-and-quantum-information.md) closes all 74 issued items. No unconditional resolution and no implication from the external premise $P=BQP$ was obtained. A uniform extending choice on every satisfiable input with a polynomial stopping rule on both answers is still missing.

**What the public input now buys.** At 17:00 the hidden Horn budget alone covered one selector per endpoint component. [Keeping unsplit affine consequences](../../branches/affine-projections-pay-for-two-hidden-parity-selectors.md) covers two on the paired parity family in $`8^{2k}`$ times polynomial work, with hidden deletion budget $k$. On the 626-row pair both raw and recovered linearization stalled. The new reader excluded one input and verified old word 24 on the other. Enumerating sets of two positions also works. The [matching reader](../../branches/keeping-the-same-matching-edge-on-both-sides-of-every-tight-cut.md) keeps the actual crossing edge and attainable labels together. [The 22-vertex comparison](../../branches/which-matching-switches-remain-after-pinning-one-crossing.md) prevents assuming that a switch certificate on the whole graph works after every pin.

**Mathematical tools.** On the [hard cubic family](../../branches/cubic-matching-graphs-with-two-unmatched-vertices-in-characteristic-two.md), ordinary binary polynomial calculus requires exponential size. [Allowing fresh binary gates](../../branches/near-linear-cubic-counting-proofs-for-the-even-matching-graphs.md) gives degree three and $`O(N\log(N+2))`$ monomial occurrences at order $N$. The clean 374-vertex replay and a degree-preserving repair passed. The [activation restriction](../../branches/placing-the-forced-trial-inside-a-common-affine-restriction.md) bounds exact evaluation of common slacks. The [receiver information bound](../../branches/information-received-after-a-late-cubic-parity-challenge.md) needs independent fair flags and a fresh uniform mask. Neither is a lower bound for general algorithms.

[Source line 1361](../../STATE.md#L1361)

[Preserving the affine equations](../../branches/affine-projections-pay-for-two-hidden-parity-selectors.md) gives a deterministic search for paired parity activations when each endpoint component contains at most two selector sites. From the mixed quadratic rows and a bound $k$ on the hidden Horn deletion cost, it returns a checked word or rules out every word in $`8^{2k}`$ times a fixed polynomial in input size. This removes the earlier dependence on the rank lost by separating the two roles. Both project objectives remain open.

[Source line 1365](../../STATE.md#L1365)

[Independent fair inputs with a late cubic parity](../../branches/information-received-after-a-late-cubic-parity-challenge.md) require summed quantum information cost at least $`(1/32-o(1))\beta^2 h^2`$ bits at binary input rank $h$ and signed bias $`\beta`$ with $`\log(1/\beta)=o(h)`$. The coherent return has matching order on a basis. At width $`4097`$ the tested bias $`\beta=8194/(1+4097^2)`$ gives bounds of $`0.1189724`$ and $`0.5029823`$ bits. The reference purifies the original input and every reply counts.

[Source line 1373](../../STATE.md#L1373)

[The common sign comparison](../../branches/counting-compatible-exposures-before-fixing-the-common-signs.md) verifies the three-quarter degree bound on positive shifts. A pruned vertex halves the chance of a live cylinder per independent parity constraint. The moment order falls from $`256L`$ to $`67L`$. The common switches also work on doubled names. The centered spectral test excludes two-edge cuts in simple cubic Ramanujan graphs from order 100,000, or 160 for bipartite graphs.

[Source line 1377](../../STATE.md#L1377)

[Reading the original inequality slacks](../../branches/placing-the-forced-trial-inside-a-common-affine-restriction.md) of a polynomial-size common zero-face test in logarithmic adaptive depth on maximal true masks requires $`\max\{a\log N,b\log^2 N\}=\Omega(N)`$. Here $a$ counts residual quadratic directions after cubic cancellations and $b$ counts independent cubic parts across all permission-parity queries. Any proposed selection of true lifts must pay this cost, even at tiny positive margins. Both trial signs passed 1,536 projected score comparisons in total. The result concerns evaluating exact functions of selected lifts.

[Source line 1393](../../STATE.md#L1393)

[On the maximal assignment columns](../../branches/affine-query-and-spectral-costs-of-common-activation-factors.md), some original inequality slack of any polynomial common body answering the forced trials needs $`\Omega(N)`$ adaptive parity queries in every selection of lifts. Arbitrary signed lift coordinates have a separate log sparsity lower bound of $`\Omega(N^{3/4}/\sqrt{\log N})`$. Both allow every positive shift.

[Source line 1397](../../STATE.md#L1397)

[Arbitrarily many sends after a cubic mask](../../branches/the-entropy-of-the-messages-after-a-cubic-challenge.md) cost total marginal entropy $`\Omega(\beta^2 h^2)`$ on the retained law at small input tails and logarithmic fees negligible against spread $h$. On uniform inputs a weak coherent return attains that order even at inverse-polynomial bias $`\beta`$. Sending before selection has a different price.

[Source line 1401](../../STATE.md#L1401)

[The joint miss estimate](../../branches/adding-the-misses-of-one-late-parity-challenge.md) charges missed histories over all cuts even if they are identical. At retention $p$, bias $`\beta`$ and list parameter $`\zeta=p\beta/m^2`$, tails plus true message losses cost at least $`p\beta(L-2)`$ for information deficit $L$. Sites must reply locally after the mask.

[Source line 1405](../../STATE.md#L1405)

[Overlapping affine permissions](../../branches/testing-noisy-cubic-outputs-with-one-layer-of-affine-permissions.md) on independent biased bits give $`H(X)\le b h_2(2\delta(1-\delta))+O(d\log^2 b)`$ for $d$ layers, polynomial length and inverse polynomial retention. The mean relative error $`\delta`$ measures the entire second output against $`X^3`$. A fixed rate excess requires $`d=\Omega(b/\log^2 b)`$. This concerns output generation before any later question.

[Source line 1417](../../STATE.md#L1417)

[Simultaneous unique names on both matching inputs](../../branches/simultaneous-hidden-names-on-every-even-matching-input.md) gives an additive degree bound of $`rc+(r-1)h`$ for width $r$, joint codimension $c$ and $h$ guessed names. Every selector word gave full rank at 236 and 522 hidden bits on the original and repaired graphs. Removing the final rotation loses both totality and uniqueness.

[Source line 1421](../../STATE.md#L1421)

[Common signs after edge exposure](../../branches/common-signs-after-exposing-the-planted-edges.md) force degree $`\Omega((N/\log N)^{3/4})`$ on any selection of maximal feasible lifts in a polynomial-size common body for the public forced trials, even at arbitrarily small positive margin. Both signs passed 32,768 matched counts on switched and doubled addresses.

[Source line 1429](../../STATE.md#L1429)

**The public reader can now recover one extra parity without being told which one.** At 16:00 the [graphic reader](../../branches/which-graphic-menu-differences-allow-an-actual-choice.md) required the differences of available choices to be graph edges in some coordinates. In the same mixed quadratic or signed clause family, local recovery must still provide explicit lists, an additive target and a lift back to the input. [One hidden parity](../../branches/one-hidden-parity-in-the-differences-between-public-choices.md) at `5b5433bbd` permits all even-cycle difference matroids. Complete the distinct columns by admissible pair sums. A nongraphic terminal representation must have an odd cycle, and shortcuts produce its odd loop as an actual column. Try these columns, test the quotient and lift a matching of the required parity. The polynomial guarantee uses Guenin–Heo recognition and Correct Parity Matching. The executable trials use smaller substitutes. **The class guarantees are unchanged.** A uniform first choice on every satisfiable reduction input at the required success and cost is still missing. We have neither implication from the external premise $P=BQP$ nor an unconditional resolution.

[Source line 1433](../../STATE.md#L1433)

A second [constructive guarantee](../../branches/choosing-between-two-parity-graphs-without-finding-the-hidden-basis.md) at `f7b3c7143` searches in $`3^k`$ times polynomial overhead given a hidden generating list of Horn deletion cost at most $k$ as a promise. It needs paired forbidden patterns, opposite trigger choices and at most one selector acting as an endpoint in each endpoint component. Selecting cheap generators first faces a [Hitting Set obstruction](../../branches/the-hidden-horn-budget-after-merging-affine-copies.md). My [replay](../../experiments/check_signed_selector_search_at_the_hidden_horn_budget.py) on 804 bits and 923 equations at offset one reproduced two inconclusive earlier tests, then verified old word 269 on one input and excluded the other. Splitting two shared roles independently can give a false positive on five bits.

[Source line 1437](../../STATE.md#L1437)

**Yes to the existence question in [Austrin and Risse, Section 6.3](https://theoretics.episciences.org/9848/pdf#page=38).** The [twin construction](../../branches/why-an-even-matching-graph-can-require-exponential-binary-proofs.md) at `415e3dea6` gives connected balanced bipartite graphs on $`4h-2`$ vertices of degrees three to five with no perfect matching. Ordinary polynomial calculus over the binary field takes linear degree and exponential size on the [exact vertex indicators](https://theoretics.episciences.org/9848/pdf#page=13). The [independent cubic construction](../../branches/cubic-matching-graphs-with-two-unmatched-vertices-in-characteristic-two.md) at `f002ff0b8` has bridges and matching deficit exactly two. This is a proof-system result on a polynomial-time decision problem. Priority remains open.

I checked the step that exceeds the literal substitutions of the published Lemma 2.2. Four permutations and deletion of one hole give the functional pigeonhole source. A failing set of $t$ pigeons uses at most $`5t/2`$ destinations before deletion. The union bound has terms at most $`(C\sqrt{t/h})^t`$, giving expansion to a small linear scale. Grant [Mikša and Nordström, Theorem 5.8](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=38). Map both horizontal copies to the same edge variables, a vertical edge to $`1-\sum x_e`$ at its hole, and bars to complements. With just one variable $x$ left, the hole violation reduces to $`1-x^2-(1-x)^2=0`$ in characteristic two. Hence all remaining monomials contain a pair conflict. At a pigeon first subtract its empty-row polynomial. Multiplying by the affine image term by term costs at most one degree above the nonzero parent, so a formal refutation of degree $d$ gives a source refutation at most $`\max(5,d)`$. Apply [Theorem 2.3](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=8) on the target with its linear count including bars. This avoids assuming size is preserved by expansion.

[Source line 1445](../../STATE.md#L1445)

The [common planting](../../branches/a-common-planting-after-discarding-true-activation-columns.md) strengthens [the shifted rank bound](../../branches/tiny-shifts-on-the-planted-public-activation-rows.md). For the specified graph, $`L=mz`$, $`m\ge 2^{19}`$, $`z\ge1`$, $`N\ge m^2 2^{2^{25}z}`$ and shift between $`2^{-6L}`$ and one, nonnegative rank exceeds $`2^L`$ even retaining fractions $`2^{-L}`$ of assignments and $`2^{-2^{20}z}`$ of injections. The [independent replay](../../experiments/a_single_planting_against_answer_dependent_cuts.py) found both trees good on all 22,864 placements below budget among 40,320. Maximizing the second cut after exposure would change 1,152 to 4,608. The proof sums prescribed paths. The restriction concerns common activation tests with the stated margin.

The [inverse-access test](../../branches/coherent-collision-testing-at-the-original-herald-rate.md) and [positive forward test](../../branches/forward-cubic-attempts-with-a-common-positive-rejection.md) price different access. On their respective promises the query orders are $`k^{1/3}/\sqrt{p_0}`$ with inverse and $`\sqrt{k}/p`$ for uncontrolled forward queries, the latter using Isogai–Yoshida–Murao v2, Theorem 3.3. I reproduced the three-copy distance change from 0.232402 to 0.134172 after measuring the success count. That measurement loses information. The [biased flag test](../../branches/testing-high-retained-input-entropy-on-biased-cubic-flags.md) separately limits retained Shannon entropy to $`b/2+O(\sqrt b\log^2 b)`$ for polynomially many independent flags, inverse polynomial success and mean error bounded a fixed fraction below half. Neither operation prepares a SAT witness.

[Source line 1453](../../STATE.md#L1453)

Lean 4.19 with Mathlib `c44e0c8ee` rebuilt all 35 changed files and three local dependencies at trust zero. Of 77 axiom reports for changed files, 16 needed none. The others used only propositional extensionality, choice and quotient soundness. [ExactOneOnTwinHoles.doubled](../../lean/ExactOneOnTwinHoles.lean) at `6b543cfce` checks the multilinear dynamic transfer at $`\max(5,d+1)`$ for duplicate-free bounded lists. Expansion and the size transfer remain external. [TaggedTutteDemand.demand](../../lean/TaggedTutteDemand.lean) checks the parity step without axioms. [The selector split](../../lean/RecoveringOppositeSelectorSpaces.lean) checks the local linear algebra. General acquisition and lifting remain separate.

[Source line 1459](../../STATE.md#L1459)

[One fresh question with local answers](../../branches/one-late-parity-of-the-cube-with-only-local-answers.md) forces a normalized squared tail sum at least $`\beta h`$ up to logarithmic fees and an additive constant on open flags. Here $h$ is the retained min entropy and $`\beta`$ is the signed reply correlation. The coefficient is sharp. Distributed Bell words give perfect answers even when simultaneous local answer strings have exponentially small success.

[Source line 1463](../../STATE.md#L1463)

[The biased projection](../../branches/a-biased-projection-for-the-half-rate-cubic-test.md) bounds the excess over half the field width by $`O_\varepsilon(\ell^2(1+K))`$ bits for fixed mean advantage, where $`\ell=\lceil\log_2(m+1)\rceil`$ for $m$ flags and $K$ measures divergence from a product of single bits. For polynomial length and retention at least inverse polynomial the excess is at most cubic in the logarithm of field width.

[Source line 1467](../../STATE.md#L1467)

[Independent small blocks](../../branches/testing-independent-small-blocks-against-a-noisy-cubic-output.md) with arbitrary internal dependence and additive field outputs have retained input entropy at most $`b h_2(2\delta(1-\delta))+O(\log^2 b)`$ at mean relative cubic error $`\delta\le1/2`$, polynomially many blocks and choices per block, and inverse polynomial retention. At zero error and constant retention the logarithmic order is sharp.

[Source line 1471](../../STATE.md#L1471)

[The planted trial test](../../branches/column-degree-on-planted-trials-at-every-positive-shift.md) requires $`\Omega(N/(d\log N))`$ independent Fourier directions above degree $d$ in every selection of maximal feasible lifts of a polynomial-size common body. This holds for $`3\le d\le c\sqrt N`$, with no lower bound on the positive shift. At shift zero the unshifted count has a polynomial cubic dictionary.

[Source line 1475](../../STATE.md#L1475)

[Controlled forward queries](../../branches/controlled-forward-queries-to-a-positive-cubic-attempt.md) still cost $`\Theta(\sqrt{k}/p)`$ in the positive cubic test on the same promised laws and field widths. The first column has its exact phase relative to bypass. The tester must work for every unitary completion. The proof uses no uncontrolled query simulation.

[Source line 1495](../../STATE.md#L1495)

[One cube of public trials](../../branches/hidden-coordinates-for-a-public-forced-trial-at-any-margin.md) has exact zero-hidden inequality costs $`2^{t^3-1}`$ for exact feasibility or monotone forced choice and $`2^t`$ for unrestricted signs on the forced promise. Here $`n=7t-4`$. Every activation at ten names passed both signs. The bounds admit unbounded precision.

[Source line 1503](../../STATE.md#L1503)

[Independent biased flags](../../branches/testing-high-retained-input-entropy-on-biased-cubic-flags.md) of polynomial length with an affine readout and inverse-polynomial retention have retained input entropy at most $`b/2+O(\sqrt b\log^2 b)`$ at mean error a fixed fraction below half. The leading half is attained at radius one quarter. Even without a product assumption, a fixed excess above half forces total correlation $`\Omega(b/(\log^2 b\log\log b))`$ on the retained law.

[Source line 1507](../../STATE.md#L1507)

[Copies of one positive state](../../branches/forward-cubic-attempts-with-a-common-positive-rejection.md) still cost $`\Theta(\sqrt{k}/p)`$ in the cubic collision test at a sufficiently large field width. The same price holds with uncontrolled forward access under the cited Isogai–Yoshida–Murao simulation. The hidden ensembles give zero versus linear normalized squared tails on the tape itself.

[Source line 1523](../../STATE.md#L1523)

[Weighted cut exposure](../../branches/tiny-shifts-on-the-planted-public-activation-rows.md) gives nonnegative rank above $`2^{mz}`$ for shifts $`2^{-6mz}\le\epsilon\le1`$ at $`N\ge m^2 2^{2^{25}z}`$ free names and sufficiently large planted size $m$. Every false trial has a true sibling. Every required compatible mask forces a unique full word. The two finite signs gave 2,520 false rows and 322,560 exact violation counts.

[Source line 1527](../../STATE.md#L1527)

[Only the retained error entropy](../../branches/testing-hamming-errors-in-the-second-cubic-coordinate-on-a-tree.md) is needed to extend the measured tree and path costs. With retained input entropy $H$, error entropy $h$ and $`g=1+\log_2(m/p)+h=o(H)`$, the unfiltered tree cost is at least $`(3/2-o(1))pH\log_2(H/g)`$. A separate affine rank test with $V$ possible errors and $`H=b-o(b)`$ requires $`b-\log_2 V-o(b)`$ vertical directions for $`\log_2 V\le(1-\delta)b`$ at fixed $`\delta\gt0`$. Linear hashing supplies the matching leading rank for coverage.

[Source line 1539](../../STATE.md#L1539)

[With the whole attempt and its inverse](../../branches/coherent-collision-testing-at-the-original-herald-rate.md), testing the public cubic collision probability at scale $`1/k`$ and a fixed large contrast costs $`\Theta(k^{1/3}/\sqrt{p_0})`$ calls in the worst case at sufficiently large field width. The rate parameter $`p_0`$ prices the original herald. The test leaves arbitrary private work in place. It assumes the preparation is available.

[Source line 1547](../../STATE.md#L1547)

[The heralded output test](../../branches/detecting-cubic-information-cost-from-visible-collisions.md) applies to fresh independent runs of the aligned cubic tape. A rank drop on the public quadratic detects a shared exceptional line. Small collision probability forces a cost in the hidden joint records, transmission or initial tails. At half-width $511$ an analytic polynomial attempt budget certifies $`\Delta/p\gt100`$ under open flags, no continuation and rank one. Unknown sparse supports can hide a linear separation from polynomially many measurements.

[Source line 1551](../../STATE.md#L1551)

[The tree estimate with separate edge records](../../branches/charging-only-joint-record-information-on-a-cubic-tree.md) charges only the joint information revealed by the selected boundary, conditional on its names. With every fixed tuple of fewer than $k$ records private about the retained label, the sum of unfiltered conditional informations is at least $`(3/2-o(1))pH\log_2\min(k,H)`$ for growing $`\min(k,H)`$ and $`m/p`$ polynomial in $H$. Three uniform masked arms give zero edge cost despite privacy for every pair of records.

[Source line 1559](../../STATE.md#L1559)

[The public face test](../../branches/decision-faces-for-the-public-clause-activations.md) uses the violation counts on all assignments consistent with the pins. Granting Hrubeš's monotone separation theorem, a width $r$ factorization after a positive shift has exact positive rational factors of width $`r+1`$ at a dyadic shift at most half as large. The grid cost depends on width, entry magnitude and shift. Two irrational controls and 46,080 planted comparisons passed. Constructing the test remains open.

[Source line 1563](../../STATE.md#L1563)

[Two circuits on opposite sides](../../branches/two-hidden-parities-from-a-cut-between-choice-columns.md) expose the full hidden plane by deterministic minimum cuts of the labelled choice columns. Six projected components suffice when each triple separately carries all three nonzero marks. In dimension $h$ use two disjoint circuits of rank $h$ carried on different components. No partition or tree is supplied. The [matching step](../../experiments/retaining_both_marks_on_projected_choice_menus.py) retains both bits. Both signs through 142,538 clauses gave checked hits and exact exclusions on the bounded component tests.

[Source line 1575](../../STATE.md#L1575)

[Aligned cubic verification](../../branches/the-entropy-above-a-free-subfield-in-a-cubic-verifier.md) gives a sharp lower bound $`3p(H-d)_+-o(bp)`$ on summed squared Schmidt and message tails. Here $`b=2d`$, $d$ is odd, retention $p$ is at least inverse polynomial and the tape is polynomial in length and the rank, record, communication and action costs are sublinear in bits. A family of actual retained laws at intermediate entropy matches the coefficient with a rank-one comparison.

[Source line 1583](../../STATE.md#L1583)

[On any fixed subcubic tree](../../branches/charging-information-on-a-tree-of-measured-cubic-totals.md) the unfiltered mutual informations of the two partial totals sum to at least $`(3/2-o(1))pH\log_2 H`$ at success $p$, growing retained entropy $H$ and leaf count divided by success polynomial in $H$. A balanced tree attains leading coefficient at most two on uniform cubic labels. At 1,024 field bits a single rare law costs above 997.95 bits on a caterpillar and below 67.74 on a balanced tree. The tree theorem covers arbitrary dependence, including three repeated copies of each flag.

[Source line 1595](../../STATE.md#L1595)

[The partial cubic verifier](../../branches/what-a-cubic-verifier-can-still-charge-after-erasure.md) keeps $x$ and a quotient of its cube. At field width $`b=2d`$ for odd $d$, erasing the subfield admits $d$ bits on a product input. Erasing a noncube multiple instead forces summed squared input and message tails of at least $`(3/2)pH-o(bp)`$ for inverse-polynomial retention $p$ and sublinear record and rank costs, where $H$ is retained entropy. The coefficient is sharp.

[Source line 1611](../../STATE.md#L1611)

[Unfiltered mutual information](../../branches/measuring-information-between-cubic-partial-totals-before-selection.md) between the two partial sums, added over cuts, is at least $`(1/2-o(1))pH^2`$ for exact cubic labels on success, inverse-polynomial success probability $p$, polynomial tape length and linear retained entropy $H$. The bound uses ordinary classical probabilities and also allows side records with a joint information charge. An exponentially rare product filter has zero information and the same accepted law. This supplies a distributional obstruction. Finding witnesses on general SAT inputs remains open.

[Source line 1619](../../STATE.md#L1619)

[The simultaneous check](../../branches/how-many-message-projections-can-pass-the-same-cubic-herald.md) has threshold of order $`\min\{n,\sqrt{n\log b}\}`$ for $n$ sends at a cut with inverse-polynomial success in field width $b$. This uses equality of unnormalized successful vectors. Every proper test can preserve a normalized conditional state while simultaneous insertion erases it. The number of required tests can still be exponential.

[Source line 1625](../../STATE.md#L1625)

**Main proof unchanged.** Neither unconditional conclusion follows. The conditional target also remains open. Even granting this reader, one still needs a uniform way to find an extending choice on every satisfiable input and bound the cost on every input. The premise $P=BQP$ is external. A bound on the cost of sampling a particular law gives no general SAT decision procedure.

[Source line 1633](../../STATE.md#L1633)

**Quantum tool.** The [causal message comparison](../../branches/what-the-quantum-messages-actually-carry-before-a-cubic-filter.md) at `4bfb68ddc` allows the true mass outside the sent subspaces to be charged. The [replay](../../experiments/occupied_quantum_messages_before_a_cubic_readout.py) gave success $1/9$ for all 66 individual insertions, zero for all 33 paired insertions and $1/3$ after dephasing. Separate retrospective checks on the successful branch are unsound here. The [independent factorization test](../../branches/approximate-psd-ranks-of-the-two-cubic-totals.md) at `7b08b1758` allows different fits at each cut but retains the joint information of both endpoint records. The common prefix measure used at `b577c4c22` has a different hypothesis.

[Source line 1687](../../STATE.md#L1687)

[The conditional PSD calculation](../../branches/approximate-psd-ranks-of-the-two-cubic-totals.md) confirms the coherent cubic charge, including a lost outcome paid at its original probability. With both endpoint records priced, independent PSD approximations of the two partial totals suffice. For polynomial length and inverse polynomial success $p$, linear retained entropy $H$ and negligible records force summed entanglement of purification at least $`(2/3-o(1))pH^2`$.

[Source line 1719](../../STATE.md#L1719)

The final review checked 692 signed commits since opening and 617 evidence references. Eight closeout programs ran on the final research archive. All 137 cited Lean files and four prerequisites rebuilt at trust level zero. The checked lemmas include [CommonClockTiming.commonClock](../../lean/CommonClockTiming.lean) at `07d1886b2` and [the two tree multiplicity identities](../../lean/RestrictedTreeCrossings.lean) at `ce89ded8e`. The joint conclusions still rely on the mathematical proofs and their hypotheses. Neither an unconditional resolution nor a derivation from $P=BQP$ alone was reached.

[Source line 1723](../../STATE.md#L1723)

[Dispersed cubic labels](../../branches/reading-the-squared-schmidt-tails-of-an-affine-cubic-sampler.md) require the sum of squared Schmidt tails beyond any polynomial rank to be at least $`(2\alpha-o(1))bp`$ if retained entropy is at least $`(\alpha-o(1))b`$ bits. This assumes polynomial tape length, inverse-polynomial or greater success $p$, logarithmic guard crossing rank in tape order and an affine decoder. Free flags attain the constant. Exact polynomial rank permits only logarithmic entropy.

[Source line 1751](../../STATE.md#L1751)

**The deterministic construction now covers every formula, history and trial of a bit at a given size, with polynomial check support.** The earlier uniform construction giving linear support required a successful random draw. The earlier deterministic guarantee was logarithmic. In the [new reduction](../../branches/one-uniform-pair-for-all-clause-activations.md) at `a03e3998`, every nonzero check in either row space has weight greater than $`N^{c/(4c+2)}/64`$ on $N$ common coordinates, for each fixed positive integer $c$. Each nullity is $`N/100`$. Changing a clause activation changes one prescribed ternary right side. The task is to find two affine solutions over the fields of three and five elements that never vanish together.

**Independent check.** In the outer encoding, excluding residues two through fourteen leaves bits. An active clause has between zero and three true literals, so its count vanishes modulo fifteen precisely at failure. Adding ten makes an inactive count safe. On a bit $x$ the trial expression $`x+b-1`$ is nonzero precisely for $`x=b`$. Exclusions also make any combination of query and activation directions in the homogeneous image trivial. After expansion, each local space excludes a nonzero constant by pairing it with zero in the other field. Projecting along the local space therefore recovers the old constant. At an old joint zero the [norm table](../../branches/deterministic-common-zeros-with-polynomial-check-support.md) forces a joint zero to remain. Setting the private messages to zero proves the reverse implication. This checks a single pair of matrices across histories without fixing any hidden word.

[Source line 1757](../../STATE.md#L1757)

**Both objectives remain unchanged.** A uniform bounded-error forced-bit procedure with a polynomial clock on every input would let us choose an extending prefix on every satisfiable input. Amplify each call with fresh randomness to error at most $`1/(10n)`$ on forced trials for $n$ bits. Either choice works on flexible trials. A union bound on the first wrong forced choice and a final exact verification suffice. Conversely a SAT decision procedure can test the two extensions. This identifies the missing operation for SAT in $BQP$. The external premise $P=BQP$ would then imply $P=NP$. We have no such forced-bit procedure and no unconditional resolution.

**A larger family with an actual search algorithm.** At 11:00 the fixed quadratic allowance and the logarithmic affine allowance had separate hypotheses. [One arbitrary quadratic](../../branches/one-global-quadratic-on-many-hidden-guard-components.md) at `a0b2f14f4` can now join many unknown independent guard components. Each component needs bounded excess of support dimension over polar dimension. Both the crossing affine rank and the number of additional affine tests must be logarithmic. Deterministic recovery leaves at most three quadratic tests. A polynomial trial returns a verified word with probability at least $`3/4`$ on promised positive inputs. Failure alone leaves the answer open. A [small tree of permission cuts](../../branches/guarded-permissions-in-both-directions-of-a-tree-cut.md) also gives a deterministic test under its width assumption.

[Source line 1769](../../STATE.md#L1769)

[One public clock](../../branches/one-return-clock-for-single-and-touching-signed-sat-checks.md) reaches both the isolated and the touching-pair ground lines at 1,134 changes, the first possible single-check return. On the discrete experiment the joint low-energy test has limiting lower probability $`2^{-1134}`$ even with an additional high-energy requirement on three checks sharing a site. Native passage at that stop remains exponentially small on typical lifts.

[Source line 1781](../../STATE.md#L1781)

[The cubic size bound](../../branches/paying-only-for-dependence-on-enabled-guard-decisions.md) also applies to arbitrary independent biases. For adaptive choices the product of polynomial flag count and accepted dependence costs at least $`\Omega(b^2)`$ at linear label entropy, rising to $`\Omega(b^2\log b/\log\log b)`$ for subpolynomial dependence. Disabled tape positions are free.

[Source line 1805](../../STATE.md#L1805)

[The cubic graph](../../branches/resampling-only-successful-tapes-on-the-cubic-graph.md) requires $`\Omega(b^2\log b/\log\log b)`$ ordered fair flags to get linear conditional output entropy with constant success probability, even at unlimited depth with arbitrary final filtering. At inverse-polynomial success the bound is $`\Omega(b^2/\log\log b)`$. Negligible rejection is impossible at polynomial size for this representation.

[Source line 1813](../../STATE.md#L1813)

[A single native orientation](../../branches/pricing-the-bias-of-one-orientation-on-the-signed-sat-walk.md) can bias a retained contact. Under genuine thinning its conditional spin bias after averaging at an unselected pivot is at most .00001748. The packed loss mean exceeds 2.81369 against a required 2.81355. This gives negligible passage on the typical signed lift for every common angle and a single cold power of length $`o(N\log N)`$, with all work and the earlier repairs.

[Source line 1833](../../STATE.md#L1833)

[The cubic output law](../../branches/fair-cubic-label-entropy-at-any-guard-width.md) for $d$ guard layers and success $p$ has conditional entropy at most $`(2d-1)\log(1/p)+d\log(9/4)`$ bits. At $`p=1`$ every attained label has mass at least $`2^{-d}`$. Sampling all $`2^b`$ labels uniformly at total success has exact minimum depth $b$ and minimum flag count $`2^b-1`$.

[Source line 1857](../../STATE.md#L1857)

[The fair output law](../../branches/how-many-ordered-flags-can-spread-mass-over-the-cubic-graph.md) conditional on success is almost maximally far from uniform on the cubic graph for $`\lambda b\log b/\log\log b`$ flags with fixed $`0\lt\lambda\lt1`$ and inverse-polynomial success. The result allows any affine decoder and arbitrary final filtering. A quadratic decoder with free bits already gives uniform samples.

[Source line 1861](../../STATE.md#L1861)

[Direction-only work](../../branches/what-direction-only-work-retains-across-many-signed-sat-walks.md) costs exponential size to compare by diagonal domination. The typical noisy lift still has exponentially small native passage through $`o(N\log N)`$ total clock and $`N^\eta`$ releases for fixed $`0\lt\eta\lt4/5`$ with up to 1,133 temperature changes. One fewer change allows arbitrary additional pulses of sublinear total length. At 1,134 changes a public timing can bring the isolated excitation density arbitrarily close to zero with positive limiting probability. Full energy there remains unresolved.

[Source line 1877](../../STATE.md#L1877)

[Three sectors](../../branches/counting-every-cover-of-the-same-demand-pair.md) give each old covering pair exactly $`8^\lambda 14^J3^{U_3}5^{U_5}`$ extensions for paired count $J$, unilateral counts $`U_q`$ and homogeneous flag $`\lambda`$. The earlier counts differ by the old symbols. The public checks retain nullity $`N/100`$ and the same polynomial minimum support. The 4,312 small rank round trips all passed. Two unequal-rank tests scored every row. The actual site, token and field circulation counts are separate.

[Source line 1885](../../STATE.md#L1885)

[The fair cubic law](../../branches/freezing-controls-then-flags-on-an-interleaved-paired-decoder.md) on a doubled basis with arbitrary interleaving has joint success at most $`2^{-\Omega(b/\log^3 b)}`$ if the largest valid conditional label has mass exponentially small in $b$. Concentration on one successful atom is allowed.

[Source line 1897](../../STATE.md#L1897)

[Repeating the public score](../../branches/a-second-score-can-restore-hot-overlap-in-a-signed-sat-walk.md) between two powers of length $`o(N\log N)`$ leaves negligible original passage on the typical noisy lift even with a coherent direction release. Reversing the phase has the same bound for a cold destination or a linear first power. A short first power followed by reversal can instead return half the mass to the original hot ground state. This gives no all-input decision.

[Source line 1901](../../STATE.md#L1901)

[The uniform fixed matrices](../../branches/one-uniform-pair-for-all-clause-activations.md) work for every formula on the given names, every history and either trial. At fixed positive integer $c$ each kernel has dimension $`N/100`$ and nonzero check weight exceeds $`N^{c/(4c+2)}/64`$. One activation changes one ternary target and one signed base literal, or four while preserving pair counts. The 1,792 three-variable queries gave 734 forced, 769 flexible and 289 empty. The single changed constant at block 39 hides the last clause of a false formula while preserving both ranks and minimum support two.

[Source line 1905](../../STATE.md#L1905)

[Disjoint quadratic matching](../../branches/one-internal-layer-of-tested-guard-flags.md) admits deterministic $`2^{O(k\log(k+2))}(n+1)^{O(1)}`$ search on ordered unary guards whenever positive paths contain at most two tested flags. Extra high products can invalidate the terminal pruning rule. Exact prefix counts and compatible spare pairs give a complete word.

[Source line 1925](../../STATE.md#L1925)

[Deterministic short tag schedules](../../branches/a-deterministic-batch-of-short-tag-prefixes-for-coded-sat.md) recovers all heavy messages using one deterministic query batch on that coded instance. For mass $p$ take the least positive $B$ with $`B2^{B-1}\ge1/p`$. Joint width $B$ and accuracy $`p/(128B)`$ suffice under the interpolation field bound. Both XOR messages verify despite inconsistent outputs.

[Source line 1929](../../STATE.md#L1929)

[Quadratic norms](../../branches/deterministic-common-zeros-with-polynomial-check-support.md) preserve and decode every original pair with independent noise at both primes. For fixed positive integer $c$, both kernels have dimension $`N/100`$ and every nonzero check has weight above $`N^{c/(4c+2)}/64`$. The existence of a covering pair stays NP-complete with a public support test. The scaled lengths 3,423,000 and 3,912,000 returned zero and 2,389 holes in the tested assignments. Projection and the clique obstruction rule out every assignment to the latter. Seven Lean lemmas check arithmetic and projection given the estimates.

**11:30 UTC check.** The [conjugate column replay](../../experiments/checking_conjugate_columns_of_the_public_demand_array.py) at `bdcafcd35` uses the [original character estimate](../../branches/deterministic-common-zeros-with-polynomial-check-support.md#extension-field-counts-the-holes) from `e643e2e68`. For a nontrivial term with $r$ distinct active roots, those roots lie in the base field. Removing that field costs at most $`Q-r`$ in addition to $`(r-1)Q`$, giving $`r(Q-1)`$ in place of $`rQ`$. The two lower bounds on surviving simultaneous zeros use the same deletions. Both suffice for the fixed matrices.

[Source line 1948](../../STATE.md#L1948)

[Releasing each actual neighbor word](../../branches/growing-numbers-of-released-partners-in-a-signed-sat-walk.md) gives exponentially small verified mass in a positive power of size on the typical noisy lift. From the phased hot start, total length $`o(N\log N)`$ allows $`N^\eta`$ stages at either adjacent cell for every fixed $`0<\eta<4/5`$. Work-only adaptive measurements and the original near-kernel edits are included. Direction uncomputation has a different cost.

[Source line 1952](../../STATE.md#L1952)

[The tree sampler](../../branches/sampling-a-character-threshold-across-a-branching-cut.md) preserves interference at correlated joins, with polynomial classical TV cost for supplied logarithmic cut rank and arbitrary binary coefficients. On one- and two-site characters a tree can have width $h$ while every ordered syndrome layout has width at least $`h^2`$ for logarithmically growing $h$. This lower bound concerns the ordered representation.

[Source line 1960](../../STATE.md#L1960)

[Conditioning on the forced marker](../../branches/conditioning-on-a-valid-reply-in-the-two-demand-experiments.md) confirms every six-site fiber at both marks before and after row subtraction. Moving the unit to the subtracted row admits both answers in a forced-zero case. Even on separately conditioned valid inputs, mean query cost remains of order $DN$ with observed stopping and per-input error at most one third.

[Source line 1964](../../STATE.md#L1964)

At 10:00 the constructive route needed a separated quadratic test or a product-free exceptional coset. Now a [deterministic search](../../branches/one-word-under-a-fixed-number-of-fully-mixed-quadratic-conditions.md) at `900c3de7e` and a [separate recognizer](../../branches/certifying-an-ordered-guard-subspace-in-the-original-equations.md) at `6fe1afc35` work at **every fixed allowance** $k$. The input is a binary quadratic row span in arbitrary affine coordinates. It must contain, in some order, a subspace of codimension at most $k$ generated by rows $`x_i L_i(x_{i+1},\ldots,x_n)`$ with affine activations. Neither the coordinates nor the subspace is given. Recognition certifies the minimum within budget even for inconsistent inputs. On the promise the search returns a checked word or detects emptiness in $`f(k)N^{O((k+1)^2)}`$ bit operations at input length $N$.

**Reviewed revision** `5cb194907e2f697570172795b61604b80a2579dc` from `1eda7fba73f0fd9beeba806fb50203c15f1930ff`. All 176 signatures verified. The unconditional and conditional objectives are **unchanged**. We have no reduction carrying arbitrary SAT to this bounded allowance. A uniform total SAT decision in BQP would suffice under the external premise $P=BQP$. That premise can already derandomize the capped, supplied-order suffix language below, which covers only its specified inputs.

**Decisive check.** Moving a complementary row $p$ into a live test $w$ replaces it by $`w(1+p)`$. This preserves the exact set of hits. It can still leave a kernel needing the old number of hidden rows. For the true first displacement only one guard can move. A moving product retained in the kernel can replace it. If none remains, the unique invariant factor of every hit recovers the difference column. A coordinate separating two labels then leaves a moving product in a smaller mask's kernel. The vulnerable step for independent reconstruction is finding this column in the public enumeration. Too many prefix guards with the same label give a nonzero combination of flips killing all extra heads, contradicting the absence of rank one. [The independent test](../../branches/how-often-a-projected-guard-hyperplane-keeps-the-promised-budget.md) at `5b116884` sharpens the distinguished projection bound to $`h\,2^{r-1}+1`$ at remaining allowance $h$ and derivative rank $r$.

[Source line 1986](../../STATE.md#L1986)

[The second fresh load](../../branches/a-second-long-walk-after-releasing-the-signed-sat-arc.md) can receive very different states depending on what happened to the first work. Raw partners, directions, a canonical reflection and the measured return or failure still give negligible joint native passage on typical successful lifts for two powers of length $`o(N\log N)`$ at either of the adjacent cells. The initial phase is the public eighth root per retained failure.

[Source line 1994](../../STATE.md#L1994)

[The private-word check](../../branches/how-much-damage-can-a-private-demand-word-hide.md) permits a failed clause in two million and still requires $`\Theta(N^2)`$ classical or coherent reads for constant error. All logical data are given. At the strict $`3/32`$ cutoff a single complete assignment independent of the masks succeeds. On 5,533,042 clauses the stale losses are 0, 135 and 135. The optimal common worst loss against either individual edit is 68.

[Source line 2006](../../STATE.md#L2006)

[Heavy message recovery](../../branches/recovering-a-coded-sat-witness-from-small-joint-marginals.md) lists every exact coded message of mass at least $p$ from joint probabilities of at most $`\lceil\log_2(1/p)\rceil+1`$ tag bits. The other outputs may be arbitrarily correlated or invalid. After isolation this would put SAT in RP for a uniform inverse-polynomial proposal with those classical estimates, including the public disjoint-product readout. The necessary proposal remains unknown.

[Source line 2010](../../STATE.md#L2010)

[Disjoint matching tests](../../branches/choosing-disjoint-terminal-pairs-on-unary-guard-trees.md) on ordered unary guard trees admit deterministic search in $`2^{O(k\log(k+2))}(n+1)^{O(1)}`$ time for $k$ tests on $n$ flags. This includes negative guards. The complete word uses one active pair from each test.

[Source line 2014](../../STATE.md#L2014)

[A complement-even table at every pivot](../../branches/entropy-after-one-quantum-phase-per-signed-sat-pivot.md) can correlate both banks. Even after that preparation, a single power of length $`o(N\log N)`$ from the hot state has negligible verified passage at the next cold cell on typical successful signed lifts. The eligible conditional cost exceeds 2.81394 versus less than 2.81360 for a hit after allowed edits. This includes centered omitted tables with real coherences.

[Source line 2022](../../STATE.md#L2022)

[The fixed-address decoder](../../branches/what-every-complete-demand-word-discloses-about-the-masks.md) recovers every independent mask from the private colors of any complete satisfying assignment. Given the logical answer and all multipliers, exact physical output still costs $`\Theta(N^2)`$ classical or coherent queries at constant error. The three short words agree logically and all pass 5,533,042 clauses apiece. One read gives worst-case success $`25/27`$ coherently versus $`2/3`$ classically in that example.

[Source line 2030](../../STATE.md#L2030)

[Group the liftable product planes](../../branches/recovering-an-order-before-logarithmically-many-mixed-affine-tests.md) by the normals found using polar contraction. At bounded excess of normal dimension over polar dimension, a hidden acyclic one-guard order with logarithmically many extra affine equations can be recovered and searched in randomized polynomial time. Both chart changes can be hidden. The supplied-order calculation gives a checked word with probability at least three quarters on each covered YES. Under the external premise $`\mathrm P=\mathrm{BQP}`$ the ordered decisions also give deterministic search. The promise on the given span is essential.

[Source line 2038](../../STATE.md#L2038)

[The measured walk after one phase per signed pair](../../branches/one-quantum-phase-on-each-signed-sat-pair.md) has negligible passage on the typical genuine lift for a single power of length $`o(N\log N)`$ at the adjacent cold weight. The calculation permits every work outcome, the earlier near-kernel repair and complementary signs. Distinct omitted partners suppress the response. The repeated cycle still passes on a positive fraction of draws.

[Source line 2046](../../STATE.md#L2046)

[The projected guard audit](../../branches/how-often-a-projected-guard-hyperplane-keeps-the-promised-budget.md) verified the fixed-count transfer on 384 projected masks per signed input. All retained the same live words. Only 67 children met the smaller budget. For $h$ extra rows and difference rank $r$ the proof needs at most $`h2^{r-1}+1`$ independent projected bits, attained for every admissible pair.

[Source line 2054](../../STATE.md#L2054)

[One forced bit](../../branches/one-forced-demand-answer-under-a-private-exchange.md) at `36e057dd` requires $`\Theta(DN)`$ classical or coherent queries with arbitrary computation between reads. The two systems retain one live unit at each prime and relative check support greater than $`1/262144`$. The small printed pair has 140 joint words versus zero, two complete passes over 13,636,322 clauses each and 270 stale failures after the exchange. One constituent permits a spurious cover, so the lower bound concerns the algebraic promise on the combined family.

[Source line 2062](../../STATE.md#L2062)

[The walk at the adjacent cold weight](../../branches/a-long-uniform-scan-with-phases-on-every-full-sat-parity.md) has smaller than inverse-polynomial passage on typical successful noisy lifts for a single power of length $`o(N\log N)`$. This allows a product of public phases on all full-star parities before loading the walk, preserving every work outcome. Even choosing a nearby syndrome, an arbitrary preimage and further edits under the existing allowances leaves the hit negligible. The local phase on individual literal pairs is outside this result.

[Source line 2066](../../STATE.md#L2066)

[The anchor equations](../../branches/hiding-a-private-demand-symbol-from-sparse-reads-of-a-row.md) at `a30a794a6` give $`\Theta(DN)`$ classical or coherent signed clause calls for satisfiability of the enlarged formula with $D$ blocks and $N$ groups. Public right sides and the full feasible sets survive. Among 1,048,576 tiny coefficient subsets, none distinguish through nine entries. Five actual coherent sign calls have probability gap $`256/6561`$. The scaled 260 rows all invert and all 1,536 offsets persist. Computation after reading is unrestricted.

[Source line 2078](../../STATE.md#L2078)

[Simultaneous quadratic tests](../../branches/disjoint-quadratic-readouts-on-ordered-binary-flags.md) on unary guards are $`\mathrm{W}[1]`$-complete in the number of tests. The hard inputs need only positive chains with every position paired exactly once. The reverse reduction uses a minimum witness on at most twice as many positive ancestor paths as tests. The result leaves unrestricted algorithmic lower bounds open.

[Source line 2082](../../STATE.md#L2082)

[Listing words after a quadratic Fourier decoder](../../branches/listing-verified-words-after-a-quadratic-map-of-fourier-labels.md) costs polynomial time for a supplied polynomial partition into affine pieces. One product per output also permits a polynomial list at a fixed positive mass. At threshold $1/n$ on $n$ disjoint products no classical polynomial-size list suffices with polynomially many individual sign reads. This is an oracle obstruction. It leaves inspection of explicit source formulas open.

[Source line 2086](../../STATE.md#L2086)

[The ordered guard clock](../../branches/how-many-random-bits-for-one-ordered-guard-test.md) checks every attainable output and every positive backtrace in a small exhaustive census. On $m$ supplied ordered flags one target takes $`m-\log_2 m+O(1)`$ fair bits with a linear field degree and at most one-quarter miss. No false witness was possible.

[Source line 2098](../../STATE.md#L2098)

[The signed clause reader](../../branches/one-private-demand-block-behind-a-numbered-clause.md) at `d7aee9e0` gives $`\Omega(D)`$ classical and coherent lookups to decide the enlarged base SAT instance on $D$ blocks. Every private symbol can be read in $`2s`$ calls, where $s$ is its digit count. All unsigned triples agreed at both tested lengths, ten assignments passed full signed checks and 530 numbered reads recovered 53 symbols on the scaled layout. This concerns base-clause queries. Neither a forced mark nor an unrestricted computation bound follows.

[Source line 2130](../../STATE.md#L2130)

[The one-guard reader](../../branches/one-affine-guard-per-bit-with-logarithmically-many-readouts.md) uses a vector of field elements indexed by the requested binary outputs. It returns a checked witness with probability at least $`3/4`$ on feasible inputs. A logarithmic total of readouts and shared directions gives randomized polynomial time unconditionally and deterministic polynomial search under $`\mathrm P=\mathrm{BQP}`$. The flag order is supplied.

[Source line 2162](../../STATE.md#L2162)

**A hidden guard system with one quadratic test now yields a word in deterministic polynomial time** when the test is separated, or when its coset modulo the guard rows contains no product of two affine bits. The [previous ordered construction](../../branches/readout-frontier.md#r1-affine-guards-on-a-directed-acyclic-graph) needed the order. The last audit's pair reduction needed a tractable remainder. The [new reader](../../branches/reading-a-hidden-quadratic-test-on-ordered-guard-equations.md) at `c4f0b3353` takes Boolean quadratics after arbitrary invertible affine input changes and row mixing. It needs the promise that the hidden base has at most one affine guard per variable in an acyclic order. It can handle exponentially many solutions. **The class guarantees are unchanged.** Neither a resolution assuming $P=BQP$ nor an unconditional proof follows. The equality remains an external premise.

[Source line 2166](../../STATE.md#L2166)

**Proof check.** Suppose the same displacement joins two ones of an affine product. Both factors equal one at both points, so the displacement preserves both factors everywhere. Conversely, for a quadratic $f$, take directions $s,t$ with unit polar. On each translated square their mixed difference is one. The repeated-support test forbids a pair of ones along $s$ on either side. Odd parity therefore leaves exactly one corner where the value is one. At every corner, the product of the two outgoing differences therefore equals $f$. A zero polar gives an affine function. This justifies the selector test. Under the hidden order the degree-four argument uses the two possible coefficients of each earliest guard after conditioning on the extra row. If every product lies in the guard span, its preimage gives the unique separating linear mask. Dependencies belong to that preimage. Closing the full ideal first could discard this distinction.

[Source line 2178](../../STATE.md#L2178)

[Joint multiplier reads](../../branches/how-many-joint-block-reads-can-miss-a-false-cover.md) at `3550daeb3` can preserve the complete opposite list and every $K$ requested blocks while giving a false source both first covers with overwhelming probability. Here $K$ counts complete upper coefficients. At four names $`K=176`$, hiding the difference from 88 coherent queries as well. With the exact individual products, independence at 9,327 paired blocks suffices for the old exponential bound. The genuine threshold is open between the two. Signed `76a8858ba` checks the one-versus-two-call distinction on three blocks and an exact reweighted law on five padding points. The oracle returns list symbols.

[Source line 2218](../../STATE.md#L2218)

[Coupled multipliers](../../branches/when-two-correct-prime-draws-give-a-false-cover.md) at `99e692d11` preserve both entire single-prime list laws on the fixed formula family. Every ideal pair covers the false full source at either first marker. On the actual fair clock the two original marginal laws remain exact and the false-cover probability exceeds $`1-2^{-N}`$. Each arm separately covers all padding only with exponentially small probability. The scaled replay at `b77b5c8e4` found disjoint zero sets of sizes 19 and 16, with no unilateral padding cover among 177,147 and 48,828,125 patterns. This concerns the choice of random checks. The independent-draw proof remains valid.

[Source line 2222](../../STATE.md#L2222)

[The guarded walk comparison](../../branches/measuring-or-preserving-a-label-during-a-cold-walk-update.md) finds that the first dyadic caps retaining over half of triggered mass are $`2^{354}`$ on clean masks and $`2^{17}`$ with 31 reversals. All four terminal words pass. The probability of the initial one-step trigger is only about one in 98 million.

[Source line 2314](../../STATE.md#L2314)

**The conditional and unconditional guarantees are unchanged.** The previous review had output-sensitive enumeration or a special active restriction. The [new pair algorithm](../../branches/repairing-private-pairs-over-a-shared-quadratic-space.md) at `53cfb3c1d` can recover repairable pairs from mixed public Boolean quadratics, remove them even in successive layers and lift a single residual solution. Its cost is polynomial when the remaining equations have a polynomial solver. The static degree guarantee needs an initial bound. Neither this nor the measured quantum results supply a general SAT algorithm. $P=BQP$ remains an external hypothesis.

[Source line 2318](../../STATE.md#L2318)

**Decisive check.** In coordinates with $st=Q(z)$, the two possible fibers have three and one points. Summing in the binary field sends $1,s,t,st$ to $1,1,1,Q$ respectively. It preserves old factors, kills multiples of the removed equation and cannot raise degree. Use $s=1$ and $t=Q$ to lift the word. Using this substitution on certificate multipliers could increase their cost. The [replay](../../experiments/repairing_private_pairs_on_a_common_quadratic_space.py) from the pin checked 1,402 lifts across 300 small systems, nine successive layers and 12 signed prints with eight positives. It sampled full selectors and ran two shortened endpoint pairs of 3,144,952 rows with costs 270336 and 306240 or 306242. No expanded full selector was run.

**Limit that changes the test.** In the [independent replay of the cost checker](../../experiments/checking_the_static_cost_of_every_private_subfamily.py), eight of 240 systems required a larger allowance on a proper subfamily than at either endpoint. It also checked 207 finite-field moments and four signed prints. Price every subfamily in the theorem, or prove a bound covering them together. Arbitrary tails can still encode the original hard equations. [Wilson, Corollary 4.5, Theorem 5.16 and Section 6](https://arxiv.org/pdf/0801.3434v2#page=16) supplies the orthogonal decomposition. The project contribution worth checking is recovery of all useful output lines with affine terms and the exact starting price. A reviewer should try to lose a line on passage to the radical quotient, then check the affine test on $(st,s+yz)$ where the first polar pair alone is insufficient.

[Source line 2356](../../STATE.md#L2356)

[One work qubit](../../branches/estimating-mounted-witness-prefixes-with-a-shared-quantum-register.md) carries the clean success from $1/1024$ with fresh coins to $1/2$ on a ten-variable unique witness. Direct propagation still gives the same distribution. A logarithmic quantum register survives the general ordered sweep without defeating classical listing of heavy source words. Even discarded labels are permitted when the two controlled actions can be compared and the product of the trace losses stays polynomial.

[Source line 2376](../../STATE.md#L2376)

[Every reduction draw](../../branches/certifying-linear-check-support-at-both-demand-primes.md) at `bd0776b2` has kernel dimension $`N/100`$ and row-space minimum support above $`N/262144`$. A polynomial reader certifies this on the ordered matrices without the graph or multipliers. It recovered all 640 finite rotation classes. Damaging the three protections lowered the test minimum from six to one, two or three. The coloring implication has one-sided error even though the support test is deterministic.

[Source line 2384](../../STATE.md#L2384)

[Overlapping rotations](../../branches/testing-connected-witness-moves-across-mounted-copy-cycles.md) raise endpoint success from $1/1024$ to $1/4$ on a ten-variable unique witness. Correcting the same discrepancies classically in order gives $1/512$. Propagating the actual parities solves the family deterministically. More generally, an ordered pass touching each bit once, with arbitrary controls from the other bits and clean work, permits classical listing of heavy source words from computationally tractable input.

[Source line 2392](../../STATE.md#L2392)

[Weighted repairs on a quadric](../../branches/how-many-weighted-translations-does-one-quadric-pin-require.md) at `9bc9cee1` gives the exact weight degree $r$ on the extending side of every first cut of the split quadric on $2r+2$ variables. At least $`2(2^r-1)`$ explicit translations are necessary. The opposite side has $`2^r`$ missing dimensions at degree $r$ only. Both mixed pins on the linked twelve-bit example preserve the two extra degrees.

[Source line 2404](../../STATE.md#L2404)

[The public failed-clause score](../../branches/the-two-phase-walsh-return-on-a-public-sat-word.md) returns to the uniform register with probability below $`2^{-2269}`$ on every address of the 4327-site controls. A general Fourier bound covers every measured word. On growing fixed-prime inputs even checking the full terminal word succeeds exponentially rarely. The all-YES score remains open.

[Source line 2416](../../STATE.md#L2416)

[Signed projection at thirteen](../../branches/the-degree-of-a-false-pin-after-the-fixed-prime-thirteen-compiler.md) gives $`d\le D\le\max(23,d)`$ for the binary polynomial calculus degree $d$ of a pinned formula and degree $D$ after printing. For the switched graph pigeonhole formula a wrong bit can require exponential PCR size in the number of pigeons. All 225,171,667 ternaries of a small four-pigeon instance left precisely four pigeon clauses and thirty exclusions. That instance checks the map. Growing hardness uses the graph expansion theorem.

[Source line 2420](../../STATE.md#L2420)

[Shared sign and measured score check](../../branches/what-a-shared-chain-hash-reveals-about-three-other-labels.md) at `4ca57d1f` confirms the joint law for two phases. Rehashing each label preserves single means but changes the four-sign product from $141/256$ to $275/512$. The ideal signal of the three other labels at twenty rows has magnitude below $`8\cdot10^{-12}`$ before the finite field error. A separate two-state example approaches equality in the stopped verifier bound.

[Source line 2426](../../STATE.md#L2426)

* [One shared phase](../../branches/one-address-phase-on-a-public-witness-register.md) at `5fb56b5e`. For the padded auxiliary chain, small enough interference error forces a target with score gap $g$ to have preparation probability at least $g^2/16$. The scope includes a sufficiently small backward measurement cone. A separate sampled decoder uses $2q^2$ measured-bit executions per trial in place of the full loop over matrices, provided the frequency and field bounds hold. No score is supplied by the reduction.
* [Exact tests](../../experiments/check_single_phase_chain_readout.py) and [Lean arithmetic](../../lean/PublicChainConeBudget.lean) at `f923ba0a`. The two-mode moments at field orders 4, 64 and 1,024 include direct enumeration of all 65,536 addresses at order four. For the full parameters with $L=1024$, $q=2^{64}$ and a 20-bit cone, a gap of $1/16$ requires target mass at least $1/4096$. Lean 4.19 checked the numerical implications at trust zero. The general argument, including root counting and the decoder transfer, is on paper.
* [Stopping before a verifier call](../../branches/stopping-a-quantum-score-before-the-verifier.md) at `7356f39a` converts a contribution from whole-word verification into a probability of drawing a witness at an ordinary address. [All 384 target comparisons](../../experiments/interrupt_public_score_before_verification.py) and twelve empty-table controls passed exactly. At order 1,024 the largest gain used three accepting words out of four. Direct uniform guessing already succeeds three quarters of the time.


[Source line 2438](../../STATE.md#L2438)

To reproduce, use [`columns()` at the default seed](../../experiments/dense_checks_on_numbered_demand_intervals.py) and the [common-zero checker](../../experiments/check_common_zeros_against_four_numbered_demand_rows.py) at `6196a687`. A pair of zero sets $A,B$ can lose at most one intersection under a transposition of $B$. Only the 30 projective pairs with one common zero $i$ matter. For each such pair count every exchange of $i$ with a position outside $`A\cup B`$. Those exchanges remove the only intersection and introduce none. The resulting numbers of exchanges permitting zero, one, two or three projective pairs with disjoint zero sets were 4,498, 1,323, 164 and 10. Independently, taking the union of the simultaneous-zero events over all 110 positions for each exchange on all $`243\cdot625`$ message pairs gave the same frequencies for zero, eight, sixteen and twenty-four uncovered pairs. Each nonzero projective pair has eight scalings.

**Witness check.** After exchanging quinary columns 0 and 2 using zero-based indices, multiply the two generator matrices on the left by $(0,1,0,1,1)$ and $(1,4,2,1)$, respectively. For the resulting words $u,v$, set

```math
 d_i=((10u_i+6v_i)\bmod 15)-1.
```

Every $`d_i`$ lies between 0 and 13. Recompute both check matrices with `checks` and build `Dense` on each sign. In `verify_print`, use `p.word(d)`, `p.controls(1-p.sign, x)` and `banks(side, d[i])` for group $i$. Keep all header, packet and token checks. The two full base assignments each passed 131,567,638 clauses on 11,234,842 variables. These are deliberately ambiguous controls outside the protected-bit promise. This check starts from the known group indexing and stops before regular amplification.

[Source line 2450](../../STATE.md#L2450)

Even a bound of one percent on both dimension-to-length ratios permits this reduction. Replace each vertex of the joined graph by 20 mutually nonadjacent copies and each edge by all 400 cross edges. A coloring lifts by copying and restricts by taking a representative. Starting from $n$ vertices before joining, each kernel has dimension at most $20(n+12)$ and length at least $400(12n+66)$. The graph construction has short cycle checks. It leaves open the [growing construction with large minimum check support](../../branches/how-many-numbered-demand-totals-can-share-one-boolean-placement.md#existence-and-generation) and the use of information elsewhere in the print.

[Source line 2460](../../STATE.md#L2460)

In a clean archive of `44feb42c`, the [hidden-control reader](../../experiments/recovering_public_patterns_for_hidden_trigger_products.py) declined all ten signed examples. From the same public triples, [degree-three saturation and restriction](../../experiments/pinning_maximal_classes_of_affinely_hidden_binary_clauses.py) exposed the [single residual equation](../../STRATEGY.md#when-a-restriction-preserves-the-degree-bound). A minimum-degree term of its zero indicator gave one word each. All original clauses passed, from 851 to 11,296 per input. The primary counts range from 28 to 32,640 by the formula $`2^{2r-1}-2^{r-1}`$. All ten controls with a complementary row were rejected. These easy negatives check contradiction handling. The field checks sampled indexed rows for both forced inputs. The [full pair guarantee](../../branches/verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) is analytical.

[All notes](README.md) · [Full source](../../STATE.md) · **Part 1** · [Part 2](state-2.md) · [Part 3](state-3.md) · [Part 4](state-4.md) · [Part 5](state-5.md) · [Part 6](state-6.md)
