# Two unsplit Fourier preparations on the signed SAT socket law

**On a typical compiled lift, changing the syndrome still leaves exponentially small actual passage.** This covers two copies of the one-factor-per-pivot preparation with $`t=1/98304`$, arbitrary Fourier permutations, and even $`\exp(10^{-6}N)`$ reachable values per input in each selected branch. Allow either orientation, $`N/30000`$ informed site edits, choices of pivots and private bits. Here $N$ counts the named exterior sites. The bound charges heralding in the joint probability.

[The unsplit instrument bound](the-unsplit-marked-fourier-preparation-misses-the-actual-native-loss.md) at `fd6e2309b` preserves the input syndrome and works on every sufficiently large lift meeting its geometric hypotheses. [The rewrite bound](coherent-syndrome-rewrites-before-a-marked-sat-word.md) at `9ed1f12b9` prices a change of the syndrome, establishing the marked threshold for the direct preparation and the native threshold after splitting each factor into $`2^{24}`$ pieces. We use that support inequality. The missing input is a much smaller **fair exterior probability of native passage**, obtained here for the original random matching, on either sign of the SAT promise. This argument does not assert the new rate for each successful high-girth layout.

## Where the additional randomness comes from

Use the [complete tuple printer](the-whole-signed-exterior-word-in-a-pivot-star.md#from-one-corner-to-the-full-word) with equal multiplicity of exterior-complement row partners after trimming. Holding fixed the underlying unsigned choices, relative signs and all copy indices, one may exchange the two partners in **each of thirty rows independently**. These exchanges preserve pivot signs and distinct-index tests. The complete ordered tuples with multiplicity therefore partition into equally weighted reversal orbits. In particular, averaging any star cost over such an orbit uses thirty independent fair choices, even after copying the entire star or complementing it.

Apply the [signed sockets](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md#condition-the-independent-law-at-its-mode). Let $`P=59522N`$ be the number of stars, $`D=3571320`$ the exterior degree. The connector fraction is at most $`\eta=2^{-48}`$. For the original single connector this follows from $`2/\eta`$ repetitions. For the [complete connectors](../experiments/repeated_star_parities_in_the_signed_socket_lift.py) there are at most $`31^2`$ per join and $`2\cdot31^2/\eta`$ repetitions when needed. Every type $v$ has $`n_v`$ clones with $`D/2`$ sockets of each sign. The $G$ signed groups are independent uniform bijections.

For a fixed exterior clone word let $`b_v`$ be the mean spin in type $v$, taking values $`+1,-1`$ on bits zero and one. Define the type cost in natural logarithms by

```math
 I(b)=\tfrac12[(1+b)\log(1+b)+(1-b)\log(1-b)],\qquad
 d=\frac1N\sum_v n_v I(b_v).
```

Use $`0\log0=0`$. Under uniform words this particular vector of clone counts has probability at most $`e^{-Nd}`$ by the binomial bound. For the moment, draw **independent** bits at every occurrence at their type frequencies. On one row with underlying spins of means $`b,b'`$, averaging its two simultaneous signs gives double-false probability

```math
 (1+\sigma bb')/4\ \ge\ (1-|bb'|)/4
```

with the fixed relative sign $`\sigma`$. This gives an independent row law **for computing the orbit average of the expectation**. No extra coin is inserted into the actual printer.

## An entropy bound for the two banks

Let $`\mu=2.8171202669446\ldots`$ be the expected smaller of two independent $`\mathrm{Bin}(15,1/4)`$ counts. The expected optimized loss in the independent occurrence draw, summed over the actual stars, is at least

```math
 P(\mu-8.71d-15\eta). \qquad (1)
```

Here is the calculation. Replace each row probability by its lower bound. In each bank write $a$ for the average of $`|bb'|`$ on its fifteen rows. Equalizing two probabilities at fixed sum can only lower the expected minimum. Given the other rows this follows by concavity of the minimum in one count, since the coefficient of the product is its nonpositive second difference. Repeatedly averaging the largest and smallest gives the constant probability $`(1-a)/4`$. Also, lowering both banks costs at most the sum of lowering each against a fair opposite bank. Couple the counts monotonically and apply supermodularity of the minimum, or sum over levels the products of the two survival probabilities.

It therefore suffices to prove, with independent binomials,

```math
 \mu-\mathbb E\min\left(\mathrm{Bin}(15,(1-a)/4),\mathrm{Bin}(15,1/4)\right)
 \le \frac{8.71}{2}I(\sqrt a),\quad 0\le a\le1. \qquad (2)
```

Disable each first-bank trial independently with probability $a$. Conditional on $k$ disabled trials the drop is $`\mu-\mu_k`$, where $`\mu_k`$ replaces the first bank by $`15-k`$ fair trials. Use the first fifteen terms of $`I(\sqrt a)=\sum_{i\ge1}a^i/[2i(2i-1)]`$, by integrating the log series and taking the endpoint by continuity. For $`k\sim\mathrm{Bin}(15,a)`$, the expectation of $`\binom{k}i/\binom{15}i`$ equals $`a^i`$. Thus the following sixteen inequalities in the Bernstein basis suffice.

```math
 \mu-\mu_k \le
 \frac{871}{200}\sum_{i=1}^{k}
 \frac{\binom{k}i}{\binom{15}i\,2i(2i-1)}.
```

[Lean](../lean/UnsplitNativeEntropy.lean) at `63dab7b15` checks all sixteen in `UnsplitNativeEntropy.all_prices`. The common denominator of $`\mu_k`$ is $`4^{30}`$. The file rounds each reciprocal **down** at scale $`10^{20}`$. The minimum exact slack off zero occurs at $`k=12`$ and exceeds 0.001619.

The series is increasing and convex as a function of $a$. Since $`|bb'|\le (b^2+b'^2)/2`$, each $`I(\sqrt a)`$ is at most the bank average of $`I(b)`$ over its thirty sites. Sum both bounds over the reversal orbits. Every clone contributes equally often by the choice of $`n_v`$. Charging connectors their entire possible loss proves (1).


## Conditioning and native passage

[The native verifier](lean-pointwise-loss-for-both-five-row-printers.md) requires loss below $`45P/16`$ in either layout. Minimizing over pivots takes the smaller count at each star. No private choice can beat this. Even if chosen after seeing the word, $`N/30000`$ edits cost at most $`DN/30000`$ changed rows. At most $`2\tau P`$ switches, $`\tau=2^{-48}`$, cost at most $`4\tau P`$ rows. Thus passing requires pre-repair loss below

```math
 P(45/16+60/30000+4\tau).
```

Subtract the coefficient from $`\mu-15\eta`$. The result exceeds $`\delta=0.00262026`$. Under the independent occurrence law there are $`30P`$ independent exterior pairs and each changes the total minimum by at most one. The bounded differences inequality gives probability at most $`\exp[-P(\delta-8.71d)_+^2/15]`$. Including the cost of the clone counts gives exponent per site

```math
 d+\frac{59522}{15}(\delta-8.71d)_+^2
 \ \ge\ \frac{\delta}{8.71}-\frac{15}{4\cdot59522\cdot8.71^2}
 \ \gt\ 0.00030000.
```

This is the square completion in `UnsplitNativeEntropy.combined`.

For a fixed clone word, condition independently in every signed group on its exact number of false sockets. This is a binomial mode by the use of the clone frequencies, even at the endpoints. Conditional on these counts, placements are exactly those of the labelled matching. Each mode costs at most a factor $`1+60P`$. There are at most $`(1+60P)^{G/2}`$ clone count vectors. [The original sizing](../experiments/exact_exterior_sign_balance_on_the_complete_pivot_reduction.py) and the disjoint and separated versions above require $`G\log(1+60P)\le 5.01\cdot10^{-12}P`$ by their stronger integer bit tests. Thus both overheads together cost less than $`4.5\cdot10^{-7}N`$ in the log.

It follows that the expected fair exterior mass in this enlarged event is at most $`\exp(-0.0002995N)`$. By Markov, except with probability at most $`\exp(-5\cdot10^{-7}N)`$ over matching, the fair mass is at most $`\exp(-0.000299N)`$. This holds simultaneously for every permitted repair. In a capped shuffle the probability of emitting a particular successful main matching is bounded above by its ideal probability. The assertion concerns the main matching, leaving any fallback output separate. Conditioning further on an event of positive constant probability costs at most its reciprocal.

## The unsplit readout

Use one qubit per star, with amplitudes proportional to $`(1,(-1)^{h_i}t)`$, where $`h_i`$ is one XOR the parity of the four exterior negations at the cyclic mark. A label contributes the XOR of its selected four-site incidence vectors to the frequency register. Work registers and the label itself may be retained. Take up to two independent copies. Apply a joint trace-nonincreasing instrument, with at most $W$ possible final frequencies per computational input tuple in each selected Kraus branch, counting across its work space. This includes arbitrary permutations. Follow with the normalized site Walsh transform and measurement. Postprocessing can choose either orientation, an offset from a fixed menu of size $Q$, and edits as above. The menu may depend on the lift and the selected branch. The final choice from it may use the measured word.

Each independent label bit has squared weight $`p=1/(98304^2+1)`$ at one. Truncate each label to weight at most $`cP`$ with $`c=1/9600000000`$. Its discarded squared norm is at most

```math
 \exp[-P(c-p)^2/(2c)]\le \exp(-1.3\cdot10^{-10}N)
```

by the binomial divergence bound and the second derivative on $`[p,c]`$. The total number of surviving tuples is at most $`\exp[2Pc(1+\log(1/c))]\lt \exp(0.00029762N)`$, using $`\log(1/c)\lt23`$ by the first 41 exponential terms.

In each branch multiply the tuple bound by $W$. For a vector supported on $s$ frequencies, Cauchy–Schwarz in the work space bounds its mass at each word after Walsh by $`s/2^N`$ times its squared norm. This needs no injectivity. Sum over the enlarged fair event, orientations and offsets. Sum the input-dependent branch norms squared, which total at most one on the truncated state. Add the discarded norm before squaring. The joint probability of selection and actual passage on a typical matching is at most

```math
 \left(\sqrt{2QW\exp[(0.00029762-0.000299)N]}
      +\sqrt{2\exp[-1.3\cdot10^{-10}N]}\right)^2 .
```

Thus $`\log W\le10^{-6}N`$ leaves exponential decay for subexponential $Q$. Conditioning on success requires division by the selection probability. A total implementation error $`\epsilon`$ in trace distance adds at most $`\epsilon`$. Computing the marks and accumulating syndromes takes polynomial work on the given printed data. Fixed rotations to exponentially small error need only polynomial precision. The bound even allows unrestricted cost within the stated instrument model. It gives no bound on unrestricted quantum preparation or arbitrary nonlinear readout.

## Choosing another retained preimage

For the original [retained sample](the-native-witness-changes-at-two-adjacent-retained-sat-temperatures.md) at `8940d6b0f`, choose $`1.04N`$ rows without replacement with its rounding and remove rows incident to sites with selected degree above 128. On the joint typical event there, $`\dim\ker A\lt3\cdot10^{-10}N`$ for the retained matrix $A$. Choosing any preimage of the measured word's own profile, even after inspection, costs at most $`3\cdot10^{-10}N\log2\lt2.082\cdot10^{-10}N`$ in log menu size. Indeed all these preimages are translates by $`\ker A`$ for every fixed right sign. This fits here and also in [both sparse hot bounds](ten-sparse-hot-states-under-fourier-permutations-on-the-native-sat-lift.md#joint-bound-and-limitations) at `96d809bd`. There, after the reachable-frequency allowance, the margins in units of $`10^{-10}N`$ exceed or equal $`624-610-10=4`$ and $`150-122-10=18`$.

A fixed qualifying matrix suffices, or one may charge a subexponential menu of individually qualifying matrices. The typical kernel statement alone does not cover thinning chosen adaptively from unbounded alternatives or arbitrary lifts. It also does not charge preparing a different profile from scratch.

## Checks on signed inputs

[The exact checker](../experiments/unsplit_mark_labels_and_native_loss_under_signed_sockets.py) distinguishes three assumptions.

* With bias $`1/50`$, identical signs within each bank, and opposite signs between banks, whole-star reversal alone gives loss 2.811036815, below the proposed floor 2.815378150. Independent row reversals give 2.818490053. Bias 0.89 in one bank with opposed signs inside each pair and a fair other bank forces a coefficient above 8.63165 in (1) before connector slack.
* On the full reversal orbit for one row per bank with two copies, each of four types has two degree-four clones. Over all 256 words and the exact eight signed socket permutations averaged by intersection counts, the zero-loss probability is $`861913/1492992`$. The independent occurrence answer is $`41909656449/68719476736`$. This tests why the mode charge matters.
* The finite readout uses a 64-star sublist of the full $`2^{30}`$ orbit, with four copies and exterior degree four. Thirty distinct nonzero forms on five bits and a common sign specify the sublist. This is a control on the original bank width and readout, without the asymptotic degree or girth promise.

On that last control measure every label but one after computing the syndrome. Remove the known shift and erase the last label from a marked site. The remaining state is proportional to $`\lvert0\rangle+(-1)^h t\lvert A_0\rangle`$ where $`A_0`$ is the four-site mark. An invertible linear permutation can send $`A_0`$ to the two-site mask $S$ of its positive-bank pair. Adjust the phase to prefer opposite literal bits. Either readout has density $`1+\theta(-1)^{T\cdot x+b}`$ over uniform words for the chosen mask $T$, sign $b$, and $`\theta=2t/(1+t^2)`$. No other star contains the mask. Exact averaging over the two remaining sets of fourteen rows gives expected total loss savings over uniform of about 0.000002322305 for two sites versus 0.000000220826 for four. A classical choice of one parity gives exactly the same law.

On suffix trial 675 at deliberately chosen quantile $`131071/262144`$, the direct, permuted, frequency-dephased and all-zero exterior words score **720, 718, 720, 0** at strict cutoff 720. These scores agree on all 7,680 original rows and both complete 145,920 and 192,000 clause layouts, using the printing tape to transport the assignments. This boundary test supplies neither a rate estimate nor an advantage over ordinary sampling.

Replay `python3 experiments/unsplit_mark_labels_and_native_loss_under_signed_sockets.py`. The signed archive also passed the two parent instrument checks and the signed cyclic-mark check. Under Lean 4.19 with mathlib on the search path, `lean --trust=0 lean/UnsplitNativeEntropy.lean` uses only the standard axioms. The kernel checks the finite price, fair margin and scalar square completion. The orbit argument, concentration, typical matching event and instrument proof are mathematical arguments above.
