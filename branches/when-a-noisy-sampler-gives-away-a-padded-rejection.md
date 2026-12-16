# When a noisy sampler gives away a padded rejection

**CLOCK, r1868.** A permanent ordinary program on the [fixed verifier](one-fixed-verifier-that-waits-for-an-actual-error.md#local-acceptance-on-a-frozen-interval) would have to do more than avoid short indexed records of its run. At **each** sufficiently large raw length it must reject a particular word. On that word, an explicit encoding of its entire clocked run must resist even circuits that choose the addresses themselves and emit noisy samples. The allowed statistical distance tends to the largest possible against a uniform independent guess. Below, a single call on the same column suffices for the test.

The construction locates the run, fixes its input and charges its whole clock. I do not know how to obtain the sampler for an arbitrary program. The class question remains open.

## The discrepancy test

Fix the header $h$, occurrence $i$, start $a$, ordinary program $p$ and clock exponent $k$. At each raw length $m$ use

```math
E=i+8,\qquad C=Ek,\qquad N=m^E,\qquad T=(N+2)^k,\qquad
X(y)=h0^{|y|^E-|h|-|y|}y.
```

Write $D$ for the prediction with its actual timeout. On $X(y)$ the required value is $U(y)$, where $U$ asks if the encoded nondeterministic program accepts within the supplied unary time. Take $`\ell=\lceil\log_2(T+2)\rceil`$. Use the integer caps and error parameter

```math
u=\lceil\ell^{3/4}\rceil,\quad
s=\left\lfloor\frac{m^{1/C}}{2^{3u}}\right\rfloor,\quad
r=s\,2^u,\quad j=\lceil\ell^{1/4}\rceil,\quad \rho=2^{-j}.
```

There is **one** main word $`X(y_m)`$ at each sufficiently large $m$ and a specified set of auxiliary words with raw length $r$. The word is independent of the proposed sampler. No free input positions remain after choosing this word. Let $P$ be the coded record function of $p$ on $`X(y_m)`$ defined below. A graph sample means a pair $`(x,P(x))`$ for a **uniform** address $x$. In the binary version it is $`((x,b),\langle b,P(x)\rangle)`$, with an independent uniform binary vector $b$ and inner product over the binary field.

**Claim.** There is an actual discrepancy on the main word or one of these auxiliary words if **any** of the following holds.

1. The main prediction is one.
2. An unrestricted fan-out Boolean circuit of at most $s$ bounded fan-in gates on uniform random bits samples within total variation $`1-4\rho`$ of the graph.
3. Such a circuit samples within total variation $`1/2-4\rho`$ of the binary version.

Include output wires in the budget, or pay their additional $`O(\ell)`$ cost. Random-bit names can be renumbered since at most $`O(s+\ell)`$ are read. The circuit can repeat addresses, omit some or disagree with itself about the answer. No approximation algorithm or inverse is given to the program $G$ below.

A sampler with minuscule overlap can qualify in the second test. For the third, always reporting an independent fair bit already gets distance $`1/2`$. For comparison the [individual record argument](why-the-frozen-test-must-be-allowed-to-select-a-member.md#what-a-counterexample-to-the-selected-test-would-imply) uses direct access to every uncoded record. A hard-coded or computed inverse of an address permutation is not part of the present proof. Nor do we assume an efficient encoder of the extended table from a circuit for individual raw records. The tests have different premises.

## The coded record

As in that earlier argument, a row at time $`0\le t\le T`$ contains the state, all head positions, scanned symbols and previous visit times for each tape, with an initial sentinel. Hold halts stationary and take the final answer to be acceptance by the deadline. Use fixed-width fields, padding their total width up to a power of two $`w=O_p(\ell)`$. Fill unused addresses by zeroes.

There are binary constraints on all ordered pairs of times, including the diagonal. They have the following two properties.

- Allowed pairs at equal times have identical rows.
- If one row per time satisfies every constraint, it is the actual history and the final answer is zero.

To see this, impose legal ranges, initialization and final rejection. Compare consecutive rows for state and head updates. Require any previous time $v$ recorded at $t$ to be earlier. In pair $`(t,v)`$ require the correct location and the symbol written there by that transition. In every pair $`(t,b)`$ with $`v\lt b\lt t`$ forbid that location. For an initial sentinel use the initial symbol and forbid the location at every earlier time. Induction now determines every read. Evaluation of one constraint takes time polynomial in $`\ell`$ for the main words specified below. In particular the long zero gap is present. An arbitrary answer of an external oracle would have no such determining transition.

Let $L$ be the bit length of a padded table address, with $`L=\ell+O(\log \ell)`$. Put

```math
d=\lceil\sqrt\ell\rceil,\quad A=2^d,\quad v=\lceil L/d\rceil,
\quad q=2^{d+32j},\quad F=\mathbb F_q.
```

Embed the $d$-bit digits into $F$ by the first $d$ coordinates in a fixed binary basis. Pad addresses to $v$ digits. Interpolate all the table bits on this grid, zero on unused slots, to a polynomial $P$ of degree below $A$ per variable. Take the first monic irreducible in binary order for the field, found by trial division in time polynomial in $q$. The new address length $`v\log_2 q`$, even after appending one field element for the binary version, is $`(1+o(1))\ell`$. Every fixed polynomial in $q$ and $`\ell`$ costs $`T^{o(1)}`$.

**Generating the table.** Direct simulation writes the original rows in time $`T\log^{O(1)}T`$. Keep previous visit times in blocks alongside the simulated symbols. Extend one digit at a time by univariate interpolation, sorting for the next dimension. Even doing polynomial work in $q$ per entry and taking all inner products costs $`T^{1+o(1)}`$ in total. This is an external generator. No full table is prepared by the verifier.

## Clipping and counting without an inverse

Write $M$ for the number of sampler addresses, including the extra vector in binary mode. A cell is one address and one proposed value. For distributions on cells the overlap is the sum of the lesser masses per cell, equal to one minus total variation. For a sampler with cell probabilities $`p_{a,z}`$ the overlap with the graph of a function $f$ is

```math
\frac1M\sum_a\min(1,Mp_{a,f(a)}).
```

**Thinning.** It suffices to guess a circuit with exactly $KM$ equiprobable seeds, $`K=\rho^{-4}`$. Map them by a uniformly random binary affine map to the old random bits. Each distinct pair has independent uniform images. For an old cell of mass $p$ the new count $X$ has mean $`\nu=KMp`$ and variance at most $`\nu`$. If $`\nu\le2K`$, clipping $`X/K`$ to one instead of clipping $`\nu/K`$ costs at most $`\sqrt{2/K}`$ in expectation by the Lipschitz bound. If $`\nu\gt2K`$, the probability of falling below $K$ is at most $`4/\nu`$. Thus expected overlap decreases by at most $`2/\sqrt K`$. Some choice works. Its circuit and the original one cost $`O((s+\ell)\ell^{O(1)})`$ bits including wiring.

For this guessed generator set $`c_{a,z}=\min(K,\#\{\text{seeds giving }(a,z)\})`$ and $`\mu=\sum_{a,z}c_{a,z}/(KM)`$. A seed is excess if $K$ distinct earlier seeds give its very same cell. The probability of excess is **exactly** $`1-\mu`$. An excess witness is existential. This remains true even when the generator supplies contradictory values at one address. See [the finite identity](../lean/FrozenSamplerCensus.lean).

We use one kind of test repeatedly. For an indexed collection of events, each with an existential witness, certify a **small upper bound on their individual probabilities**. On each event the test can distinguish a probability at most $`\alpha`$ from one at least $`\alpha+\Delta`$, allowing the gap. A single existential string followed by the absence of any existential defect suffices for all the events simultaneously.

Here is the cost. Pad the coin length to $b$ and use at most $`2^g`$ events. In this application $`b,g,1/\Delta`$ are polynomial in $q$. Repeat each event on $B$ independent blocks and mark a vector bad if at least an $`\alpha+\Delta/2`$ fraction succeed. Badness still has an existential witness. The two tail errors are at most $`\exp(-B\Delta^2/2)`$. Choose $B$ polynomially large to make this below both $`1/4`$ and $`1/(2J)`$ for $`J=bB+g+2`$. For example increasing a power of two from one until $`B\Delta^2\ge4\lceil\log_2(4J)\rceil`$ suffices. Use $J$ common XOR translations of vectors of length $bB$. A defect gives one event and one vector whose translates are **all** bad, with witnesses. In the small case random independent translations avoid defects with positive probability by a union bound over $`2^{g+bB}`$ choices. In the large case for any translations the bad sets of the offending event still intersect, by the union bound on their complements. This is the [Lautemann translation argument](https://doi.org/10.1016/0020-0190(83)90044-3) with existential badness retained inside the defect test. A vacuous upper endpoint above one needs no test.

Put $`\eta=\rho^4/1024`$. Guess a multiple $`\lambda`$ of $`\eta`$ between zero and one, and test excess with $`\alpha=1-\lambda`$, $`\Delta=\eta`$. Successful certification implies $`\mu\ge\lambda-\eta`$. An honest proposal can use $`\mu`$ rounded down. The direction matters since a false low estimate will allow *more* witnesses for the later defect test.

## Recovering individual bits from partial counts

Here and below an honest sampler means one meeting the overlap premise after thinning, with loss at most $`2/\sqrt K`$. For the **analysis only**, give every possible value $z$ at $`x\in F^v`$ the score

```math
\theta(x,z)=
\begin{cases}
c_{x,z}/K & \text{for the field graph},\\[0pt]
\mathbb E_b\big[(c_{(x,b),\chi}-c_{(x,b),1-\chi})/K\big],
\quad \chi=\langle b,z\rangle & \text{for the bit graph}.
\end{cases}
```

The two estimates we need are elementary.

* For an honest sampler, $`\mathbb E_x \theta(x,P(x))\ge3\rho`$ eventually. In the binary case the sum of the two clipped masses averaged over addresses is at most one. Twice the honest overlap minus one therefore lower bounds the score.
* At threshold $`\rho`$, the expected list size over $x$ is at most $`\rho^{-2}`$. The field case follows by total mass. In the bit case the scores are the normalized Fourier coefficients of a function bounded in magnitude by one, so even pointwise the sum of squares is at most one.

Use the ideal lists at threshold $`\rho`$, replacing a list of more than $K$ entries by the empty list. The fraction of points where this truncation occurred is at most $`\rho^2`$. For the honest sampler, at least a $`\rho/2`$ fraction of all points have no truncation and true score at least $`2\rho`$. This follows by averaging the first estimate with maximum score one, then subtracting the truncations.

### Choosing an anchor and getting all targets

For a desired grid point $`x_0`$, take independent uniform vectors $`v_1,v_2`$ and set

```math
X(t)=x_0+t v_1+t^2v_2,\qquad t\in F.
```

For two distinct nonzero arguments the values are independent uniform points by the two-by-two determinant. The true polynomial along this curve has degree at most $`D_0=2v(A-1)`$. Except with probability tending to zero the number of nonzero arguments with high true score and no truncation is at least $`\rho q/3`$, by the pairwise variance bound. The number with truncation is at most $`\rho q/64`$ except with probability at most $`64\rho`$, by Markov's inequality.

For any lists of size at most $K$ on the curve, one can enumerate all polynomials of degree at most $`D_0`$ agreeing at $`\rho q/8`$ or more arguments. There are at most $`B_0=\lceil 32K/\rho\rceil`$. Interpolate a nonzero polynomial $`H(t,Y)`$ of degrees at most $`\lfloor\rho q/16\rfloor,B_0`$ through the displayed pairs by linear algebra. The product of the two dimensions exceeds $qK$ and

```math
\lfloor\rho q/16\rfloor+B_0D_0\lt\rho q/8
```

eventually by the choice of $q$. Every such candidate $g$ gives $`H(t,g(t))=0`$ identically, proving the list bound over $`F(t)`$. Enumeration costs polynomial time in $q$. Divide out all common powers of $t$, try each root $z$ of $`H(0,Y)`$, and substitute $`Y=z+tZ`$. After dividing out the new common power of $t$, the degree in $Z$ at zero is at most the multiplicity of $z$, since the term of that multiplicity has the corresponding power of $t$ with nonzero coefficient before division. Hence at most $`B_0`$ live prefixes per depth suffice. Stop at $`D_0+1`$ coefficients and test actual agreements.

Choose a uniform nonzero $`t_*`$ independently of the curve. Except with probability at most $`B_0D_0/(q-1)`$, no wrong candidate on the **ideal** lists agrees with the true polynomial at $`t_*`$. The candidate list was formed before singling out this argument. Equivalently, choose a uniform anchor $`a_*`$, give its value $`P(a_*)`$, then draw a random curve through $`x_0`$ at zero and $`a_*`$ at a fresh uniform $`t_*`$. Choose $`v_2`$ uniformly and solve for $`v_1`$. These are exactly the previous joint probabilities. Even with the anchor fixed, each point other than the two prescribed ones is uniform. This is why we use degree two in the parameter.

Take $`R=q^4`$ independent anchors and choose a fresh curve per anchor. There is one fixed list of anchors and their true values such that, **for every grid target**, the expected fraction of curves failing any of the three requirements above is at most $`1/100`$. Indeed the expected fraction tends to zero for each target. Concentrate the independent conditional failure probabilities over the anchors and take a union bound over at most $`2^{O(\ell)}`$ targets. In the proof proposal we simply guess this list, with no assertion that it is honest. When drawing $`t_*`$ with fixed binary tapes, one may use $`q`$ independent trials, defaulting to one if all are zero. This changes the probabilities by at most $`q^{-q}`$ per curve.

### How a proposed decoding can be checked

For each target bit, draw its $R$ curves independently as above using the claimed anchors. Use all $`q-2`$ points except the target and anchor arguments, with repetitions. At each point make the following existential offer.

1. Give proposed counts between zero and $K$ for every output symbol. For the binary graph do this at every $b$. Exhibit that many distinct seeds giving each cell. Different appearances of a point may be treated separately.
2. Sum the proposed counts at the point, divide by $K$, and in bit mode also average over $b$. Require that the average of these masses over the whole batch of points be at least $`\lambda-2\eta`$.
3. Compute scores from the proposed counts, forming lists at threshold $`3\rho/2`$, with the same truncation. On each curve keep candidates with at least $`\rho q/4`$ agreements and matching the claimed anchor value. For a unique survivor use its value at zero. Map everything other than the symbol one to a zero bit, also giving zero in case of failure or ambiguity. Take a majority of the $R$ bits with ties fixed to zero.

Steps 1–3 return a bit whenever the seeds and the count threshold pass. The default in step 3 is essential for a dishonest proposal.

Consider first the exact clipped counts, giving a mathematical draw even on tapes below the threshold. With arbitrary claimed anchors their expected average mass is $`\mu`$. The curve averages are independent, bounded by $q$, so the probability of deviation by more than $`\eta`$ is at most $`q^2/(R\eta^2)`$. This is $`o(1/\ell)`$. If the excess test passed, with this one exception the exact draws are available as offers.

For an honest sampler and the good anchors, **all** offers on a typical batch recover the true bit. Indeed, except with probability $`o(1/\ell)`$, the exact mass lies within $`\eta`$ of its mean and at most a tenth of the curves violate the anchor, truncation or high-score requirements. This follows from the preceding estimate and concentration over independent curves. The average mass suppressed in any permissible offer is at most $`4\eta`$ since all counts are underestimates. At a point the suppressed mass bounds the absolute change in every score. The fraction of points with change greater than $`\rho/4`$ is at most $`16\eta/\rho`$. Thus at most a fraction $`1024\eta/\rho^2=\rho^2`$ of curves have more than $`\rho q/64`$ such points.

On any remaining good curve the true polynomial has at least $`\rho q/3-1-\rho q/64\gt\rho q/4`$ matches. At uncorrupted, untruncated points every reported entry belongs to the ideal list. Thus even after discounting both kinds of exceptional points, every survivor has at least $`\rho q/4-2\rho q/64\gt\rho q/8`$ ideal matches. The anchor excludes every wrong one. This proves the majority claim uniformly over all the allowed suppressions. No randomness of the prover is assumed.

## One history, then one wrong answer

Decode an entire row by batching its $w$ bits. Every ordered pair of times defines an event on **independent** tapes for the two rows, even at equal times. It asks whether there exist offers for both rows violating the corresponding binary constraint. Use the same upper probability test with $`\alpha=1/16`$, $`\Delta=1/16`$. Under the honest hypotheses and a rejecting true run, all these probabilities are eventually below $`1/16`$ by the previous uniform estimate and the union bound on just $2w$ bits. Hence the proposal can pass.

Conversely, suppose all tests pass, allowing arbitrary anchors and generator. At each time the draw from exact clipped counts is available as an offer except on at most $`1/32`$ of its tapes, by the mass estimate. Hence two independent exact draws violate their constraint with probability less than $`1/8+2/32\lt1/4`$. At each time fix one draw agreeing with more than three quarters of the draws there, by averaging the diagonal test. These fixed choices satisfy **every** pair constraint. For each pair, a random pair agrees with the two fixed choices and satisfies the constraint with positive probability, by the three exceptional probabilities. This argument does not take a union bound over times. [FrozenSampler.consistent](../lean/FrozenSamplerDominance.lean) checks this step. Using one shared tape on the diagonal would permit a fair, completely ambiguous bit.

Thus the actual run rejects. The proof did not need a witness giving an inverse of the sampler at each address, or even consistency between guesses made on separate occasions.

### The clocks and the selected path

Only now specify $G$. It receives fixed program texts including its own, the header parameters and $m$ in binary. Supply those genuine copies when forming the main input as in the [shorter question](when-a-shorter-question-finds-a-real-error-on-the-same-clock.md#what-has-to-fit). With hats denoting unary length followed by the word, set

```math
y_m=\widehat G\,\widehat z\,1^{m-|\widehat G|-|\widehat z|}.
```

For a concrete lookup field let $`n=\lfloor\sqrt m\rfloor`$. End $z$ with $`0\,1^{n-1}\,1\,0^{n-1}\,10`$. The first $n$ bits are a table read in reverse order and the unary address is $n-1$. All these fields have computable bits in time polynomial in $`\ell`$. No sampler choice appears in this word.

Guess the mode, generator, anchor list with claimed values, mass floor and translations. Enforce format and sizes. Make **one** query by actually running $p$ on $X(v)$, where the raw word $v$ of length $r$ describes a fixed program asking if there is a defect in the two upper tests with those proposals, and supplies enough unary time to check a guessed defect. It also contains the fixed data to specify the main word, by lengths, **without** writing out its whole table or unary runs. End the inner data of $v$ with $1110$, or with $0110$ in a second convention fixed when specifying $G$. These ignored suffixes have address zero. Accept exactly if the prediction there is zero.

Here are details of the time accounting.

- All random tapes, shifts and counts, the address and seed lengths after thinning, and all numbers of witnesses or generator invocations are bounded by a fixed polynomial in $q$. This includes $w$, $R$, the number of trials and the inverse gaps. The exponentially many pairs of times are addressed by $`O(\ell)`$ bits. No search for a prescribed random tape is run.
- Evaluating a guessed general circuit on a multitape machine needs care. In the existential defect test, guess all gate values for each evaluation. Require an explicitly topological netlist. Verify pins by sorting copies of the wires by origin and comparing against their unique defining values. A fixed number of tapes and merge passes costs $`O((s+\ell)\ell^{O(1)})`$ per evaluation, including its input and name lengths. The values of a legal circuit are forced. Format checks on the generator itself can be performed before calling $p$.
- With all repeated work the data and nondeterministic checking time fit $`(s+\ell)q^{O(1)}=o(r)`$. The two program texts are fixed for the column. The raw auxiliary word and the main one have unary budgets $`r-o(r)`$ and $`m-o(m)`$ respectively. Writing and running the shorter word, with fixed tapes for $p$ and a counter, costs

```math
O_p\big((r^E+2)^k\log(m+2)\big)
=O_p\big(m 2^{-2Cu}\log(m+2)\big)=o(m).
```

The smaller word still grows beyond $a$. The complete verifier and its exponent six are exactly the original ones.

A positive main prediction either gives an immediate error or there is a guess on which the lower prediction is zero. With a correct lower prediction the tests passed, forcing rejection, a contradiction. A negative main prediction with a qualifying sampler admits an honest proposal with no defect. Its positive lower prediction, if any, is a false positive. Otherwise the main word is a false negative. These are genuine alternatives on ordinary clocked inputs. Finding the sampler is **not** an algorithm asserted here.

### What permanent agreement would imply

The power for sampler size is $`s=T^{1/C^2-o(1)}`$. This is also an almost-everywhere conditional sampling lower bound at **each** binary address length $l$. For large $l$ choose

```math
m=2^{\lfloor(l-\lceil l^{7/8}\rceil)/C\rfloor}.
```

The address including the extra binary-mode vector fits $l$ eventually since its overhead is $`O(\ell^{3/4})`$. Ignore any extra address bits. Dropping them in a proposed sampler can only decrease total variation. Use zero tables at finitely many small lengths. Thus there is a specific graph with table printable in $`2^{l+o(l)}`$ time such that, under agreement on just the indicated words, every $`2^{\gamma l}`$-gate sampler for fixed $`0\lt\gamma\lt1/C^2`$ eventually has distance greater than $`1-4\rho`$ in field mode. In bit mode the corresponding bound is $`1/2-4\rho`$. The statement concerns an encoding of the true run. Random *uncoded* records could miss the only important transition, or mostly see a stationary halt.

## Actual lookup and the surviving obstruction

Consider the following fixed two-tape opponent on its own header at any $`k\ge2`$. Scan to the right blank. Return left over the unary time. Cross the terminal $10$ in reverse, count the preceding zeroes on a work tape until the delimiter one, then use this counter to select the corresponding table bit going left. Return that bit. This reader can handle arbitrarily large explicit tables at this interface. It learns the result after $N+2$ even with a perfect forward scan.

On the selected main word it predicts zero. Its history satisfies the sampler hypothesis **without** estimating a runtime from a terminal cut. Indeed the state, positions, scans and earlier visit fields are piecewise constants or $`c+\sigma t`$ for $`\sigma\in\{-1,0,1\}`$ and binary constants $c$. There are only $`\ell^{O(1)}`$ pieces. The header and program texts are fixed, the few length fields use at most polynomially many bits in $`\ell`$, and every other string is a constant run. During the return scan the previous input time is the current position. The work head has one monotone excursion and the rest are stationary visits. The entire halted part through $T$ is included.

To generate an arbitrary extended value $P(x)$, sum each piece's bit values with the tensor products of the digit Lagrange weights. Process digits from least significant to most significant. For the time interval endpoints keep two subtraction borrows. For a requested bit keep the carry or borrow of $`c+\sigma t`$ and retain that bit once reached. Fix the bit position within the row by enumerating its $w$ possible indices and fix unused high digits to zero. Even when a digit straddles time and field bits, try its $A$ values and enforce the specified bits. Sum the weights into each resulting state. This evaluates the exact interpolant in $`q^{O(1)}`$ Boolean gates. Choosing a uniform point gives an exact sampler. Scrambling its addresses or corrupting many outputs is allowed if the stated overlap survives. The old direct record criterion also works on this simple reader.

With the $1110$ trailer every lower answer is one. The honest offer gives a real lower error. With the $0110$ trailer every lower answer is zero and the main word gives an error. These are two different main programs, with identical physical price bounds. One can also put the old [binary decision-tree lookup](an-actual-error-at-the-last-address-of-the-frozen-column.md#fitting-a-linear-number-of-table-bits) first. Use at least two tapes for $G$ and the smaller program and dispatch its one-tape alternative by the initial inner tape count. Skipping two unary-length header fields, the zero gap and the unary inner program length takes linear time with unary counters. The one-tape table solver fits the prior cost $`N+O(m^6)`$ up to a fixed linear scan. The selected branch takes a fixed number of extra monotone scans, so the same digit summation applies.

**Why the oracle is different.** The [recursive summary construction](why-fixing-the-payload-growth-in-advance-can-fail.md#the-query-interface) answers short descriptions using strictly longer tagged addresses. With an unspecified answer in a computation row, local tape tests do not force the right one. For example a program may scan, ask a single query and return its bit. A purported rejecting run using a false zero at a yes address can be perfectly samplable and locally compatible with every ordinary move. Certifying that answer would require the same query or a further proof. It can be longer than the entire shorter input and checking time here. The ordinary argument relies on the transition law at precisely this step. The previous oracle result is about a prescribed payload bound. It does not place the adaptive waiting verifier in deterministic polynomial time for that oracle.

Two consequences use the same upper tests. Even a dishonest passing proposal determines [one legal value on almost all tapes](where-order-is-lost-in-a-replay-of-the-frozen-clock.md#why-coding-the-complete-run-can-ask-for-too-much) at each time. An inverse on most samples with a short extra field pays for [deterministic reconstruction](how-a-tagged-inverse-pays-for-an-indexed-clock-proof.md#from-these-counts-to-the-actual-run).

The unresolved step is to force a good generator, or a discrepancy without one, for a general ordinary run. The claim does not follow just because the program has a short text. Running that text to obtain its samples may take the full time $T$.

## Comparisons and replay

* [Sudan, Trevisan and Vadhan, May 18, 2000 version](https://people.csail.mit.edu/madhu/papers/1999/stv-journ.pdf#page=18), Lemmas 25–28 and Theorems 29 and 34, give the polynomial and binary coding, reconstruction from an evaluation oracle and the univariate list tool. The public input here gives neither an evaluation oracle nor an inverse. Conditioning the curve on one advised point while keeping other marginals uniform allows a **single global count** to control adversarial underreports on an entire batch. Using an assumed general solver to invert at every point would put an additional clock inside the smaller call.
* [Viola, October 4, 2019 version, Theorem 2](https://www.ccs.neu.edu/home/viola/papers/sampling-lower-bounds.pdf#page=3) proves a near-half lower bound for sampling a binary graph with a depth-dependent circuit budget, unconditionally. Here depth is arbitrary, the table is the indicated clocked run and the lower bound is conditional. No general priority claim is made.
* [Coverage and lists](../experiments/check_coverage_of_an_unordered_clock_sampler.py) at `8e828d549` checks $`69{,}904`$ exact censuses, all $512$ affine restrictions in a small thinning and a common three-translation witness for $37$ small events. Over a field of order $256$ a shuffled sampler has distance $`8417/16384`$, $8192$ excess seeds and two candidate curves. Even after ten extra positions were suppressed, the eight separating anchors all yielded the right answer. The eight anchors where the two values coincided left two survivors.
* [The ordinary reader](../experiments/check_coding_a_post_lookup_ordinary_run.py) at `3b51c623d` uses its own $452$-bit header, $E=8$ as an illustrative exponent and $k=2$. All $2048$ matched lookup words passed, $1024$ of each sign. Changing the late address relative to the early one gave both signs of error at $`m=627`$, $`N=23885829429301726030881`$. The test replays every turn after the verified rightward scan and includes the stationary tail through $`(N+2)^2`$ in the coded evaluations. It compares digit summation with $48$ small full expansions. These controls use small deterministic inner programs from the table test, a binary grid for the interpolation and the plain two-tape reader. They do not implement the entire asymptotic proposal checker or a general universal interpreter.
* Lean 4.19 at trust zero checks `census` and `undercount` at `8d18ff6d1` and `averaged`, `union_three`, `draws` and `consistent` at `5403d4b53` with only standard axioms. Use mathlib at `c44e0c8ee`. The coding, probability bounds, defect construction and machine charges are hand proofs.

```sh
python3 -B experiments/check_coverage_of_an_unordered_clock_sampler.py
python3 -B experiments/check_coding_a_post_lookup_ordinary_run.py
lake env lean --trust=0 -DwarningAsError=true lean/FrozenSamplerCensus.lean
lake env lean --trust=0 -DwarningAsError=true lean/FrozenSamplerDominance.lean
```
