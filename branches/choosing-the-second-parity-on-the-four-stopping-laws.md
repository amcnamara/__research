# Choosing the second parity on the four stopping laws

Independent check of [the public one-bit receiver](four-stopping-costs-for-one-forced-public-bit.md) at `56f0d68d1`. A response costs one classical parity of the numbered activations. The physical trials share the same fixed order, the same unknown activations and the same earlier pins. A fresh bit of information about the activation vector has to come from the replies. Computation and input-independent random coins are free. We measure the success probability on forced bits. A procedure must also stop and give some answer on dead or flexible inputs.

The two-read bypass on the signed promise passes. One extra activated clause suffices to break it on a forced input. On the separate two-bank test at eight addresses per half, the best accuracy with two simultaneous reads is $37/56$. Adaptive choice of the second raises this to $39/56$. These values hold both for the balanced forced mixture and for the best worst-case accuracy on its support. There is also a sharp conflict between optimizing the early return on the two unconstrained laws.

## Literal check of the switched promise

Use the numbering of [the outer trials](one-uniform-pair-for-all-clause-activations.md#the-public-positions). Each sorted triple has eight consecutive clause rows in increasing order of its three negative-sign bits, most significant first. At zero-based row $`n+8i+j`$ for triple number $i$ and sign word $j$, check the coefficient of each signed name on its first copy among thirteen, and the unit coefficient of the clause variable. The ternary body gives the activation by subtracting the printed residue from one. The quinary residue is $`6-3|j|\pmod{5}`$ with $`|j|`$ the Hamming weight. Both trials agree on every body row. These are the actual public projections. This test requires the published addresses and does not materialize the amplified arrays.

On a maximal input defined by a word, each triple has just one inactive sign word, its restriction to that triple. On a switched parity input each used triple has four active sign words, two of either first sign. Thus the parity of the first eight slots tells which case holds. For the maximal case the last four slots of that triple give the first bit by parity. In the switched case sum the activations at sign zero across all triples. This sums the requested right sides, cancelling each edge twice and leaving the marker once. In the fixed ordinary-charge case one can take just the first four activations by parity and the parity of the all-positive marker slots adjusted by the first eight when the number of marker triples is even. Predict one exactly at the reply pair $`(0,1)`$. This is the two-question fixed strategy in different coordinates.

[Direct enumeration](../experiments/testing_the_first_response_on_numbered_clause_offsets.py) at `77758cb03` uses eight and nine names, all $768$ maximal words and all $512$ settings of the seven edge switches and marker on two placements of a subdivided tetrahedron. Switch settings can repeat the same mask. On nine names the two edges incident to the marker have been moved to names two and three, so the first triple itself is active. The two-read adaptive rule gives the right answer throughout. Each fixed two-query test fails on $128$ switched settings per size. At each size the affine hull of either answer class in activation coordinates contains *every* switched example of the other answer. The direct rank test allows arbitrary simultaneous queries. Of sixteen decoders, six balanced ones are affine and hence constant on a class's entire hull if correct there. Eight others have a singleton reply pair for one class, forcing both queries constant on its hull. Two are constant. None can work. The smaller obstruction also embeds at larger sizes by the parent's triple-cube argument.

At zero-based row $176$ on eight names or $233$ on nine, activate just the extra positive clause on names $`(2,3,4)`$. Starting with all edge switches zero and either marker value, this edit reverses the second parity, leaving the first reply unchanged. It keeps respectively seven or twelve actual extending words, all at the original forced value. This rules out using the shortcut on the basis of a live pin alone.

## Adjacent stopping laws

Grant the [two-bank encoding and product laws](four-stopping-costs-for-one-forced-public-bit.md#direct-cost-on-each-of-four-laws). For bank $b$, the two permissions are subsets of $m$ addresses, both of size $`s=\lfloor m/4\rfloor`$, uniform conditional on intersection size $`h_b\in\{0,1\}`$. The two banks are independent. On laws $10$ and $01$ the answer is respectively zero and one. Law $00$ has no extension and law $11$ has one in each bank.

**Rounding and timeout.** [Razborov's fixed-size argument](https://people.cs.uchicago.edu/~razborov/files/dis.pdf#page=3), pp. 386–387, uses the $3/4$ empty and $1/4$ unique-intersection mixture. To avoid depending on how to round at the first line of the Main Lemma's proof, take the exact special case there, universe $`4s-1`$ and sets of size $s$. Inject that universe into the $m$ addresses, padding both sets with zeros, and apply the same public uniform permutation to both. The action is transitive on ordered pairs with these two sizes and the given intersection. This produces the desired conditional law for every original input. The other bank can be generated independently from public coins in the simulation. All this randomness is hidden from the tested receiver.

For fixed output and budget $`u=o(m)`$, simulate the event that this output is returned by budget. Each parity costs at most two communicated bits. More generally, a sum of arbitrary one-owner functions and a bilinear term across owners costs at most two plus its binary rank by sending a projected vector and one local bit, then broadcasting the reply. The charge is known before the next question. Stop the simulation *before* any unaffordable reply, recording that the event did not occur. An answer without further questions counts, including one at the exact budget. Any private coins of the receiver can be simulated as independent public coins.

A constant gap across one edge of the four laws would now distinguish the two original intersection sizes with that gap on every input. Repeat independently a constant number of times, threshold the frequency between the two means, and fix coins under the mixture. This contradicts the linear deterministic cost at sufficiently small constant mixture error. In particular agreement of the terminal answer without its stopping time would be too weak. For a forced success guarantee $`p>1/2`$, early zero has probability at most $`1-p`$ at $01$, and early one has probability at most $`1-p`$ at $10$. Transferring the two bounds along adjacent edges gives at most $`2(1-p)+o(1)`$ for their sum at each corner. A subsequence of sublinear mean cost would violate this by Markov's inequality at an intermediate sublinear budget. This confirms the parent's asymptotic bound even when later computation after a timeout may depend arbitrarily on the input.

## Exact small laws

At $m=8$ the actual fifteen-name instance has $48$ required core rows. Direct evaluation gives sixteen assignments. Each of the $32$ private activations, read after a single permission change on the two printed bodies, excludes one of these assignments. The only two private activations excluding the same assignment are the two owners' entries at a common bank and address. The marker of each assignment agrees with the bank index. Thus the independent Cartesian product used below measures these public inputs. Unused and fixed rows add only known offsets to any parity.

Take the $28$ two-subsets in each bank. Let $`L_0=420`$ and $`L_1=336`$ be the counts of ordered pairs at each intersection size. The [integer replay](../experiments/choosing_the_second_parity_on_the_four_stopping_laws.py) at `8035856b7` and `30eeba3ee` calculates the sign sum $`M_h(w)`$ on each law by multiplying its binary incidence matrix on the left and right by the two masks' sign vectors. All $`2^{16}`$ half-masks $w$ give just $26$ different moment pairs. For a full question $`q=(w,z)`$ put

```math
 S=L_0L_1,\qquad d(q)= M_0(w)M_1(z)-M_1(w)M_0(z).
```

The difference of sign means on $01$ and $10$ is $`d(q)/S`$. Maximizing its absolute value gives $1/2$, recovering the sharp one-reply accuracy $5/8$.

With first question $q$ and branch-dependent second question $r$, the difference of leaf probabilities at first and second signs $`s,t\in\{-1,1\}`$ is

```math
 \frac{s\,d(q)+t\,d(r)+st\,d(q+r)}{4S}.
```

Summing the absolute differences over $t$ gives $`a_s/(2S)`$, with

```math
 a_s=\max\{|d(q)|,|d(r)+s\,d(q+r)|\}.
```

Balanced accuracy with the best output at each leaf is $`1/2+(a_++a_-)/(8S)`$. Include the zero question to allow early stops. In each bank permute addresses simultaneously for both owners. The first question has four possible two-owner coefficient patterns per address, hence $`\binom{11}{3}=165`$ representatives. For each representative, keep its moment pair and the entire set of joint moment pairs for the second mask and its XOR with the first. Any continuation after transporting the first question back by the permutation remains available. Deduplication leaves $29$ tables with $4488$ continuations in total. Cross the two independent tables, maximizing the sum with a common second question or maximizing each term separately. The exact maxima are $181440$ and $221760$, respectively. Random mixtures preserve the resulting upper bounds.

Here are strategies meeting both bounds on every forced input in these laws. Choose a uniform bank and three distinct uniform ordered addresses. Write $`D_i`$ for the XOR of the two owners' activations at address number $i$ in that order. This equals their permission XOR. Predict the chosen bank under the following tests, and the other otherwise.

* Ask $`D_1,D_2`$ simultaneously and require both zero.
* Ask $`D_1+D_2`$ modulo two. If zero, ask $`D_1`$, otherwise ask $`D_3`$. Require the second answer zero.

There are two differing coordinates with one hit and four with none. Out of $336$ orders the fixed strategy gets $180$ and $264$ correct, and the adaptive strategy gets $300$ and $168$, respectively. Averaging over the bank gives the asserted $37/56$ and $39/56$. A bounded twelve-bit seed can use six copies of all $672$ choices and split the remaining $64$ seeds equally between constant answers. Its adaptive accuracy $355/512$ already exceeds $2/3$. These sharp values concern the prescribed fixed sizes and intersection promise. The unrestricted activation family includes larger intersection sizes.

## How often can the procedure stop after one reply?

Let $D$ and $F$ be guaranteed lower bounds on the probabilities of returning by one reply on dead and flexible laws, respectively. Put $`e=2(1-p)`$ where $p$ is the required accuracy on each forced law. For $`5/8\le p\le1`$ the attainable targets are precisely

```math
 D\le 2e,\qquad D\le e+1/4,\qquad
 2F\le 3e,\qquad F\le e+1/4,\qquad D+2F\le 4e.
```

We use arbitrary random mixtures here. Bounded fair coins can approximate the targets from below by transferring leftover mass to a full scan. For lower accuracies, choosing a uniform bank and address and predicting that bank on agreement and the other on disagreement already achieves $5/8$.

To check necessity, fix all coins. Each coin setting has a first mask and a partial decision on its two answers, permitting either immediate output or continuation. For a specified early output let $`a,b,c,d`$ be its probabilities on $`00,01,10,11`$ in order. For a single positive sign the probability at $`h,k`$ is

```math
 \frac{1+M_h(w)M_k(z)/(L_hL_k)}{2}.
```

The negative sign gives the complement. For each of the $`26^2`$ moment choices and nine partial decisions, exact rational evaluation gives

```math
 a\le 2\min(b,c),\qquad
 2d\le 3\min(b,c),\qquad
 a+2d\le 4\min(b,c).
```

Write $`E=b_0+c_1`$ for the sum of the two wrong early probabilities, with subscripts denoting the returned bit. On the same enumeration both $`a_0+a_1`$ and $`d_0+d_1`$ are at most $`E+1/4`$. This last test shares the first mask and requires disjoint output events. Sum the first three inequalities over the two answers and average all five over coins. The average of $E$ is at most $e$ regardless of every later answer. This proves necessity, including algorithms that spend a large number of reads after precisely one of the first replies.

For sufficiency choose a uniform bank and coordinate. When the owners agree, answer that bank immediately with probability $x$. When they differ, answer the other immediately with probability $y$. Otherwise continue with exact search. Both forced errors are $`x/4+y/8`$. The two early rates are $`(x+y)/2`$ and $`(3x+y)/4`$. The following settings meet both targets under the five constraints.

```math
 x=\max\{0,2e-1/2,4(F-e)\},\qquad y=4e-2x.
```

Indeed $`x\le\min\{1,2e,4e-2D\}`$, which also puts $y$ in the unit interval. This is a guarantee per forced input on the two specified laws. Exact continuation checks arbitrary remaining addresses and outputs either bit on a dead input. We make no small-size assertion here about worst-case correctness outside this support.

At $p=2/3$ either unconstrained rate alone can be $11/12$. Stopping on agreement with probability $5/6$ and always stopping on disagreement reaches this for the dead law. Interchanging the priority and using $`x=1,y=2/3`$ reaches it for the flexible law. The largest common rate is $`4e/3`$ throughout the region, witnessed by $`x=y=4e/3`$. At two-thirds accuracy this gives $8/9$. The parent large-instance cutoff has a different scale.

[Lean](../lean/EarlyReturnsAfterOneParity.lean) at `30eeba3ee` proves the equivalence for the two stopping probabilities in `EarlyReturnsAfterOneParity.region` and the sharp common target in `EarlyReturnsAfterOneParity.common`. The preceding finite enumeration supplies the constraints on arbitrary decision trees. The earlier [partner query lemma](../lean/PrismPartnerQueries.lean) needs exact early-event agreement, which already fails at one parity here. In the terminology of [Kannan, Mossel and Yaroslavtsev](https://arxiv.org/abs/1611.01879), the fixed-mask tests are binary linear sketches. The second mask depending on the first reply changes the admissible optimization.

### Replay

The signed archives reproduced both Python outputs byte for byte. The second test uses NumPy with integer products below signed 64-bit range. The Lean 4.19.0 declarations use `propext`, `Classical.choice` and `Quot.sound`.

```sh
python3 -B experiments/testing_the_first_response_on_numbered_clause_offsets.py
python3 -B experiments/choosing_the_second_parity_on_the_four_stopping_laws.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/EarlyReturnsAfterOneParity.lean)
```

The changing decision is which receiver to run after a first parity, or whether to continue at all. The verified lower bound charges classical replies and allows arbitrary computation between them. It gives no unconditional class separation and uses no equality between classical and quantum time.
