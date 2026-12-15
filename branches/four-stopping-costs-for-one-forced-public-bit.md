# Four stopping costs for one forced public bit

On the exact planted and maximal masks behind the [common slack bound](placing-the-forced-trial-inside-a-common-affine-restriction.md), a receiver can pick the right bit in **two** adaptive parities of the public clause activations. With no adaptations, two suffice for fixed charges and three are necessary and sufficient when literal signs can switch. This answers the choice question on that comparison even when computing a list of slacks for true inputs would be expensive.

For **arbitrary** public activations, even choosing one bit requires a cubic number of adaptive parity reads in the worst case. The bound holds in expectation on each of four explicit input distributions, including the one with no witness and the one where either answer works. One randomized parity of *products* can handle the new hard examples. We price its use of both sets of permissions and show a sharp tradeoff with the number of reads.

## Access and promise

Use the [fixed pair](one-uniform-pair-for-all-clause-activations.md#the-public-positions) and the [ordered public offsets](reading-one-forced-bit-through-private-demand-blocks.md#public-data-clock-and-comparison). On $n$ Boolean names there are $`M=8\binom n3`$ distinct signed clause slots. The activation of a slot is one when required. Its permission is the complement. Converting either parity convention costs only a known offset. Each activation changes one prescribed ternary right side. The other trial changes the queried pin. The left matrices, sizes, earlier bits and queried position are known. No earlier description of the unknown activation vector, lift or witness is supplied.

The access count charges any parity of any chosen subset of the $M$ activation bits as one classical reply. Choice of subset is free and may depend on earlier replies. This includes single-bit access and arbitrary precomputation independent of the activations. A parity on the two trial encodings also reduces to such a query when every varying printed bit is a unary function of one activation. An input-dependent preprocessing table must pay for its reads. We count classical replies. Coherent access to all addresses and free input-dependent summaries of the formula would change the experiment.

Return an extending bit with probability at least $p$ when precisely one arm is live, for fixed $`1/2\lt p\le1`$. Return a bit and stop also when both or neither are live. We take the next position after a public history. The lower bound already applies with empty history. Reading all slots once and using exhaustive search gives the matching general query upper with exponential time. The two families used below have their own polynomial-time receivers.

## An exact bypass on the earlier obstruction

Initially query name one. Use the following union of promised inputs.

* A **maximal** input activates every triple clause satisfied by a word. It forces that entire word since every other word falsifies a clause this word satisfies.
* A **planted** input has the [subdivided graph predicates](common-signs-after-exposing-the-planted-edges.md#which-rows-and-columns) with either marker sign. The ordinary vertices impose a parity on incident edges. The root includes the marker and its two incident edges. The four violating assignments at each vertex give four active proper clauses. Each edge appears twice and the marker once. Thus the marker is the sum of the requested parities modulo two. Setting every edge to its switch value and the marker to the required bit satisfies the input. This includes the [fixed-charge version](tiny-shifts-on-the-planted-public-activation-rows.md#statement-and-public-input), where ordinary vertices ask for zero.

Use three potential queries.

1. Let $T$ be the XOR of the eight activations on the first three names. A maximal input gives one, from seven active clauses. A planted input gives zero, from either zero or four.
2. If $`T=1`$, take the XOR of the four activations on that triple with a negative first literal. The answer is the marker.
3. If $`T=0`$, take the XOR of every all-positive activation in the whole alphabet. A predicate contributes one precisely when its all-zero assignment violates it. This returns the requested sum, using no graph or placement data.

This uses two queries, or three simultaneously. For fixed charges, write $L$ for the second query, $F$ for the XOR of all-positive activations involving the marker, and $`c=\binom{n-1}2\bmod 2`$. Ask just the following two simultaneous parities. Return one exactly at the displayed pair.

```math
          \left(T+L,\ F+(1+c)T\right)=(0,1).
```

On a maximal input with marker one all those positive clauses are active. With marker zero the first response is one. On a planted input $`L=0`$, as each used triple has two violating words of either first sign. Only the root contributes to $F$, and the fixed ordinary requests vanish.

For the lower bound take the XOR of eight maximal masks, varying just three names and fixing the rest. For a slot missing a varied name the contributions cancel in pairs. At every sign on those three names seven of the eight masks activate it. Thus the resulting vector toggles precisely all eight slots of that triple.

One affine parity computing the marker on the maximal inputs must annihilate this vector, even if the marker varies. Yet reversing the root request alone changes exactly this vector at the root and reverses the answer. This rules out one deterministic query. For two simultaneous replies, a balanced decoder of the two bits is affine. A nonconstant unbalanced decoder has a singleton color. Every maximal word at that marker value must give the same pair of replies. Each query therefore annihilates the eight-slot vector of **any triple away from the marker**. Switch one planted edge incident to the root and reverse the requested marker together. The root predicate stays fixed, one ordinary predicate reverses, and the forced answer changes. This rules out two simultaneous queries on the signed union.

These parity counts are for the choice only. Without this family promise, one can scan the public rows and intersect the allowed words on each triple. Whenever every constrained triple allows a singleton or a complete parity class, write its point equations or its parity equation. Solve with each trial and the history by binary elimination. This recovers a verified word on every live arm of this larger family. It also handles dead and flexible prefixes. The decision never calls a common slack evaluator.

## Two independent sets of permission slots

We next construct a different subclass of the very same fixed public interface. For an arbitrary history of length $h$, choose $`k\ge2`$ with

```math
 n=h+10k-5+d,\qquad 0\le d\lt10,\qquad m=k^3.
```

The next name is the marker. Use three lists of flags of lengths $`2k,k,k`$, and a copy of the first list. Require exactly one choice in each of the three lists. Each first-list flag fixes its copy both ways. Its half of the list forces the marker $b$. Fix the last $d$ unused bits to zero.

For a list of length $s$ use $`s-2`$ prefix flags. Start with the first flag. At each intermediate flag exclude a simultaneous hit with the old prefix, and make the next prefix their OR by both implications and the converse. Require the last flag and final prefix to differ. Short clauses use all signs of the necessary distinct spare names to reach arity three. Each word on the original names satisfies the resulting conjunction exactly when it satisfied the short clause, regardless of how the spare bits were chosen. The selector part uses $`6k`$ names including copies, the prefixes $`4k-6`$, the marker one. The earlier history is imposed by pins.

Within either half $b$ there are $m$ possible addresses $j$, one for each triple of chosen flags. Give Alice the proper slot with all three corresponding literals negative. Give Bob the slot obtained by using the copy of the first flag instead. Each bank has one vector of permissions per half, denoted by $`A_b,B_b`$. These $`4m`$ slots are distinct. No fixed row collides with them. The two-flag exclusions involve the same list, copy relations involve both copies, marker implications use the marker, and prefix equations involve prefix names. Padding the final unary requirements retains the unused name.

Once the public history and three choices are given, all other bits are forced. Each private clause forbids exactly its own triple. Consequently the number of extensions at bit $b$ is exactly

```math
                 \lvert A_b\cap B_b\rvert .
```

Here sets stand for their membership vectors. This is a polynomial-time alternative receiver. Validate the fixed slots and absence of any other actives outside the banks, scan the paired permissions and choose any present address. Compute every original bit including the prefix flags, and check the public projections. Reject a malformed layout as outside this family. Both this procedure and the preceding affine test may be run on every input. If neither recognizes the input, the polynomial procedure declines. Adding exhaustive search removes the decline at the expense of the time bound.

## Direct cost on each of four laws

We allow even the following larger class of binary replies. Concatenate the two halves held by each owner into $A$ and $B$. A question may read

```math
        f(A)+g(B)+A^\top R B \pmod 2
```

for arbitrary functions $f$ and $g$ and a binary matrix $R$ chosen from the public data and transcript. Its communication charge is $`2+\rho`$ where $`\rho=\mathrm{rank}_{\mathbb F_2} R`$. Indeed factor $R$ into two matrices of inner dimension $`\rho`$. Alice sends the first projected vector and her local bit. Bob computes the reply and broadcasts it. No bound on the private computation is needed. A parity of any number of actual activation or permission bits has $`\rho=0`$.

Independently in each half, take two uniform subsets of size $`\lfloor m/4\rfloor`$, conditioned on their intersection size being zero or one. These two laws per half give the four product laws

```math
 00\quad\text{dead},\qquad 10\quad\text{only zero},\qquad
 01\quad\text{only one},\qquad 11\quad\text{flexible}.
```

The input weight and all four bank weights agree across the laws. Write $C$ for the total charge to stopping. For every budget $`u=o(m)`$, **on each of the four laws separately**,

```math
       \Pr[C\le u]\ \le\ 2(1-p)+o(1). \qquad (1)
```

To see this, fix one output event, say returning zero by the budget. Its probability changes by $`o(1)`$ across any edge of this square. Otherwise a two-party protocol distinguishes the empty and single-intersection cases for one pair with constant separation of event probabilities. Put that pair into the changing half, after a fresh uniform common permutation of its $m$ positions. Generate the other half independently at the prescribed law using public randomness. The receiver sees only the resulting public problem, with independent internal coins. Truncate before the next reply would exceed the budget and treat no answer as absence of the event.

For any fixed challenging pair with the prescribed sizes, the permutation makes the conditional class uniform. Repeat independently, thresholding between the two class means. A constant number of repeats suffices for any sufficiently small fixed error when there is constant separation. The sign and threshold can be hardwired. Fixing the coins for the weighted distribution would give a deterministic protocol with that small distributional error using $`o(m)`$ bits. This contradicts [Razborov, Theoretical Computer Science 106 (1992), Section 2, pp. 386–387](https://people.cs.uchicago.edu/~razborov/files/dis.pdf#page=2). More precisely, **ESTABLISHED**, their theorem gives linear deterministic communication for sufficiently small error under the three-quarter empty, one-quarter single-hit mixture of these two fixed-size laws. This is the external mathematical dependency. In particular no hardness of recovering a full intersection index is needed.

The same argument holds for returning one early. On law 01, early zero has probability at most $`1-p`$. On 10, early one has probability at most $`1-p`$. Transport each inequality to any desired corner. The distances from this corner to 01 and 10 sum to two. If each event probability varies by at most $`\eta`$ across an edge then early return has mass at most $`2(1-p+\eta)`$. This proves (1) even though the two equal-label laws allow either bit. The argument also works for a fixed success requirement in expectation on each separate single-hit law.

Every one of the four mean charges is $`\Omega(m)`$. Otherwise on a subsequence of sublinear mean, a budget $`\lceil\sqrt{m(1+\mathbb E C)}\rceil`$ would finish with probability tending to one by Markov's inequality. The early mass bound is sharp. With probability $`2(1-p)`$ guess a fair bit without reading, otherwise scan exactly. One can approximate the mixing probability from below with bounded fair coins. The scan needs no family-specific information to attain the same query upper if computation after reading the mask is unrestricted.

For arbitrary parities this yields $`\Theta(n^3)`$ expected reads in each of the four laws when $`n-h=\Theta(n)`$. More generally the hard length is $`\Theta((n-h)^3)`$. The result charges information from the input. It makes no superpolynomial time claim.

## How one reply escapes

Grant a parity of the products of paired permissions. With one fair coin choose a half $b$ and with $m$ additional fair bits choose a uniform subset $S$. Return $b$ if

```math
                    \sum_{j\in S} A_{bj}B_{bj}=1\pmod 2,
```

and the other bit otherwise. An empty half always returns the other bit. In a live half, toggling a fixed surviving address bijects the two parity outcomes. Thus every forced input in the recognized bank family has success exactly $`3/4`$, even with multiple hits. If each half has at most one hit, asking about all addresses of half zero already answers the forced choice deterministically.

The mixed matrix in the displayed test is diagonal on the selected positions, of rank $`|S|`$. If rank per probe is capped at $`t\ge1`$, split the sum into groups of at most $t$ positions. One may ask these simultaneously and XOR the replies. For $`t=0`$, scan the separate bits. At success $`2/3`$ the optimum expected number of queries on each of the four laws, subject to the worst-case forced guarantee on the bank family, is therefore

```math
                   \Theta\!\left(\left\lceil\frac{m}{t+1}\right\rceil\right).
```

For the lower bound, (1) also forces a positive probability of at least one query. This handles $`t\ge m`$. The upper assumes the promised layout when choosing a single query. Recognizing it and evaluating the mixed products from the actual dense mask uses a full scan. Even a single coherent query to an oracle for *all* subset parities would be a different model. A phase query on a uniform superposition of all masks followed by Hadamards returns the entire activation string. Supplying that oracle and its $M$ address qubits has a cost of its own.

### Costs and prior comparison

Constructing the sparse outer rows, recovering all individual activation bits and checking a word require $`O(n^3)`$ operations on indexed words of logarithmic length with streamed bit access. Grouping by the known triple list takes the same bound. Binary elimination on $`O(n^3)`$ equations of width $n$ takes at most $`O(n^5)`$ bit additions. The Python controls use large integer masks and allow $`O(n^6\log n)`$ bit work, including repeated extraction and addressing. On the full amplified presentation, charge the earlier deterministic template construction and checking of the supplied arrays, and use the prescribed row addresses. The small tests use the actual public outer projections. They do not build the amplified arrays. There is no acquisition claim for independently scrambled arrays.

Search terms included randomized parity decision trees, communication of split CNF satisfiability, unique set disjointness and sparsification. [Twigg, 2006 thesis, Lemma 3.4.8](https://www.cs.ox.ac.uk/people/andy.twigg/pubs/2006-thesis.pdf#page=48) uses membership clauses to decide satisfiability of a union. [Dell and van Melkebeek, STOC 2010](https://pages.cs.wisc.edu/~dieter/Papers/sparsification-stoc.pdf) concern compressing an input with an additional computationally unbounded party. Neither decision criterion alone forces a correct **sign** when dead inputs permit both answers. The fixed-size theorem above changed the test to four product laws with equal bank sizes and an observable early reply on each. The [local measured stopping argument](../lean/PrismPartnerQueries.lean) starts with agreement of early events. Here agreement needs a simulation from the native slots. We do not assert priority for communication or polynomial fingerprinting methods.

## Verification

* [Two direct parities](../experiments/two_direct_parity_reads_on_planted_and_maximal_trials.py) at `db1e5daef` checks all 256 maximal inputs and all 256 edge-switch and marker settings of an eight-name example. On each it reconstructs and verifies a whole word and checks that the other pin fails. The fixed two-query nonadaptive reader fails on 128 switched trials. Seventy cube sums and every paired root edit agree with the impossibility argument.
* [The two banks](../experiments/forced_public_choices_in_two_activation_halves.py) and [their replay](../experiments/check_four_stopping_laws_on_disjoint_activations.py) at `1e32786f4` verify the four outcomes on 15, 24, 27 and 35 names, with histories of lengths 0, 3, 1 and 0. The trial sizes per prime are 3,835, 16,504, 23,751 and 52,815 equations. The replay rejects changed pins, differing bodies and a missing core row. On 15 names all 32 private slots exclude their own unique address and nothing else in the fixed part. Each of sixteen tests with one through eight hits on either side returns the correct sign on 384 of 512 equally likely choices. Using the all-address parity fails on even nonzero sizes.
* [Lean](../lean/FourActivationClocks.lean) at `ae61f139d` checks the four tail inequalities under the event variation hypothesis, the sharp mixing arithmetic and the one-eighth separation if even one law finishes with probability at least eleven twelfths at accuracy two thirds. The three declarations passed at trust zero with `propext`, `Classical.choice` and `Quot.sound`. The distributional transfer is a mathematical argument.

At $`k=2`$ there are 420 disjoint pairs and 336 one-hit pairs in each half, giving 571,536 joint inputs. One ordinary parity read has sharp accuracy **five eighths** on the equally likely forced laws. To verify this, transform each of the two 16-bit incidence tables by the unnormalized Walsh transform. A half-mask has two moments, its sums of signs over the two laws, and only 26 distinct pairs occur. For two such pairs $`(x,y),(u,v)`$, the absolute difference of sign expectations on 10 and 01 is $`|xv-yu|/(420\cdot336)`$. The maximum numerator in the replay is 70,560 across all $`2^{32}`$ two-half choices. A bit with this expectation gap has optimal balanced success one half plus one quarter of the gap. Randomization cannot improve the average. Choose a random half and coordinate. Predict that half if its two permission bits agree. A single-hit pair differs on two coordinates and a disjoint pair on four, giving ten correct outcomes in sixteen on every forced input in these laws.

The clean signed archives passed

```sh
python3 -B experiments/two_direct_parity_reads_on_planted_and_maximal_trials.py
python3 -B experiments/check_four_stopping_laws_on_disjoint_activations.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/FourActivationClocks.lean)
```

No common slack functions were given to either receiver. A uniform polynomial-time extending choice on arbitrary formulas would still give SAT search by advancing the prefix and verifying the result. A cubic input cost is polynomial and compatible with that goal. Neither unrestricted SAT nor the conditional objective assuming $P=BQP$ follows.
