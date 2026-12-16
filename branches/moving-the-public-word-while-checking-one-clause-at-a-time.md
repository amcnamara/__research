# Moving the public word while checking one clause at a time

December 16, 2026. QBIAS, family 947. On the [four-site reduction](when-four-site-switches-carry-the-entire-forced-sign-problem.md), can a reader start at the obvious solution and orient the forced sign by local changes of the word? The original rings admit a cheap moving defect. We change the links while preserving the four-site promise, the count mechanism, the reduction and the occurrence bound.

## Two different prices

Use one fixed register of $N$ source bits. Start it at the public all-inactive solution, or anywhere supported on the all-inactive modes. In the original signs either constant word works. A move has zero matrix blocks between words at Hamming distance greater than $k$. The intervening calculations on work can use the entire input, including the active affine rows and the mask. Moves may be coherent and may put different update locations in superposition. Use a bounded clock on all histories. A verified reader scores the sign of its final word **in this register** after testing the signed formula and active rows. On failure it answers fairly. Writing a new answer into this register at the end counts as movement too.

Consider one test of a uniformly sampled printed signed clause, padding to the next power of two with always passing choices. We count both members of each simultaneous-negation pair separately. We get the following for $`1\le k\le L/8`$, where $`L=\Theta(\sqrt N)`$ below.

**Unmeasured exposure.** Even for a fully coherent circuit with **no probes**, sum over moves the chance a fresh test would fail just before that move. Each summand is on the undisturbed circuit up to that instant. Conditional on the original forced law of the new print, if the verified advantage is $p$, this sum in expectation is at least
```math
 \Omega(L/k)\left(p-2^{-\Omega(L)}\right).
```
This is a sum of probabilities, possibly much greater than one. It also applies to the reverse traversal of these same states when running the exact inverse of a unitary circuit.
**Recorded tests.** Actually make one fresh test before each move, keeping its answer in an immutable orthogonal record. All later gates can depend on past results. If only paths with **no failed test** may claim a verified answer, the conditional advantage is at most $`\exp(-\Omega(L/k))`$. The estimate still holds allowing a sufficiently small constant times $`L/k`$ failures.

There is a converse on an explicit subfamily. From the signed clauses alone, a matching calculation, an affine solve and local moves give advantage at least $`\exp(-O(L/k))`$ under the no-failure rule. The sum in the first test is $`O(L/k)`$. In particular the transition to an inverse-polynomial advantage here occurs at order $`\sqrt N/\log N`$ sites per move. Uncomputing each probe immediately permits **constant** conditional advantage on this subfamily with single-site moves. We include arbitrary renaming and literal gauge changes in this test.

These prices are for actual data movement, with separate charges for the rest of the circuit. They do not exclude a direct signed response, regular coherent calls that erase their reports, or nonlocal gates on the original sites. In particular a local operation after affine elimination in [the single-slope construction](the-cost-of-using-only-clause-reflections-at-the-supplied-hash.md) can change many original positions. The [earlier moving-test simulation](simulating-moving-clause-tests-after-eliminating-the-public-hash.md) has a different restriction on the intervening gates.

## A public network with an expensive middle

Take the public conflict graph on $`M\ge3`$ vertices, with $E$ edges. Suppose it has a unique maximum independent set of size $`K\ge M/7`$. This holds in the previous reduction on every old singleton since each table has at most seven records. Put
```math
 s=\lceil\sqrt M\rceil,\qquad L=8s^2,\qquad T=L-M.
```

At **each vertex** use a copy of the following directed network. Use the eight directed ports at each point of the square torus of side $s$. Their moves are the two shears
```math
 (x,y)\mapsto(x+2y,y),\qquad (x,y)\mapsto(x,2x+y),
```
the same two with one added to the changed coordinate, and all four inverses in that order. On these $L$ ports take the directed successor cycle of length eight at each point, and the matching to the reverse port at the destination. The latter contributes both directions. Keep multiplicities even when the torus has loops. The reverse port is four labels away modulo eight and is never the local successor.

Replace each port $i$ by three pairs of sites $`U_i,V_i,W_i`$. Use arcs $`U_i\to V_i\to W_i`$ and $`W_i\to U_j`$ for each successor or match $`i\to j`$. For each of the $`4L`$ arcs, with tail pair $`(a,b)`$ and head pair $`(c,d)`$, use a private hub $y$ and the same eight signed clauses as before,
```math
 [a=b=y]\lor [c=1-d=y].
```
A pair is active when its two values disagree. On an arc from active to inactive at least one signed clause fails, whatever the hub. The network is strongly connected by the connected torus graph and the directed cycles. All pairs at a given vertex therefore have the same mode in a solution.

Use distinct $`V_i`$ pairs at this vertex for $T$ rewards and its incidence ports, with any remaining pairs unused externally. Print the [same rewards and priority connections](when-four-site-switches-carry-the-entire-forced-sign-problem.md#a-switch-for-each-port). The number of individual rows is $R$. With $P$ the least power of two at least $R$,
```math
 N=10LM+MT+E\le11LM,\qquad
 R=32LM+2MT+10E,\qquad P\le70LM.
```
The $`U,W`$ sites have twelve occurrences, the $V$ sites at most fourteen and all other sites at most ten.

All solutions are again disjoint products indexed by independent sets $I$. Each pair collects its outgoing hubs in mode zero and its incoming hubs in mode one. The $`U,W`$ pairs get one or two, the $V$ pairs get one internally and at most one externally. Thus the parts have sizes $`1,3,4`$ and the dimension is $`3LM+T|I|`$. Outside the product for the unique maximum, the fraction of solutions is at most
```math
 2^{M-T}=2^{2M-L}\le 2^{-3L/4}\le 2^{-\sqrt N/2}.
```
This proves the same promise. For the table graphs, replace the public predicted dimension by $`3LM+TK`$ in the [width calculation](when-four-site-switches-carry-the-entire-forced-sign-problem.md#a-bounded-proposal-with-no-unknown-parameter). The error estimate there still applies since $`T\ge3M`$. Thus using these particular network prints on the old singletons still suffices for the whole reduction.

### From a changed word to a failed row

Grant [Hoory, Linial and Wigderson, Construction 8.1 and Theorem 8.2](https://www.cs.swarthmore.edu/~brody/cs49/f15/docs/expanders.pdf#page=65) on the Margulis–Gabber–Galil graph. The second adjacency eigenvalue is at most $`5\sqrt2`$. A set of $x$ torus points with at least a fifth of the points outside therefore has at least $`(8-5\sqrt2)x/5`$ directed incidences leaving it, by applying the gap to the centered indicator.

If a set of ports has size between $`L/4`$ and $`3L/4`$, at least $`L/4096`$ directed successor or matching arcs leave it. Indeed if $`L/4096`$ or more points have mixed port sets, each gives a departing successor. Otherwise at least $`L/40`$ points are full and at least $`L/40`$ are empty. From the full set subtract the at most $`8L/4096`$ incidences to mixed points from the preceding gap estimate. More than $`L/4096`$ reach empty points.

For a word $x$ let $`z_v(x)`$ count active $`V_i`$ pairs at vertex $v$, and let $`p(x)`$ be the fraction of failed signed rows out of $P$. If any $`z_v(x)`$ is in the middle interval, each departing arc of its active ports yields a directed path
```math
 V_i\to W_i\to U_j\to V_j
```
containing an active-to-inactive step. No network arc is used more than twice in this accounting. Consequently $`p(x)\ge L/(8192P)`$.

Use the progress function
```math
 S(x)=\sum_v\min\{L/4,\max(0,z_v(x)-3L/8)\}.
```
It starts at zero and equals $`D=KL/4`$ throughout the useful product. Any allowed move from $x$ to $y$ has $`S(y)-S(x)\le k`$. A positive increase needs some count already in the middle at $x$, since $`k\le L/8`$. Thus for every nonzero block of a move,
```math
 S(y)\le S(x)+B p(x),\qquad B=8192Pk/L,\qquad
 D/B=\Omega(L/k). \qquad (1)
```

## Moving probability without measuring the word

The [Traversal Lemma of Gharibian and Sikora, Lemma 4.2](https://arxiv.org/pdf/1409.3182#page=10) charges overlap at some intermediate time given near transfer of a state between orthogonal sectors. We need a small final probability, its full cost over all times, and a bound on stopped records. Use [Aaronson's flow theory, Theorem 3](https://arxiv.org/pdf/quant-ph/0408035#page=11) to transport the two one-time measurement laws across each move. We use only support, so here is the elementary step.

For any set of output words project onto their union with **all** work, and let the neighborhood consist of input words with a nonzero block to at least one of these outputs. The projected operator is unchanged by restricting its input to the neighborhood. It is contractive, so the output mass there is at most the neighborhood input mass. Finite max-flow gives a coupling of the input and output word laws supported on the permitted transitions. One can keep all work by isometries, including discarded registers in an environment. The argument applies also to subnormalized inputs. These couplings are for inequalities on marginals. The circuit never reads a sequence of measured words.

Sum (1) under each coupling and telescope. Without any actual probes, the expected final progress is at most $`B\sum_t\mathbb E p(x_t)`$ where $`x_t`$ is the pre-move word law at time $t$. Multiplying by the probability of reaching the useful product is necessary when using $D$ as the final progress lower bound. For an exact unitary return along reversed states, the same pre-move sum changes only by the last minus the first failure probability. In particular it agrees on passing endpoints.

### Retained records

Record an independent test before each move. Equivalently prepare fresh random row bits coherently, write the failure flag to a protected qubit and allow all subsequent operations to be controlled by it without mixing its values. Row choices may also be used. There is no assumption of computational basis states on the word register. If a round halts the trial, retain its reports and leave it fixed thereafter, omitting both probes and moves on that branch.

Let $F$ be the running number of failures. For every $`\lambda\gt0`$ put $`\eta=(1-e^{-\lambda})/B`$. The quantity
```math
 \mathbb E\exp(\eta S-\lambda F)
```
cannot increase over a step. In fact, within each past record the fresh test is diagonal on words. After weighting the two new branches by $`1,e^{-\lambda}`$, the total input mass for the following transport, per word $x$, is multiplied by $`1-(1-e^{-\lambda})p(x)`$. Use the coupling **separately on each child**, retaining the work and adding the resulting weighted couplings. Each output progress is at most $`S(x)+B p(x)`$ by (1), and
```math
 (1-(1-e^{-\lambda})p(x))\exp(\eta B p(x))\le1.
```
This proves the assertion including arbitrary feedback on all recorded answers. A stopped branch makes no change. Starting at zero therefore gives
```math
 \Pr[\text{useful product and }F\le h]\le
 \exp(\lambda h-(1-e^{-\lambda})D/B). \qquad (2)
```
Take $`\lambda=1`$ and, for example, $`h\le D/(4B)`$. This bound concerns the **joint** event and retains the probability of every attempted history. A polynomial number of fresh restarts can be charged by addition.

### The actual force correction

Use the supplied history for this print, with $`q=2^{\lceil\log_2(N+2)\rceil}`$. At a given width let $`\mu`$ be the expected number of survivors. The chance of both forcing and an available word outside the useful product is at most
```math
 \min(2^{M-T}\mu,6/\mu)\le\sqrt6\,2^{(M-T)/2}.
```
Use the exceptional count for the first bound and the [ordinary force estimate](when-four-site-switches-carry-the-entire-forced-sign-problem.md#forcing-exceptional-words-and-a-change-of-width) for the second. After averaging widths divide by at least $`3/(32q)`$. This costs only $`2^{-\Omega(L)}`$. Equations (1) and (2) apply at each history including its polarity, so they give the two stated estimates conditional on forcing. The bounds allow a procedure to use even the optimum modes as advice. It must still move the word.

## Matching upper from the public clauses

Here is a direct test without supplied mode information. Take bipartite graphs with a unique maximum independent set, for example a complete bipartite graph whose sides differ by one. Permit arbitrary site permutations and independent literal gauge changes throughout the printed formula. These preserve the product, count and movement argument after translating idle and active values. In this version compute a starting word in the idle product by the following procedure, charging that computation before probes. Without the gauge changes one may just start at zero.

1. Ignore simultaneous negations for identifying scopes. At each name form its link graph, putting an edge between the other two names of every incident scope. A private reward has one edge. An internal hub has a four-cycle. An external edge hub has a four-cycle and one diagonal, the latter naming the first pair. At a pair site the graph is a forest of stars. Indeed each neighboring port gives a star centered on the connecting hub, with the opposite pair as leaves. There is no repeated neighbor. In particular, the matching and successor go to different ports, and no oppositely directed internal arc connects the same two pairs. An extra priority row just adds the partner as a leaf on one hub. A private reward gives one separate edge.
2. Read the pairs as opposite vertices of the four-cycles and take their connected components under **internal** hubs. These are the graph vertices. External hubs now give the entire graph. At each hub read from the signed clauses the two relative values on a neighboring pair that would make both entries agree with the hub. In literal terms each occupied arm entry must be opposite to the hub literal in its printed clause. This determines which pair parity enables the arm. The unique scope of each private reward gives the parity for inactivity at its port. Each component has rewards. Across an internal link the two enabling parities are for opposite modes, so propagate from any reward. All these steps can be checked for consistency and capped at polynomial time on any print.
3. Compute a maximum independent set by bipartite matching and complementation of a minimum cover. For its modes write the signed switch equations using one enabled arm per hub, taking priority at external hubs. Add the actual affine rows and solve by Gaussian elimination. Verify any resulting target word on the original input. A malformed chart, no intersection, or failed verification can fail fairly.
4. Turn the vertices from their idle assignment to their final assignments one at a time. Completed active vertices form an independent set. Inside each vertex use its old or final values as appropriate. Use the current priority assignment for each external hub. At every stage boundary the original source clauses all pass. The affine rows need only pass at the end. Changing a single vertex requires modifying at most $`O(L)`$ bits including adjacent hubs. Flip these bits in groups of at most $k$, with a probe before each such move in the recorded case. In intermediate words only $`O(L)`$ raw rows can fail, by bounded occurrence. Each probe therefore fails with probability at most $`O(1/M)`$, on this deterministic path.

For successful target selection the path takes $`O(ML/k)`$ moves for $`1\le k\le L/8`$. Its integrated exposure is $`O(L/k)`$ and its probability of no failures is at least $`\exp(-O(L/k))`$, uniformly in the selected word. The same conclusion holds from a public all-zero start before any gauge change, since the all-zero idle choice respects all priority relations. On an inconsistent solve no movement is required.

At width $`3LM+TK+1`$ the expected occupancy of the largest product is $`1/2`$. Its singleton probability is at least $`1/4`$ by the second factorial moment. The exceptional chance is exponentially small there. The width has mass at least $`1/(2q)`$, and total forced mass is at most $`18/q`$. Hence a constant fraction of the conditional histories allow the solve. This proves the lower estimate on actual signed mean. The probe before each move can instead be computed and immediately erased with the same row register. On this version the path has no attenuation whatsoever. The moment proof for recorded checks needs their orthogonal histories up to scoring.

### Circuit charges

The starting word and the entire update list are public computations on this subfamily. Reversible simulation can keep their records, prepare the register at the given idle word, conditionally flip the designated bits, and compute the actual mask sign of the verified final word. A failed check in the no-failure version can be recorded without interrupting the path. Grant the [cost of printing and verifying the two actual layouts](one-witness-from-the-average-over-forced-histories.md#construction-cost). Each probe can use fresh Hadamards on $`\log_2 P`$ qubits and a reversible scan of the $R$ signed clauses, addressing their sites without a free memory oracle. Control the sign by verification and the required record count, and use a fresh fair sign otherwise. For the coherent entry reverse the full construction after this phase, including the protected records. Their erasure **then** is allowed. A $k$-site move is a block between probes and pays for all its elementary gates. This remains polynomial in both directions even with a transcript of every step. The erased version can also be passed as an ordinary verified preparation to the single-slope comparison, with its usual separate price.

Outside the bipartite example, a general selector for a unique maximum transversal on the old singleton graphs is still missing. The graph has a public solution in idle modes whether or not an old word exists. Probing locally imposes a cost even in cases where the classical selector is easy.

## Verification

The [printed tests](../experiments/crossing_the_public_switches_under_fresh_clause_checks.py) at `73135dce9` rebuilt from the signed archive reproduce the following. The code checks the labeled reverse directions and numerically compares spectra of the eight-port graphs through side thirteen. The uniform spectral estimate is the cited theorem.

Arbitrary sign and name permutations hid all pairs. The parser recovered isomorphic graphs, maximum cardinalities $`2,3,4`$, and charts protecting every signed row. For each graph the test draws independent raw columns including the inactive tails, at three widths around the true dimension. It checks selected words against those forms and signed clauses. These are fixed-width controls. The conditional calculation above uses the full width law.

| Sites | Signed rows | Dimension | Hits at offsets minus four, zero, one | Summed test probability for single flips | Negative log of no failure |
|---:|---:|---:|:---|---:|---:|
| 1,049 | 3,266 | 346 | yes, yes, no | 6.08276 | 6.12591 |
| 3,941 | 12,250 | 1,281 | yes, yes, yes | 12.63678 | 12.68543 |
| 5,507 | 17,158 | 1,772 | yes, yes, no | 8.95935 | 8.97664 |

Each path used the last hit. At $`3941`$ sites, groups of nine flips gave $`225`$ moves, sum $`1.40466`$ and negative log $`1.41007`$. Inverse sums matched. The first graph used the actual $`245761`$-bit field tag and both polarities with replies $`1,0`$. The large simulations do not instantiate the much larger fixed matrix pair.

A separate calculation uses three variable positions in the first print, coherent complex transitions and all $`4096`$ possible padded probes. Twelve steps of flag-dependent unitaries keep the full density in each failure-count sector. The final discounted moment is $`0.976383183`$, using the tighter step ratio measured on that subspace. The no-failure mass is $`0.962780263`$. The final probability on the opposite three-bit word is about $`9.3\cdot10^{-7}`$ jointly with no failures, $`6.94\cdot10^{-6}`$ on all outcomes, and $`8.4\cdot10^{-7}`$ with immediate uncomputation. Only the last version coincides by construction with omitting the reports. This small calculation checks interference in the middle of a transfer.

[Lean 4.19](../lean/MovingPublicSwitches.lean) checked `MovingPublicSwitches.exposure` and `tilted` at trust zero with the three standard axioms on the clean archive. These prove the one-step finite flow inequalities given the coupling and the progress comparison. The expansion, extraction of a coupling, induction through the records, force estimate and schedule are handwritten. The prior search included traversal lemmas, flow representations of quantum transitions, expander energy barriers and recorded clause tests. We make no priority or complexity-class claim.
