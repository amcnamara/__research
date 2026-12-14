# Sampling switch positions on open paths of prism triangles

Family 947 · December 13 UTC. [Receiver and sampler](../experiments/pricing_open_implication_paths_at_a_numbered_prism_marker.py) · [Exhaustive and growing tests](../experiments/check_crossing_path_prices_at_the_prism_marker.py) · [Counting injection](../lean/PrismSwitchEnvelope.lean)

## Scope

Start with the [calibrated numbered prism reader](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md). Among the triangular components of paired contacts, allow $k$ triangles with no self-opposite request. Every other triangle has exactly one. Grant the earlier rotation recognition on the unordered measured triples. Remove closed implication orbits forced off by a loop. Assume the simple exclusion graph between remaining closed orbits has maximum degree five. There is **no degree bound** on how often open paths cross each other or meet these orbits.

For $`k=O(\log n/\log\log n)`$ with $n$ flags, a randomized classical algorithm samples the **full conditional exterior**, and hence the two unused physical names, to total variation $`\epsilon`$ in polynomial time in the input length and $`1/\epsilon`$. It can also sample the floor law conditioned on either attainable marker value with that accuracy. Given polynomial-time exact residual independent-set counts the algorithm is exact in expected polynomial time, including the registered thermal correction. Degree five alone gives the approximation statement. For example, a bounded number of residual orbits permits exact counting directly.

The unbroken case $k=0$ is the [deterministic-orbit reduction](independent-sets-on-one-moving-cycle-of-prism-triangles.md). Unrestricted triangles already support [the SAT marker](reading-the-sat-marker-on-disjoint-triangles-of-paired-prism-contacts.md). No bound here places the whole guarded input image in the positive family.

## Acquisition and boundary cases

As in the earlier triangle reduction, name a right cell by the flag opposite the pair of incident flags. Write $`R_i`$ for the two alternatives at singleton source $i$. A selected tied flag $i$ needs one active member of $`R_i`$. Every triangle has at most one active flag. The $`R_i`$ cover all three unordered pairs in each triangle once. The active flags determine exactly one rotation assignment, hence one labelled triple selection. The reader recovers the distinguished source and whether the queried label reads pairing, singleton or silence.

A self-opposite flag $d$ is forced zero, since its activation would require a conflicting neighbor. Of the other two targets in that triangle, each has exactly one live alternative. Collapse this to a directed implication. Each moving flag of an ordinary triangle has indegree one, and every flag has at most one outgoing implication. A request pointing to a triangle without a fixed flag instead tests its full pair. Following the implications therefore gives disjoint directed cycles and $`D\le3k`$ nonempty paths. Each path starts after a source in a triangle without a fixed flag and ends at a request into such a triangle. A direct request between two such triangles can have no intermediate path. The cycles are independent Boolean choices subject to exclusions. An internal exclusion forces the entire orbit off.

Choose one of the four allowed states in each of the $k$ exceptional triangles. At the marker choose the three bits consisting of the source bit and its two target bits. There are only five allowed triples. All choices describe disjoint events. Discard inconsistent fixed bits, forbidden direct requests and impossible endpoints.

On a path the moving bits form a nondecreasing sequence, uniquely specified by its active suffix length. An active initial source forces a full suffix. If the final destination lacks an active target the suffix must be empty. Each pinned marker bit on this path imposes another lower or upper bound. Intersect all these conditions. On an orbit a pin either deletes the orbit or forces it in, deleting its neighbors. Check conflicts and inconsistent pins before continuing.

After subtracting the minimum suffix length on each path, every coordinate $`v_i`$ ranges from zero to a known integer $`m_i`$. Fix an actual set of active orbits consistent with the pins. The admissible positions are now **downward closed**. Shortening a suffix preserves the implications and all pinned bits, and can only relieve an exclusion. This argument works separately for every orbit set, including where the number of compatible sets varies abruptly with the position. In particular, the number of completions at the minimum corner may exceed that at another point in the same box. This is why charging every position the same weight without correction would fail.

## Proposal and exact acceptance price

Fix an integer $`s\ge1`$. In each translated coordinate partition the interval into successive cells
```math
 [a,b],\qquad b=\min(m_i,a+\lfloor a/s\rfloor),
```
starting at zero and then at the previous $b+1$. The zero cell is a singleton. After it the next start grows at least by a factor $1+1/s$. There are $`O(1+s\log(n+1))`$ cells per coordinate.

Consider one product box. At its lower corner test all path exclusions, remove the incident orbits and impose the required orbit bits. A conflict with a required orbit invalidates the box. Let $Z$ count independent sets of the remaining induced graph. Charge the box its integer volume times $Z$. Choose a box across all consistent boundaries and requested marker sectors with probability proportional to its charge. Choose an integer tuple uniformly in it and a uniform residual set at its lower corner. Reject if the **actual** lengths conflict with each other or with an occupied orbit. Restart from the full lottery. Every valid labelled selection survives once with unit unnormalized weight. No duplication occurs at shared endpoints, ties or silent labels.

Here is the price of this rejection. A proposed tuple has translated coordinate $`a\le v\le b`$. Give it an auxiliary color $`j\in\{0,\ldots,s-1\}`$ per coordinate. Set
```math
 y=\lfloor(sv+j)/(s+1)\rfloor,\qquad c=(sv+j)\bmod(s+1).
```
The cell width gives $`sb\le(s+1)a`$, so $`y\le a`$. Keep the boundary and the entire orbit assignment. The new lengths are admissible by downward closure, since the lower corner was admissible with just that assignment. The output color has $s+1$ possibilities. Recover $v,j$ by division of $(s+1)y+c$ by $s$, then recover the unique old box. This is an injection. For the true count $T$ and the proposal mass $H$,
```math
 T\le H\le (1+1/s)^D T.
```
It holds in **each** marker sector, however rare. Zero charge certifies an empty sector. With $`s=\max(1,D)`$ the expected number of trials for exact weights is below three. The implementation also supports $s=1$, with at most $2^D$ expected trials. Its proposal mass can differ from the answer even for one orbit.

The [Lean proof](../lean/PrismSwitchEnvelope.lean) checks the rescaling and its inverse, using a general downward-closure hypothesis. It does not require separate estimates for total variation inside a cell. The code represents crossings between two paths by their staircase of forbidden suffix-length pairs and keeps the first forbidden threshold per path and orbit. These structures are obtained from the exclusions. No path, pairing order or transfer table is supplied.

## Closed-orbit approximation and the thermal race

The number of boxes tried is at most
```math
 5\cdot4^k\bigl(C(1+s\log(n+1))\bigr)^D .
```
With $`s=\max(1,D)`$ or $s=1$, this is polynomial for the stated growing $k$. More generally $`(1+\log n)^D\le(C'(D+1))^D n`$ by maximizing against $n$. The count of boxes is therefore at most $`2^{O(k\log(k+2))}`$ times a polynomial in input length, with the same dependence on $k$ in expected sampling time.

Use [Weitz, STOC 2006, Theorem 2.7 and Corollary 2.8](https://www.drorweitz.com/ac/pubs/ind_from_tree.pdf#page=6) on induced graphs at activity one, strictly below $4^4/3^5$ for maximum degree five. It supplies relative partition estimates and sampling with relative guarantees on every independent set. The [implemented ordered recursion](reading-independent-set-laws-from-numbered-prism-measurements.md) gives rational intervals at conditional sites. For clarity, write $m$ for the original number of closed orbits. Give each site additive tolerance $`\delta=\epsilon/(256\max(1,m))`$. The true occupation probability lies in $`[1/33,1/2]`$ by deleting its at most five neighbors. The midpoint of an interval of width $`\delta`$ changes the used branch probability by a relative factor within $`1\pm33\delta/2`$. Sample each step using this rational midpoint. The partition estimate uses the reciprocal product of the midpoint probabilities along the all-vacant path. Both products have at most $m$ terms. In particular, for every offered residual set $I$,
```math
 e^{-\epsilon/4}\le \widehat Z \,\widehat p(I)\le e^{\epsilon/4}.
```
This follows by bounding each absolute log change by $`33\delta`$, including the reciprocal. Thus each surviving labelled word has this same pointwise guarantee on its unnormalized rate, independently of interval volume or the size of its marker sector. Conditioning after proposal rejection only normalizes these rates. Relative to exact sampling, the new probabilities are between $`e^{-\epsilon/2}`$ and $`e^{\epsilon/2}`$ times the old ones. For $`0<\epsilon<1`$ the resulting total variation error is below $`\epsilon`$. Implementation option `epsilon=None` calls the exact, potentially exponential residual recursion. The degree-five backend refuses a residual graph above its degree promise.

Use the [signed thermal receiver](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md). It gives the common number $U$ of logical floor extensions per selection, the number $B$ of feasible logical words, the thermal base $`0\lt q<1`$ and a common ordered-name lift factor $L$. At **each** attempt race the following two weights.

* $`\widehat H U`$. Propose one floor candidate, including the lower-corner orbit draw. If it fails the actual exclusions, restart the whole race. If accepted, draw uniformly among its logical and physical lifts.
* $Bq$. Choose a uniform feasible logical word. At energy excess $`j>0`$ accept with probability $`q^{j-1}`$ and draw its uniform physical lift. At zero excess or rejection restart the whole race.

Here $`\widehat H`$ includes all proposed choices, even those that will be discarded. After multiplying all rates by $L$, each named off-floor atom has exactly its intended rate $q^j$ and each floor atom has rate one up to the proved relative factor. In particular the total variation and sector arguments survive the extra arm. A forced restart **within** the floor arm would overweight it. The registered bound $`Bq\le1`$ and at least one default give expected attempts at most a constant times $(1+1/s)^D$. The physical XOR uses the received inversion. Each of its two names is individually fair.

The algorithms use integers or rational weights. Each tree recursion has polynomial size and bit cost in $`n,1/\epsilon`$ by the cited truncation bound. The finite precision interval implementation rounds outwards with a denominator growing geometrically with recursion depth. The common denominator for a lottery needs at most the sum of its individual bit lengths. The calibrated thermal exponents and logical and physical bit counts are polynomial in original file length. Random integer choices take expected polynomial time. For worst-case polynomial time at tolerance $`\epsilon`$, use internal tolerance $`\epsilon/2`$ and cap trials and fair-bit draws at a sufficiently large polynomial using the expectation bound and Markov's inequality. Charge a fallback word to the remaining $`\epsilon/2`$. The reference implementation leaves the randomized race uncapped. Its optional limit on inspected boxes can be removed or set by the displayed formula.

## Connected inputs, signs and controls

The [crossing test](../experiments/check_crossing_path_prices_at_the_prism_marker.py) starts with two triangles without fixed flags. In local labels $0,1,2$ and $3,4,5$, let the direct singleton destinations be $`0\to4`$, $`2\to3`$, $`3\to1`$ and $`5\to0`$. Route $1$ and $4$ through two ordinary paths of length $m$, ending at destinations 5 and 2. The first $m-1$ flags of the first path conflict with the last $m-1$ of the second in reverse order. A single residual orbit meets the last flag of the first path and first of the second. Its two occurrences can be linked through many copies of the same module to make a connected input. The actual program assigns every target exactly once. All contact graphs were checked for connectivity and simple incidences.

Three boundary states survive. The empty state and the state selecting $2,5$ both force both suffixes empty. When $0,3$ are selected the two suffixes are free except for exclusions. With the orbit vacant, lengths $x,y$ are forbidden exactly when $`x\ge2`$ and $`x+y>m`$. With the orbit occupied, $x=0$ and $`y\lt m`$. Thus, counting both empty-suffix boundary states, each module has
```math
 T_0=2m+4+m(m-1)/2,\qquad T_1=m+2
```
choices respectively. With $g$ modules, the common orbit gives $`T_0^g+T_1^g`$ choices. Directly marking the penultimate first-path flag reads $`x\ge2`$. Inverting its singleton instead reads $`x\ge1`$, since its destination contains the last flag. The two signs have respective true XOR-one counts $`m(m-1)T_0^{g-1}/2`$ and $`(m(m-1)/2+m+1)T_0^{g-1}`$. For instance at $m=5$ the counts in XOR order are $(21,10)$ and $(15,16)$, while the two proposals before rejection give $(22,13)$ and $(16,19)$.

At $m=5$ there are 27, 2 and 2 words by boundary state. The 27 include multiplicity two at $(0,0)$ and one at $(1,0)$. The pair $(2,5)$ is impossible. The test checked all 27 single-path thresholds for lengths 2 through 7, verifying closure separately at every orbit value. For $m=2,5$ it also enumerated the accepted labelled outputs at all 270 and 432 marker indices, including empty sectors. Every legal selection had multiplicity one after rejection. Two additional labels per input were checked on 48 generated permutations through five triangles, including paths ending in their own exceptional triangle and triangles with only direct contacts.

The following direct probes use $s=1$. The tuple count is the number of rectangular position choices after simple pinning and before testing the crossings. Box inspections and retained boxes count the same stage of preparation on the compressed input.

| Modules | Path length | Tuples | Boxes inspected | Retained | True counts in XOR order |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 5 | 2,313,441 | 31,104 | 14,000 | 195,937 and 138,240 |
| 3 | 33 | 1,556,862,679 | 77,571 | 39,401 | 25,075,155 and 188,814,912 |
| 2 | 129 | 285,711,409 | 5,561 | 3,795 | 2,248,877 and 70,324,608 |

On these same triples the [existing general join](../experiments/check_all_three_addresses_on_the_fixed_pair_prism_guard.py) obtained the exact counts with peaks 14, 16 and 16 rows. A different one-module instance shuffled the second path at seed 467 and kept the same residual orbit. The reference contact now lies at zero-based offset 58 on that path. Its two sectors have counts 335 and 231, with 391 and 338 before correction. The new receiver inspected 83 boxes from 16,903 tuples. The old order reached a candidate product of 122,635,008 above its cutoff. This last comparison also has a cheap independent two-path sweep. It isolates a limitation of the chosen join order. The general sampling theorem permits arbitrary crossing patterns.

For a growing connected example take $`m=2^{g\lceil\log_2(g+1)\rceil}`$. Then $k=2g$ and $D=2g$. The input is of order $gm$ flags and meets the logarithmic promise. Even fixing the common orbit absent and the live boundary states, enumerating every length tuple takes superpolynomial time. These specially repeated modules still admit the displayed product count. No lower bound on general exact joins follows.

## Degree five and named returns

The [signed and residual test](../experiments/check_open_prism_path_draws_on_numbered_bundles.py) attaches a six-vertex wheel to a 28-cycle with one extra edge and uses the same two open paths. Approximation tolerance was $1/32$. The program recovered 34 closed orbits. The two remaining induced graphs have 7,227,863 and 7,938,510 independent sets. An independent recursion on 62 reached masks took the minimum and maximum of the branch-weighted probabilities over **all** sets and multiplied by the corresponding estimated partition weights. Both ranges lay in $`[0.9999999999999,1.000028]`$. The largest reached tree depth was 12. A complete graph on seven orbits failed the degree-five gate as required.

At length five the numbered test started at the supplied decoded frame of 147,820 bundles. It processed all 466,634 shuffled measured pairs. It verified the accepted labels and proposal counts on the recovered input, including the logical multiplicity and the named fiber. The direct physical names were 237089 and 237090. For the complemented probe they were 235079 and 235080. On each input the returned words comprised both prescribed floor sectors, an ordinary thermal draw and two controlled draws.

The first controlled run rejected a floor proposal, reraced, and accepted an actual excess-one word. The second proposed a floor vector through the thermal arm and rejected it before taking a new floor proposal. All ten measured exteriors obeyed every check and had the claimed energies. The forced events are legal choices of the random bits. Their frequencies are **not** estimates of thermal mass, whose upper bound off the floor was below $`2^{-2000}`$ here. No new claim of native SAT passage or blind acquisition of the calibrated frame is made.

## Verification

With Python 3, NumPy and NetworkX run the two linked test files. The crossing and growth tests use `f809e98c` and the residual and full exterior checks use `3f4165f7`. The former includes `a1895c2c`. Run `lean -t0 -DwarningAsError=true lean/PrismSwitchEnvelope.lean` on Lean 4.19.0. The declarations `below`, `charge` and `inject` use `propext` and `Quot.sound`. The inverse `recover` uses `propext`. The path decomposition, application to finite cardinalities and thermal argument are outside Lean. Both Python tests and the Lean check passed in clean signed archives.
