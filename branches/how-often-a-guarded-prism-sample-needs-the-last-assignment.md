# How often a guarded prism sample needs the last assignment

This independently checks [the first-replacement argument](reading-the-guarded-sat-marker-after-both-prism-splits.md) on both tap polarities. It also gives the exact inspection price for a sequential list and a second, faster control when a large set of alternatives is certified. On the recovered rows one can allow an arbitrary CNF behind a common extra switch literal, with no supplied gate decomposition. The conclusion concerns **the two unmeasured names**. The switch makes the resulting formula satisfiable regardless of the hidden CNF.

## Original multiplicities

Grant the [signed calibration and service receiver](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md). The [independent checker](../experiments/check_both_physical_signs_of_the_guarded_prism_replacement.py) builds a mask per labelled edge with three bits in disjoint ranges, one from each service. Pick an uncovered coordinate with fewest available edges, search each such edge, and remove all three of its coordinates. In particular identical constraint *values* in different rows keep their separate identities. Every service cover is reached once.

For the genuine guard, move the complement equation of its marker $m$ to the front, in order $`(\bar m,m,0)`$ with common default $100$. Apply both original split rules. Tapping position one directly or complementing position zero returns $m$. Compare with the recovered enumerator. Read every first-stage input occurrence directly from its $x$ tag in the selected services. Require agreement within each input, opposite rails, satisfaction of the signed equations and the original free input multiplicities. No enumeration branch, pin choice or private-variable choice is used in the comparator.

Use two primary bits and one free padding bit. The clause $`x_1\lor x_1`$ followed by $`x_2\lor\neg x_2`$ has four marked words, one per assignment of $`x_2`$ and the pad. Replacing that tautology by $`\neg x_1`$ gives none. The nontrivial gates for $`(x_1\lor x_2)\land(\neg x_1\lor x_2)`$ also give four. Shuffling edge presentation while retaining the service addresses and moving the marker index gave respectively 108, 99 and 261 edges, and $`1:4,1:0,1:4`$ in physical XOR order at each sign.

The first two rows of the following table also have complete predecoded signed-frame checks. Reverse all exterior names, switch individual signs, keep the raw tap parity gauge, reverse the tap and each measured pair, update all targets and shuffle the measurements. The service order comes from the calibrated geometry. The third row tests the timing control below on the same kind of input.

| Input | Free spins | Measured pairs | XOR counts | Checks per polarity |
|---|---:|---:|---:|---|
| Repeated input and tautology | 37,012 | 116,714 | 1, 4 | 5 named exteriors |
| Repeated input and incompatible unit | 33,896 | 106,994 | 1, 0 | 1 named exterior |
| Fresh switch, one unit, no pad | 46,208 | 145,874 | 1, 3 | 8 forced pair paths |

With $N$ spins, $T$ whole paired bundles and fourteen internal pairs on the tap, the logical space has $`F=2^{N-T}`$ atoms. At fixed spins each whole pair uses one free vector with prescribed parity, each ordinary single uses 29 free bits, and the tap single uses fourteen choices and one orientation. Thus the lift exponent is

```math
29T+29(N-2T-1)+15=29(N-T)-14.
```

This is 960,524 and 879,556 on the first two examples. The repeated guard codes have a common logical multiplicity $`D=2^{9k}3^{U+3}`$ per service cover for $k$ final blocks and $U$ spare edges, by the calibrated rule of two source choices and three choices at each unmeasured edge. Compare the entire integer product to the reader, then check every comparison, XOR and logical energy on one exterior per cover per polarity. The twelve full exterior tests use the supplied physical frame. The parent has the full numbered clause reparse and SAT bill. No native-passage claim is needed here.

## Which inspections are compulsory?

Suppose there is one default and a list of $W$ distinct alternatives with the same opposite report. Only sequential inspection, including asking whether there is another item, is available. The public bound is $`0\le W\le M`$ with no other length information. Every prefix may end or extend arbitrarily up to the cap. The target is a bit with mean $W/(1+W)$.

For $`1\le j\le M`$, couple a list ending after $j-1$ items with a maximal extension on the same random tape. Default probabilities differ by

```math
\frac1j-\frac1{M+1}.
```

Until inspection $j$, both answers agree. This difference lower bounds the probability of inspecting $j$ on every list with that prefix, even if the next inspection reports exhaustion. In particular the bound applies to each list reaching $j-1$, independent of the contents already observed.

All these bounds are attained simultaneously. Take one uniform $U$ on the unit interval. If $`U\ge M/(M+1)`$ return default without opening the list. Otherwise request entries in order, returning marked at the first $j$ with $`U\lt j/(j+1)`$ and default at exhaustion. The inspection interval for $j$ is exactly $`[(j-1)/j,M/(M+1))`$. Endpoints on individual infinite fair tapes have measure zero. For bounded storage read twice the binary length of $M+1$ bits first. Their dyadic interval is shorter than the minimum distance between thresholds. At most one unresolved rational comparison remains. Emit its expansion by modular doubling until the fair bit differs or the remainder is zero, retaining the answer if that threshold is revisited. This costs fewer than three further bits in expectation.

For deterministic inspection costs $`c_j`$ on a fixed stream the optimal expected inspection bill is therefore

```math
\sum_{j=1}^{\min(W+1,M)} c_j\left(\frac1j-\frac1{M+1}\right).
```

This counts requests for the next item. It excludes the sampler's own arithmetic. The [earlier reservoir](../experiments/reading_the_guarded_split_twice_at_the_numbered_prism_marker.py) without a cap requests position $j$ with probability $1/j$ through exhaustion. Both schedules have expected polynomial work whenever cumulative cost through $j$ is at most $j$ times a fixed polynomial in the received length and $`\log(M+1)`$ is polynomial. Group each doubling interval of indices and use its largest request probability. This allows exponential cost for an individual late response. The original binary residual proof supplies the stronger polynomial delay by closing each consistent partial implication assignment before visiting its children. Unconstrained bits are included. A logarithmic number of pins costs only polynomially many branches even if empty.

The sequential lower excludes direct access to the rows, a known free half, other pins, structural shortcuts and a changed promise on possible lengths.

## An exponential last gap and an inexpensive comparator

The [received-row procedure](../experiments/reaching_a_late_exhaustive_search_on_the_guarded_prism.py) verifies the unique default at physical XOR zero. Propagate the other value in the recovered positive exact-one rows, retaining unused names. Try each remaining name as a switch and both settings. One side must reduce to bipartite binary disequalities, including isolated names. If there are $h$ connected components there are $A=2^h$ solutions on that side. Choose one representative per component, preferring names in binary rows from **before** the switch pin.

Certify that assigning the switch and representatives always forces all names or detects conflict. Start with those names known. Whenever all but one position of a row are known, the sum determines the last position. For any determined binary component, consider each of its two orientations. Every row meeting a true name forces all its other positions false. In each orientation add these names and close under the preceding sum rule. Keep the intersection of determined names, without assigning them fixed values. Repeat to a fixed point and require full coverage. To prove this test, consider any terminal noncontradictory propagation of the actual input bits. It already contains the seeds. If it contains the current known names, it realizes one of the two orientations and contains that orientation's closure, hence contains their intersection. Induction gives completeness. This test uses polynomially many local closures and asks for no solution list.

**Example with arbitrary residual SAT.** For any nonempty list of nonempty signed clauses on $n$ variables add the same fresh literal $s$ at the beginning of every clause. No extra padding is needed. On the actual left-associated [guard](../experiments/two_unmeasured_sat_names_in_a_parsimonious_prism.py) each failure conjunction now starts at $`\neg s`$ and next combines the running result $a$ with the falsity $b$ of an old literal. Each such gate is fresh, even for repeated old literals. Write its equations as

```math
E(p,q,a),\qquad E(r,o,\neg a),\qquad E(q,o,\neg b).
```

The marked pin requires every failure output zero and fixes the outer conjunction helpers. At $s=1$, $a=0$ in each gate, so $r=o=0$ and $p,q$ are complementary copies of the corresponding old literal. After propagation only the $n$ binary components of the old variables remain, one including each input and its guard slack. Unused inputs are included. Before setting $s$, the unresolved prefix gates have their binary complement rails. At the last gate of each clause, pinning $o=0$ additionally links $r$ to $`\neg a`$ and $q$ to $`\neg b`$. The former link is constant in the easy half. Every still-free binary link of an easy component that was binary before the switch therefore connects directly or by a binary path to its input. This follows also by inspecting the displayed rows. The interior gates have three distinct live positions and the final first row still has three, since the switch is fresh and the other running outputs have distinct names. Duplicate rows do not change the check.

The preferred representatives thus determine the old variables before either setting is assumed. Given $a,b$, the binary component containing $`a,\neg a`$ certifies the gate in either orientation. If $a=1$, $p=q=0$, forcing $o$ then $r$. If $a=0$, $r=o=0$, forcing $q$ then $p$. Already pinned positions can be omitted from this argument. Induct down the gates. Consequently the receiver can find a certificate even without the identities of the old variables or switch. The residual on $s=0$ is the original, unrestricted CNF. On the ordinary ordered input the [signed gate reader](../experiments/signed_gate_recovery_for_qhorn_prism_markers.py) also exposes the primary bits. Reading that common literal directly gives the same simple comparator. The closure test works on both tap conventions and uses no gate order.

Let $H$ be the number of accepted representative strings on the other side of any certified split. Thus $`0\le H\le A`$ and $W=A+H$. Two exact floor controls are available.

* The delay test processes the easy group first. Return marked with probability $A/(A+1)$. Only on survival enumerate all $A$ hard strings, count $H$ by propagation and then return marked with probability $H/(A+1+H)$. The final default probability is $1/(1+A+H)$. The exhaustive step costs $A/(A+1)$ pin tests in expectation. If $H=0$ the last response can spend all $A$ tests just confirming exhaustion.
* The faster default implementation draws uniformly from one default and two sets of $A$ strings. Accept a default or easy code immediately. Accept a hard code as marked exactly when propagation accepts it, otherwise start again. It takes $`(1+2A)/(1+A+H)<2`$ proposals on average and $A/(1+A+H)$ hard tests. This explains why the list lower bound requires an access restriction.

### The restart at positive temperature

For either floor coin the same registered correction applies. Let $q$ be the thermal ratio and $`h_b`$ the sum of $`q^{d}`$ over compatible logical words at positive energy gap $d$ and XOR $b$. Propose floor or thermal with weights $D,Fq$. In the latter case require a fresh floor default, choose a uniform logical word, reject gap zero, and accept a positive gap with probability $`q^{d-1}`$. Restart both arms on rejection. The per-trial masses for answers zero and one, multiplied by $(D+Fq)(1+W)$, are $`D+h_0`$ and $`DW+h_1`$. The common physical lift factor cancels. Since $`Fq\lt D`$, the expected number of trials is below two. Each trial is fresh, so the expected cost is the one-trial expectation divided by success probability even when the cost and outcome correlate. Either tap orientation is fair at fixed XOR. One fair bit completes the pair.

In a separate six-spin arithmetic control, impose one whole link, fourteen private pairs on the tap and either XOR offset. Every one of the 32 compatible logical words has two preimages among the 64 uniform seeds. Use $D=2$, $q=1/32$, $W=0,1,4$, and gaps one through three above the floor. Checking all seeds, both orientations, every first-replacement branch, acceptance intervals and retries gives XOR probabilities $5317/76106$, $70820/141609$ and $265314/336103$ at both signs. Omitting the fresh default would multiply each hot weight by $1+W$ and gives a wrong result in both positive cases. This artificial energy tests the arithmetic independently of the parent’s positive-gap prism controls.

## Scope and reproducibility

The [second check](../experiments/check_a_late_exhaustive_branch_of_the_guarded_prism.py) covers 60,011 prefix histories through cap 16. On four names, 8,940 accepted generator tests made 49,888 pin checks against direct truth tables. The signed tapes at 46,208 spins force both implementations to return each XOR and orientation. The floor arm was prescribed there. The six-spin arithmetic used both arms.

For the late search take the eight possible signs of a clause on the first three variables, or omit just the all-negative clause. Add the successive positive triples starting at positions two through $n-2$. Prefix every clause by the switch. At $n=13$ the two inputs have 4,014 and 3,807 service edges. Both earlier budgets need 14 pins against 12 available. Even the seven first sign patterns cannot be q-Horn. With opposite literal weights summing to two, all eight triples have total weight 24, so dropping one leaves at least 18 against an allowed 14, before counting the switch. The measured free halves each have 8,192 codes. The forced exhaustive paths test all of the other codes and find respectively zero and 504 further marks. At $n=20$ the 1,048,576-code certificate was checked without exhausting its hard arm. These larger examples use projected service tables. The ordinary cases use the unmodified signed guard, with complementary taps checked separately on smaller instances.

Run the two linked Python checks with assertions enabled. Signed archive replays used single-threaded OpenBLAS and Python `-Bu`. [Lean 4.19.0](../lean/GuardedPrismInspection.lean) with `--trust=0 -DwarningAsError=true` checks the finite common-tape inequality, sharpness given the interval partition, the late numerator and expected-cost comparisons. `beforeRead`, `necessary`, `sharp` and `late` use `propext` and `Quot.sound`. `cost` additionally uses `Classical.choice`. General coupling, certificate validity and the signed measurements are separate arguments above.

No decision about the unprefixed hard CNF follows. The easy branch exists on either sign and the default probability is at most $1/(1+A)$. Uniform expected polynomial pair generation on arbitrary unguarded residuals remains open.
