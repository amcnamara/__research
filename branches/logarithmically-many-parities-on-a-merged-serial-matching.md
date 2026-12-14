# Logarithmically many parities on a merged serial matching

**Result for the original thermal pair.** Apply the [private-start projection](signed-exact-one-choices-at-a-merged-serial-prism-marker.md) to a serial six-use guard with one permitted successor transposition. On each surviving pattern allow signed two-ended exact-one choices together with **any** locally affine groups, provided their independent parity demands after elimination have logarithmic rank. This gives an exact classical two-name draw in expected polynomial time. It includes nonplanar inputs on which the matching signs in the requested sector admit no affine correction.

The input, pins, two unobserved names and temperature are those of the [merged guard reader](exact-two-name-sampling-after-one-serial-prism-cycle-merge.md). The decision concerns nonconstant primary words surviving the edit. Its trials certify existence on success. A single miss carries no certificate. This distinction is essential to the sampling law.

## Obtain the decision trials

[RankedPair and Sector](../experiments/joint_choice_parities_on_a_merged_serial_prism.py) use the ordered single-merge receiver. The two exchanged positions give at most 64 fixed patterns. Try the earlier uniform assignments first. On every unresolved pattern eliminate the other private variables and group exclusions on their actual supports. Keep the [signed matching graph and tap offsets](a-reused-parity-on-the-merged-serial-prism-guard.md#project-the-signed-input) from the two-ended tables. Check unrestricted matching, then eliminate the names outside the graph from the affine rows.

Substitute the incidence bits of recorded taps, including their additive signs. Reduce those equations against the odd-degree equations at every matching vertex and one another. A contradiction removes the pattern. Retain one basis of the independent equations, with the original representatives and right sides. These steps are exact on perfect matchings. Backsolve the eliminated private coordinates if a witness is wanted. Charge the retained rank $k$ on that pattern. The implementation requires $`k\le \max(1,\mathop{\mathrm{bitlength}}\nolimits(h))`$ times a fixed multiple on $h$ vertices. It declines excessive rank or unsupported tables. This check precedes any table of size $2^k$.

Use the [characteristic-two test](learning-matching-signs-only-in-the-measured-prism-sector.md#learning-a-sign-from-a-prescribed-syndrome) with no crossing terms. The Pfaffian over the binary label algebra has coefficient
```math
 P_b=\sum_{M:\bigoplus_{e\in M}\ell_e=b}\prod_{e\in M}t_e
```
at the requested vector. Matching edges have **distinct** indeterminates $`t_e`$, even when their labels $`\ell_e`$ agree. Thus the polynomial is nonzero exactly for feasibility. The same holds for the augmentation over all perfect matchings. Evaluate at independent uniform elements of a binary field of size at least $16h$. A singular augmentation is a miss. Otherwise the archived elimination computes the coefficient exactly. Neither polynomial has degree above $h/2$. For a nonempty sector the total probability of erasure or zero is at most $1/16$ by the polynomial identity bound. Rank zero uses the original matching directly.

Take the OR of these trials across all retained patterns. False positives remain impossible. On a YES input any one live pattern suffices for the same $1/16$ miss bound. Calls use fresh randomness. The cost is $`2^{O(k)}`$ times a polynomial in the input length, with the maximum rank over the patterns. This is a **decision** procedure. It does not weight a matching by the size of its restored fiber.

For an optional checked lift, a nonzero coefficient at the first vertex is the sum of its incident-edge coefficients, so at least one of them is nonzero. The earlier first-moment code computes these terms. Fix such an edge, remove its endpoints, and XOR its label into the right side. The remainder has a matching. Retry fresh evaluations on each such known feasible minor, costing at most $16/15$ mean attempts per deletion. The returned assignment restores the signed choices, affine coordinates, deleted names and a genuine live core. Only the optional extraction uses minors.

## A shorter correction for one-sided error

The [two-sided viability theorem](exact-merged-prism-pairs-from-fresh-noisy-viability-bits.md) already gives the desired pair without SAT queries. Here one-sided error saves the moved thermal seed and exceptional exhaustive count. It gives exactness **also at zero temperature**.

Write $n$ for the primary count, $c$ for the retained constants, $W$ for the true number of retained words, $A=1/(1+c)$, and $p=1/(1+W)$. These are unmarked probabilities including the independent default. Let $d=n+2$, $`\beta=2^{-d}`$. On $d$ misses use the baseline unmarked probability $A$. Stop trying as soon as a trial hits. Only then is the following reciprocal step allowed.

1. With probability $`1-\beta`$, use the shifted draw below.
2. Otherwise try $d$ independent coins of mean $2u$, where $u$ is the unknown single-trial miss probability. On all successes repeat step 1. On failure use the baseline.

After a hit, $`u\le1/16`$ is certain. The [linear factory](../experiments/known_parent_xor_gas.py) thus has slack at least one half. The procedure factors the large scale in [reciprocal_coin](../experiments/unscored_affine_guides.py) into $d$ constant scales. Conditional repeat probability per round is $`\beta(2u)^d=u^d`$. Including the initial hit, the probability of the shifted arm on YES equals
```math
 (1-u^d)\frac{1-\beta}{1-u^d}=1-\beta.
```
On NO the baseline always applies and already equals $p$. In particular the linear factory is never called at $u=1$. There are $d$ probes on NO and $O(1)$ in expectation on YES, since the first search is geometric and the extra $O(d)$ expected factory work in a round is reached with probability $`\beta`$.

For the shifted draw take the [decision-only advance](exact-two-name-sampling-after-one-serial-prism-cycle-merge.md#pay-for-the-empty-masks-after-the-swap) on actual primary groups. The successive totals $T$ start at $1+c+D$, debit $D$ once on the first live group, and finish at $1+W$ if the scan runs to completion. Use the lengths
```math
 s_0=1-\beta,\qquad s(T)=1/T-\beta A.
```
They are positive since $`W\le2^n`$, and nonincreasing since $`p\le A\le1`$ and $`1/(1+c+D)\le A`$. At each step continue with probability equal to the new length over the previous one. If the scan stops, return marked. Otherwise return unmarked at exhaustion. The shifted unmarked probability is $`(p-\beta A)/(1-\beta)`$, giving exactly $p$ after mixing. Every probability of continuing is at most $`1/(1-\beta)`$ times the probability under the original scan, so the same expected mask and harmonic bounds apply. Every ratio has polynomial bit length.

Use this floor coin afresh inside the original positive-temperature restart on the **edited** comparisons. It has the same law at each call, so both the true seed weights and expected time are preserved. [Lean](../lean/MergedOneSidedCorrection.lean) checks the reciprocal identity, legality and mixture, and telescoping over arbitrary positive successive lengths. The one-sided promise, stochastic probes, rank reduction and fiber accounting are outside that formalization.

## All proper linear projections miss the obstruction

Build a ring of $k-1$ opened Petersen graphs and one twice-subdivided $`K_{3,3}`$, as in the [single-parity control](a-reused-parity-on-the-merged-serial-prism-guard.md#a-noncut-bit-invisible-to-the-degree-equations). In each Petersen graph remove spoke $0,5$. The two subdivision vertices are the ports in the last piece. Join the second port of each piece to the first of the next, cyclically. All ports now have degree three.

For piece $`i=1,\ldots,k-1`$, replace each of the edges $01,04$ by its own series of $`t\ge2`$ diamonds. A diamond is $`K_4`$ minus edge $ab$. Its terminals $a,b$ each have one external connection. Join successive terminals with ordinary wires. The two end wires at the original vertices have **opposed** incidence literals, implementing paths of even length. All other wires have identical incidence signs at the ends. A diamond's two external occupancies coincide by parity. If occupied, the other two vertices must match one another. If unoccupied, there are two internal matchings, differing on a four-cycle. Mark one of the two internal edges incident with $a$. Its bit is always zero under occupied connections and can be either bit under unoccupied connections.

The two opposed end wires thus enable each chain's free choices precisely when its original Petersen edge is selected. At most one chain at the same piece is enabled. Each mark in the first chain contributes coordinate $i$, each in the second coordinate $i+1$. Every perfect matching has label of weight at most $k-1$. Conversely, leave every ring connector absent. In each Petersen piece both choices of the edge covering vertex zero are possible, with ordinary internal completions. This follows also by reflection of the four connector-free completions. Thus a piece can contribute zero or either of its two unit vectors. For any requested vector missing bit $j$, use pieces before $j$ for coordinates $`1,\ldots,j-1`$, and pieces from $j$ onward for coordinates $`j+1,\ldots,k`$.

The attainable syndrome set is **the full $k$-cube minus its all-ones vector**. Every proper linear projection of the absent target is attainable, because its fiber contains another vector. In particular the stated rank remains $k$ after degree reduction. Every nonzero scalar combination of the labels meets some whole chain's $t$ disjoint four-cycles oddly. Adding vertex equations preserves these intersections, so even the sparsest representative uses at least $t$ edges. Taking $t=2^k$ realizes growing logarithmic rank on a connected graph with large label supports.

At each attainable target, freeze the connector-free Petersen choices and diamond completions just constructed. Vary the six perfect matchings on the remaining subdivided $`K_{3,3}`$. Their edge vectors sum to zero over the binary field and their crossing parities sum to one by the earlier [six-matching computation](a-reused-parity-on-the-merged-serial-prism-guard.md#a-noncut-bit-invisible-to-the-degree-equations). No affine sign formula fits even on the requested sector. The ring itself admits a cheap exact calculation from the displayed supports. Its purpose is to separate the earlier readers. The positive algorithm uses no ring or width condition.

## The signed instances

Put a variable on each wire. Use the five forbidden corners at each vertex, in the incidence signs just described, complementing also the variable for the first marked edge of each coordinate on both ends and in its sum. Encode each required parity by successive binary additions with fresh partial sums and the four exclusions of each ternary XOR. A last two-literal equality or disequality uses two exclusions. Append an extra bit to the final sum only. Compile by the [serial source](two-directed-choices-at-the-six-regular-guarded-prism.md) and transpose the marker image with the slot for the negative private start of this final bit. As in the single-parity test, this forces the last bit low on the active branch and retains the independent default and one marked constant. Every solution with the bit low lifts through the compiler. Conversely every surviving nonconstant yields a solution with that bit low.

Each original wire occurs in two ternary choices, with both signs used inside each truth table. Every intermediate sum has both signs at least twice across its checks. In the final XOR the pin leaves the required binary parity. The projections therefore preserve these groups. The vertex order and earlier fork naming can change the bit convention. The actual taps remove the offsets.

## Replays and scope

[Checker](../experiments/check_joint_choice_parities_on_a_merged_serial_prism.py), signed 5a8e5148. At $k=t=2$, the two signed inputs have 11,045 primary variables, one surviving pattern and pin 5,296. Each leaves one marked constant. The earlier uniform trial and the rank-one reader decline. The projected rank is two both before and after the degree equations. Across all 104 perfect matchings of the recovered 46-vertex graph, every edge is used somewhere. The histogram for labels $0,1,2,3$ is $56,24,24,0$. All three nonzero linear combinations take both values. Both direct sign fitting and the earlier learner fail on sector one.

For target one, 31 of 32 trials hit. For target three, none hit. The verified lifted representative on target one has 1,234 bits of conditional mass against a 121-bit advance. Direct exhaustive choice of a different representative also gave a 1,235-bit group. The true prices need not agree. The algorithm charges the advance once, without substituting either matching multiplicity. An all-zero field tape erased even the live case. Additional projected tests covered ranks two through five and up to 160 vertices. Checks include 27 exact one-sided correction identities and the three Lean 4.19 theorems at ef9e874c, trust zero with the standard axioms.

The separate numbered positive run rebuilt the edited graph at the ordinary tap, starting with 3,677,985 service blocks, 1,257,870,908 logical spins, 3,972,223,874 comparisons and names 3,243,986,557 and 3,243,986,558. It used exact shuffled thirty-lane runs plus the fourteen local entries. Slot 3,228,607 is the other transposed image. It returned a genuine marked service representative with pair $(0,1)$ and checked all comparisons in this compact frame. This is one lifted word, with repeated native clauses implicit. The full thermal sampling statement comes from the transfer above.

The existence argument holds at all the stated ranks. No uniform decision on unrestricted serial instances follows. For reproduction, use Python with NumPy and NetworkX and the pinned mathlib environment.

```sh
export PYTHONPATH=experiments
python3 experiments/check_joint_choice_parities_on_a_merged_serial_prism.py
python3 experiments/check_joint_choice_parities_on_a_merged_serial_prism.py --numbered
lean +leanprover/lean4:v4.19.0 --trust=0 lean/MergedOneSidedCorrection.lean
```
