# Inlet position changes passage in the native split walk

Fix the original equal-rate failed-clause walk on the fully split four-lane paired expander. There are \(k\) sites on each shore, \(48k\) occurrence clones and \(112k\) printed rows. Write \(b=\beta k\) for the registered native threshold at fixed \(0<\beta\le1/2\), and \(\tau\) for the first registered index with loss \(f<b\). Use the planted coordinates and zero-based occurrence slots. Set \(s=\lfloor2\beta k\rfloor\) and choose **any** \(s\) sites of \(Q\). At each selected site put a single one in the first core. Leave all other clones zero, allowing each dummy fiber to take either coherent value. The following probabilities also hold within \(s/500\) arbitrary occurrence edits of the indicated starting word. Pad values are free.

| Inlet occupied in each selected core | Probability of \(\tau\le3s\) |
| --- | --- |
| Slot 0 | \(1-e^{-\Omega_\beta(k)}\) |
| Slot 3 | \(e^{-\Theta_\beta(k)}\) |

The unedited words have the same active sites and matched cells, one one per selected core, \(s\) descents, zero failed work rows and no live outgoing tails. Both have native loss \(s\) and distance \(20k+s\) from the physical-zero occurrence word. At \(\beta=1/2\) all \(k\) matched cells are active. A shift within each inlet turns an early pass into an exponentially unlikely event on the very same graph. The two trajectories also have opposite passage probabilities through native clock time four. [Original printed slots, calibration and passive initializer](active-core-sets-in-the-resplit-paired-expander.md) · [Earlier protection and the native clock](receiver-protection-in-the-unit-rate-split-walk.md)

## Distance growth under the actual marked updates

Give each of the three choices at a failed effective row a clock of rate \(1/3\), also allowing the same clocks to ring harmlessly when its row is satisfied. The pad choice at a failed cycle implication registers a step and holds the clones. Hence the registered intensity is \(f\). For two trajectories use the same clocks and let \(d\) denote their clone Hamming distance. At a directed cycle edge the two operative maps replace the left bit by the minimum or the right bit by the maximum. The sum of their changes to \(d\) is nonpositive, since sorting two binary pairs cannot increase their Hamming distance. At a work triple there is a unique false corner. If exactly one trajectory is at that corner and the two triples differ in \(j\) coordinates, the sum of the three distance changes is \(3-2j\le j\). Otherwise it is zero. The work scopes partition all occurrence clones. Thus the coupled native generator satisfies
\[
                 \mathcal L d\le d/3 .
\]
The coefficient is attained by this coupling at an isolated one-coordinate change out of a false work corner. There is no neutral distance drift for a single discrepancy.

Let \(Y\) use modified local maps on the same clocks, and let \(e(y)\) be the sum of mark rates times the Hamming distance between the native and modified images of \(y\). Insert the native image of \(Y\) in the triangle inequality at each mark. For the honest process \(X\),
\[
 \mathbb E d(X_t,Y_t)\ \le\ e^{t/3}d(X_0,Y_0)
        +\int_0^t e^{(t-z)/3}\mathbb E e(Y_z)\,dz .                 \tag{1}
\]
One clone flip changes at most one work failure and changes the number of cycle descents by at most one. The difference of expected native scores is bounded by twice (1), with all original rows scored in both words.

For any fixed initial word the native score concentrates about its actual mean. Indeed the native semigroup sends a two-Lipschitz function to a function of Lipschitz constant at most \(2e^{t/3}\). For fixed \(t\), apply the backward martingale \(P_{t-z}f(X_z)\). Its jumps are at most \(2e^{t/3}\) and its predictable quadratic variation is at most \(384k(e^{2t/3}-1)\), using the total mark rate \(64k\). For jumps bounded by \(B\), exponentiating the martingale and subtracting the compensator from the exponent gives the upper tail \(\exp[-u^2/(2(V+Bu/3))]\) at deviation \(u\) and quadratic variation bound \(V\). This follows by applying \(e^v-1-v\le v^2/[2(1-|v|/3)]\) to every jump for \(|v|<3\). The same argument applies to the negative martingale.

In particular, uniformly over initial words and all \(t\in[0,4]\), the actual score stays within \(\epsilon k\) of its mean curve except with probability \(e^{-\Omega_\epsilon(k)}\) for fixed \(\epsilon>0\). For simultaneity take a sufficiently fine fixed grid. The mean speed is at most \(128k\), and twice the number of potential marks bounds the actual change between grid points. These counts have Poisson upper tails. The registered count differs from \(\int_0^t f(X_z)\,dz\) by at most \(\epsilon k\) on this window with the same confidence, by the unit-jump compensated counting martingale.

## Cutting the receiver fibers

Retain the marked Q core of a selected site and both work triples at its outlets 4 and 5. Each triple has two positive receiving bits, one in each core of the associated \(P\) site. The first Q core lands at position 3 in the first of the two incoming lanes, or position 5 in the second. Allocate the receiving bit and its immediate successor in each \(P\) core to this source. Thus the allocated segments have positions \(3,4\) and \(5,6\), with the active intervals belonging to distinct \(Q\) sources when both are present at a \(P\) site. The graph is simple. The first two \(P\) outlets and its pin remain empty in the reference process.

Cut the cycle just after positions 4 and 6 of each \(P\) core. At a cut edge delete the left bit on its delete mark whenever it is one, and suppress its add-right mark. If the left bit is one and the right bit is zero, only an omitted addition disagrees with the native map. If both are one, only the extra deletion disagrees. Otherwise both maps agree. All other marks use their actual rules. Hence \(3e(Y)\) is exactly the number of occupied left cut endpoints. The reference remains in its represented support. Unused work rows stay true, since their negative core tails are zero or their guards satisfy the row. Coherent dummy bits do not affect these facts.

In a single source block let \(w\) be its six-bit core. For outlet \(i=0,1\) let \(l_i\in\{0,1,2\}\) be the length of the receiving run. A run starts in one of the two \(P\) cores on its head mark, and stays in that core until extinction. In rate-\(1/3\) units the projected block has these transitions.

* Every \(10\) in \(w\) offers one deletion of its left bit and one addition to its right bit, both at unit rate.
* A positive \(l_i\) loses one at unit rate and a length-one run grows to two at unit rate.
* If \(l_i=0\) and \(w_{4+i}=1\), the tail dies at unit rate and a receiving run starts at rate two.

All 576 block states \((w,l_0,l_1)\) use disjoint marked clocks across the selected sources. The color of an occupied run is fair conditional on its length and source word, by symmetry of the two receiving cores. The colors from distinct source blocks are independent. Define
\[
 A(t)=\mathbb E\!\left[C(w)+\sum_{i=0}^1{\bf1}_{\{l_i>0\ {\rm or}\ w_{4+i}=1\}}\right],
 \quad U(t)=\Pr(l_0=2),\quad V(t)=\Pr(l_1>0).
\]
Here \(C(w)\) counts the core descents. Each run contributes a descent and each uncovered live outlet contributes a failed work row. Where a full first run meets an occupied second one in the same \(P\) core, their two adjacent ones cancel one of the counted descents. There are at most \(s\) such junctions, with joining probability \(U(t)V(t)/2\) each when both sources are selected. Therefore
\[
 s[A(t)-U(t)V(t)/2]\le\mathbb E f(Y_t)\le sA(t).
\]
For \(D(0)=0\) set \(3D'=D+\Pr(l_0=2)+\Pr(l_1=2)\). Equation (1) bounds the extra distance by \(sD(t)\) for exact reference initialization. The resulting upper and lower coefficients for the **honest** expected score are \(A+2D\) and \(A-UV/2-2D\).

## Finite enclosures and the common deadline

Use initial states \((1,0,0)\) and \((8,0,0)\), with the low binary bit denoting slot zero. Integer uniformization gives

| Quantity | Certified bound |
| --- | ---: |
| Slot 0 upper score coefficient at time 4 | \(<0.480\) |
| Slot 0 integral of the upper coefficient through time 4 | \(<2.73\) |
| Slot 3 lower score coefficient throughout \([0,4]\) | \(>0.645\) |
| Slot 3 integral of the lower coefficient through time 4 | \(>3.38\) |

For the calculation add holding mass to each local transition row to give it integer sum 16. After \(j\) steps use histograms of total mass \(16^j\). The unnormalized discrepancy column follows \(d_{j+1}=17d_j+\sum_x p_j(x)\#\{i:l_i(x)=2\}\). It obeys \(d_j\le2(17^j-16^j)\). Evaluate the degree-128 positive Poisson sums with common integer weights at time mesh \(1/128\), normalizing by the truncated exponential series. At \(t\le5\) the discarded scalar tail of exponent \(z=85/3\) is at most \(z^{129}/(129!(1-z/130))\). The charge is at most five, the normalized discrepancy at most \(2e^{5/3}<11\), and 24 times this tail is below \(2^{-42}\). These bounds cover both numerator and denominator truncations. Outward dyadic rounding gives the grid intervals. Between consecutive mesh points a positive series times \(e^{-16t/3}\) is bounded below by its left value divided by \(1/(1-16/384)\) and above by its right value times that factor. Using the corresponding endpoints separately for each term of the lower bound also covers every intermediate time.

For a perturbed initial word add at most \(2e^{4/3}s/500<0.016s\) to the score error and \(6(e^{4/3}-1)s/500<0.036s\) to the integrated error. Thus the fast start has mean score below \(0.496s\) at four and mean integrated loss below \(2.766s\). The slow start has mean score above \(0.629s\) throughout and mean integrated loss above \(3.344s\). Since \(s/2\le b<(s+1)/2\), score and clock concentration prove both high-probability comparisons. On a fast path time four fits before step \(3s\), while on a slow path the first \(3s\) steps fit before time four.

For the complementary lower bound on slow passage probability, turn all core ones off and use the coherent dummy values of the reference. The resulting word satisfies every clause and is within \(d=\lceil s+s/500\rceil\) clone changes even from a perturbed start. At every failed marked row at least one of its choices corrects a remaining discrepancy toward this satisfying word. Within \(3s\) registered steps the probability of reaching it is at least \(3^{-d}\). Along such a sequence the registration rate up to the first pass is at least \(b\). Conditional on the embedded steps, the time to that pass is bounded by the sum of \(d\) independent rate-\(b\) exponentials. Since \(4b\ge 2s\), this sum is at most four with probability \(1-e^{-\Omega_\beta(k)}\). This gives the matching exponential lower bound for the clock deadline as well.

## Access from the passive law

The family of starting neighborhoods is recognizable from the actual clone word. Let \(p(x)\) be the total number of ones outside dummies plus the minority count in each six-site dummy fiber. Let \(a_j(x)\) count \(Q\) sites having one in slot \(j\) of their first core. The distance to the nearest reference with exactly \(s\) seeds in that slot is
\[
                       p(x)+s-2\min(s,a_j(x)).
\]
At physical zero the distance is \(20k+s\) for both \(j=0,3\). Each such canonical slot is zero and every dummy is balanced. The passive Hamming bound puts the actual initial word within \(k/100\) of the canonical one except with exponentially small probability. Thus a typical passive trajectory needs at least \(20k+s-k/100-s/500\) registered updates to enter either tested neighborhood. At every stopping time of the actual walk, entry to the slot-zero neighborhood gives a pass within another \(3s\) steps with exponentially high conditional probability. Entry to the slot-three neighborhood gives the opposite conditional bound for a *new* passage window. A subsequent surplus-bit estimate bounds passive entrance to either neighborhood by an exponentially small probability through every polynomial budget. [Passive initialization and native distance](receiver-protection-in-the-unit-rate-split-walk.md#the-earliest-possible-pass-and-its-probability) · [All-polynomial passive access bound](surplus-core-ones-on-the-passive-start-split-walk.md)

The checker reconstructs the two receiver segments from the signed row printer. It checks 1,600 colored block words against 921,600 original clone marks, scores 600 full configurations with possible adjacent runs, and compares 6,144 Hamming distances to exhaustive choices of seeds and coherent dummies. In a 512-site-per-shore run with all cells seeded the observed minimum loss by time four was 246 for slot zero and 482 for slot three, at cutoff 256. The probability bounds use the integer enclosures. [Window and distance evaluator](../experiments/split_walk_inlet_position.py) · [Printed controls and exact certificates](../experiments/check_split_walk_inlet_position.py)
