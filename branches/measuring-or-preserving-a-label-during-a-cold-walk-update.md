# Measuring or preserving a label during a cold walk update

The [rejected walk test](writing-a-public-sat-word-after-a-rejected-local-walk-test.md) can write the public target after a rare trigger. Its measured retries retain more than half the triggered probability on the two clean prints for the first time at a dyadic cap of $`2^{354}`$ destination measurements per leg. Flipping 31 of the repeated input signs changes that first cap to $`2^{17}`$. This comparison includes failed attempts and both signs of the final leaf.

There is a further distinction even when allowing arbitrarily many retries. Recording the outcomes can almost erase the coherence of an unknown label. With coherent controls and the same individually guarded walks, a different procedure flips any bit of a label in the leaf difference space and returns the controller to zero. It takes an inverse square root of the minimum squared overlap in amplification rounds. Access to this space, the motion within it, and finding a satisfying label are separate tasks.

Grant the hot preparation, leaf supply, target acquisition and controlled walk construction of `90168259a`. The [Lean scalar checks](../lean/ColdWalkLeaf.lean) at `72dd944a2` cover the walk cube and failure factor. We test the measured channel and its time cost independently of the reverse count at `b0f772640`.

## A measured leg with a spectator

Write $w$ for the cold weight. For data $x$ off the leaf let $`f_x`$ be the unit vector on the two corresponding words perpendicular to the positive conditional amplitude. Fix its phase by taking the leaf-zero component positive. Let $g$ be the analogous difference vector of the changed data bit with the leaf fixed to one chosen bridge value, orienting the data-zero component positively. Other data bits stay fixed in this four-dimensional space. A guarded cube of the lazy conditional walk on clean work acts as the reflection $`I-2P`$ for the corresponding difference projector $P$. A controlled cube between two Hadamards measures $P$.

The [independent test](../experiments/check_full_rejection_costs_after_a_cold_walk_leaf.py) at `b094afc5a` uses just one arc bit for hold or flip. Its rotation loads the two outgoing probabilities. The arc swap toggles the site on the flip arc. This is the same arc operation on the used support, completed unitarily on unused directions. Both measurement outcomes return clean work. We retain the full unnormalized matrices on a pair of sectors distinguished by a spectator bit.

For a leg from a unit vector $u$ to a unit vector $v$, write $`a=\langle v,u\rangle`$ real and $`p=a^2`$ strictly between zero and one. Try the destination, and after failure measure the old ray without rejecting either outcome before trying the destination again. Stop immediately on success or the $k$-th destination failure. The two-ray probabilities are also the alternating measurement calculation in [Marriott and Watrous, Theorem 3.3, proof on pages 10–12](https://arxiv.org/pdf/cs/0506068#page=10). Put $`r=p^2+(1-p)^2`$. The probability of completion and expected number of ray tests, starting before the first trial, are

```math
 R_k(p)=1-(1-p)r^{k-1},
 \qquad C_k(p)=1+\frac{1-r^{k-1}}p .
```

Indeed each extra pair of tests is paid with probability $`(1-p)r^j`$ for $`0\le j\le k-2`$. Even paths that exhaust the budget contribute. For two legs used in sequence their probability and cost compose by $`(P,C)(Q,D)=(PQ,C+PD)`$ when the second leg is reached on first success. There are at most $`2k-1`$ tests per leg.

For two spectator sectors let their signed overlaps be $`a,b`$. Write $`h=1-a^2`$, $`l=1-b^2`$ and $`D=hl+a^2b^2`$. After summing success histories but discarding their records the multiplier of the matrix element between the two labels is

```math
 ab\left(1+2hl\sum_{j=0}^{k-2} D^j\right). \qquad (1)
```

To see this, the first miss on the first sector leaves $`\sqrt h`$ times the unit vector proportional to $`u-av`$. Starting on this perpendicular ray, the two possible old measurements followed by success give amplitudes $`a\sqrt h`$ and $`-a\sqrt h`$. Followed by failure they give $h$ and $`a^2`$ on that same ray. Pair **identical** histories across sectors. Direct success contributes $ab$, each unsuccessful pair contributes $D$, and the first miss followed by a successful pair contributes $`2abhl`$. Taking $`b=a`$ recovers the diagonal law.

For spectator $s$, changed bit $x$ and leaf $y$ take the energy $`(s\oplus x\oplus y)+d(s\oplus x)`$. Transfer from data zero to one through the bridge with leaf zero. The two legs exchange the squared overlaps

```math
 q=\frac1{(1+w)(1+w^{d+1})},\qquad p=w^{d+2}q
```

between the two spectators. At infinite cap both diagonal masses are one, while the cross multiplier after the two legs is

```math
 pq\left(\frac{2-p-q}{p+q-2pq}\right)^2 .
```

It is about $`7.10\cdot10^{-9}`$ at $d=3$ and tends to zero with growing $d$ at fixed cold weight. The growing calculation is a channel comparison, outside a fixed degree cap when $d$ grows too far. The checker matches (1) through seven attempts on both legs, including a complex off-diagonal input, at fields 0, 1 and 3. This loss is compatible with the original procedure, which already measures the data before writing.

## Counting the clock from the input end

On each numbered print, mask $A$ touches all 60 data bits while mask $B$ replaces one by the leaf. There are 63 copies of $A$ and one of $B$. Let $j$ of the repeated right sides be flipped. The target is obtained by the original majority relation on the printed pairs. Provisionally set the leaf to its target value. Write $`a,b`$ for the two relative parities, with energy $`j+(63-2j)a+b`$.

Suppose there are $l$ ordinary positions before the omitted one and $`59-l`$ after it. Group initial data words by numbers $`i,h`$ of differing bits on these two runs and by the omitted-bit difference $c$. Their common starting parities are $`((i+h+c)\bmod2,(i+h)\bmod2)`$. Each individual word given the trigger has probability

```math
 \frac{w_h^{j+(63-2j)a}}{2^{59}(w_h^j+w_h^{63-j})}.
```

Here $`w_h`$ is hot. Summing over the initial leaf cancels its normalization. The one-step difference trigger has the same squared amplitude in every sector. Multiply the displayed probability by $`\binom li\binom{59-l}h`$. This prices all $`2^{60}`$ inputs. Every ordinary change toggles both parities and the exceptional one toggles only $a$. Skipped correct bits cost no bridge test. This suffices to evaluate each history of changes forwards, independently of the parent's backward sum.

For one change let $`U,V`$ be the unnormalized cold weights before and after with the leaf at the bridge value. The entering overlap squared is $`w^{1-b}V/((1+w)(U+V))`$. The second is obtained by reversing the change with its new parity. They follow from the two squared ray coordinates at the common word. Compose the pairs $`(R_k,C_k)`$ in order and average with the multiplicities above.

The independent intervals use 373 decimal digits with directed rounding on nonnegative products. For the two subtractions form the geometric power with opposite rounding and subtract as rationals. All 36 comparisons, including the shared bracket endpoints, give overlapping mass enclosures with the original reader. Checking the preceding dyadic caps as well establishes the first exponents below, since each completion probability is nondecreasing in its cap.

| Reversed signs | First exponent above one half | First above .95 | First above .999999999 | Expected bridge tests at cap $`2^{400}`$, bare | Decorated |
|---:|---:|---:|---:|---:|---:|
| 0 | 354 | 355 | 357 | $`2.7824\cdot10^{107}`$ | $`2.9391\cdot10^{107}`$ |
| 31 | 17 | 18 | 20 | $`1.44796\cdot10^6`$ | $`1.52936\cdot10^6`$ |

Here $`l=47`$ and 43 respectively on the bare and decorated layouts. Tests and completion in the table are conditional on the trigger. For the one-jump attempt let $`Q_1=(\sqrt{w_h}-\sqrt w)^2/((1+w_h)(1+w))`$. If $`P,C`$ are the averaged values, the **unconditional** verified mass and expected walk steps through the final write are

```math
 Q_1P,\qquad 3\big(1+Q_1(60+C)\big).
```

The 60 guarded reads are incurred only on a trigger. Add hot preparation, controller and final verification costs. For fresh repetitions through one success the expected total walk cost divides by $`Q_1P`$. The single-attempt probability at the largest cap is about $`1.01796\cdot10^{-8}`$. At cap one million on clean inputs it is about $`1.77\cdot10^{-26}`$. Initial dephasing increases the trigger as already calculated in the parent. The direct classical target is cheaper still.

For the actual verification the checker takes the same recovered signed sites and independently forces a pivot when both exterior literals fail. It starts the private path at one and flips it at the **last** true edge. Both leaf settings passed every clause on 20,530 named bits with 38,760 clauses and on 26,650 bits with 51,000 clauses. These finite repeated masks are separate from the growing expander example. Large powers were bounded arithmetically, without executing those clocks.

## Keeping the label coherent

Assume now coherent controlled access to each of the individually guarded cubes and reversible gates on the controller. For an arbitrary superposition of the $`f_x`$, possibly entangled with a reference, the controller can add any bit of $x$ to a control bit. Use the leaf cube enabled on that data bit between Hadamards on the control. It acts as a controlled change of sign on the entire data sector. This reads a computational label coherently without measuring it.

To flip site $i$, copy the data label by these gates. Compute both squared overlaps reversibly from that copy and the received rows, without evaluating a witness test. Use a common integer $L$ with $`L\ge1/\sqrt{p_{\min}}`$ for a lower bound $`p_{\min}\gt0`$ on every leg. Work first with the ideal exact rotations. For each leg of overlap squared $p$ use the calibration of [Brassard, Høyer, Mosca and Tapp, Theorem 4](https://arxiv.org/pdf/quant-ph/0005055#page=10). Set the probability of one on a control coin to

```math
 \frac{\sin^2(\pi/(4L+2))}{p}.
```

This is at most one. In each sector reflect about the **source** ray with that coin state, and change the sign on the **destination** ray with coin one. Both use only controller rotations, controller-conditioned cubes and the prescribed site guards. The source reflection uses the inverse coin rotation, a phase on the source with coin zero and restoration, including the overall minus sign for reflection about the source. The two values of the copied bit select between the two guarded leaf cubes. The other cube uses the chosen bridge value as its enable. No operation addresses the other system bits individually except their guarded reads.

Apply the destination sign and then the source reflection for $L$ rounds. In the span of the good and bad components of the prepared state these increase the initial angle $`\pi/(4L+2)`$ to $`\pi/2`$. The source projector restricted to the fixed outside data is rank one with the coin prepared, even though the global projector has many sectors. The output is the destination ray with coin one and the sign of the real overlap. Reset the coin and repeat for the other leg. With the stated orientations the two overlap signs multiply to minus one, since the two different data bits have opposite signs on the bridge and the leaf coordinate is the same. Correct this phase also on a coherently enabled update. Uncompute numerical work from the saved input label, flip its copied bit, and erase the copy by querying the new label. This implements the bit flip on every column with the same phase. Linearity preserves any reference system.

For $N$ sites the cost per coherent data-bit change is $`O(N+L)`$ controlled walk steps plus reversible arithmetic. With maximum retained degree 128 and a degree-one leaf one may use $`p_{\min}=w^{129}/4`$ from the parent. For $J$ changes and total operator error $`\delta`$ on the initial subspace, budget each walk and rotation to error at most a constant times $`\delta/(J(N+L))`$ by telescoping. Rational conditional weights and the calibrated angles can be approximated to this tolerance in polynomial bit cost. One may double the chosen $L$ to stay away from coin probability one. The comparison assumes the public weights, their energy bounds and coherent controlled walk selection. A single fixed random-site walk would require another argument.

On the prints the minimum across the local changes and both legs is $`w^{65-2j}/((1+w)(1+w^{64-2j}))`$. It occurs at an ordinary change from two zero syndromes. The eight local cases give the same minimum by direct substitution. Rounding its inverse square root up gives fewer than $`2^{177}`$ rounds for the clean print and 286 at 31 flips. [The coherent test](../experiments/check_coherent_changes_inside_the_cold_leaf_difference_space.py) checks those integer bounds and separately runs all label columns on the small spectator examples with both bridge choices. At up to 12,276 rounds per leg the norm discrepancy including the coin and copy was below $`2.5\cdot10^{-11}`$.

This calculation concerns an unknown **input** label. It supplies no useful target on an arbitrary SAT formula and no reason to expect a verified label without such a target. The initial difference-space trigger is still charged. Replay each linked Python script under Python 3.14 with NumPy. The small unitary comparisons are floating-point tests, while the cost and phase statements above are analytic.
