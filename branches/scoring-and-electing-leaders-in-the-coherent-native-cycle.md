# Exact scoring and leader election on the coherent native cycle

On the repeated alternating-head cycle with even $k$ and the original penalty $`t=2^{-256}`$, a single translation-equivariant native circuit followed by exact target conditional completion has **deterministic polynomial-bit normalized atom scores and full reverse importance moment $`1+o(1)`$**. Its native cost depth is $`O(\sqrt{k}\log^{3/2}k)`$, with product input, one shared coherent anchor, no head edits, and no retries. Both native printers are covered. On the explicit $k=1024$ setting below the certified full moment is less than $1.00419$. The circuit elects the marked site with the lowest identifier, detects unsuccessful traversals reversibly, and reports a fair head array on failure. It uses the iid marker law. The smaller depth for a constant-cost *dyadic* marker proposal uses a separate geometry. [Original iid traversal](broadcasting-marker-orientations-on-the-native-alternating-cycle.md) · [Streamed dyadic construction](streaming-a-marker-address-between-native-heads.md)

## Computing and distributing an exact population count

Let $`S=\sum_i v_i`$ for one Boolean flag at each site and $`w=\lceil\log_2k\rceil+1`$. Prepare $w$ clean banks of one digit per site. We will store every binary digit of $S$ at every site while returning the anchor to zero. In the two original negative closing rows of an addressed clause block the two pad signs are opposite. Exactly one incurs loss precisely when its last path bit and the common anchor are both one. Giving both rows the same angle realizes a controlled phase of this angle on each such pair, independent of the pad.

Suppose digits $`s_0,\ldots,s_{j-1}`$ have been copied to every site. Apply a Hadamard to the anchor and one commuting cost layer with angles $`\pi/2^j`$ on the flag bank and $`-\pi 2^i/(k2^j)`$ on each previous digit bank $i$. On an anchor-one branch the phase is
```math
 \exp\big[-i\pi(S-\textstyle\sum_{i\lt j}2^i s_i)/2^j\big]=(-1)^{s_j}.
```
The second Hadamard writes $`s_j`$ onto the anchor. A Hadamard on each new digit, the $`\pi`$ closing-row phase on its bank, and inverse Hadamards copy the bit everywhere. Reverse the anchor extraction to restore it to zero. Each digit uses three native cost layers and four anchor Hadamards. The argument on each flag word gives a phase-free reversible operation on coherent superpositions and spectators. Since the original row model permits arbitrary addressed angles, all these angles are available as exact rational multiples of $`\pi`$ with $`O(\log k)`$-bit descriptions. Comparison with a fixed integer uses the count bits and can be uncomputed with the inverse counter. [Native compiler](../experiments/counting_marked_sites_with_the_native_anchor.py) · [Literal phase and superposition checks](../experiments/check_native_anchor_population_count.py)

## Making the traversal success event part of the circuit

Use the original gap limit $`L=\min(k,r(\ell+4))`$ and hop cap $`M=\min(k,1+\lceil8k/r\rceil)`$, where $`\ell=\lceil\log_2 k\rceil`$. Mark candidates independently with probability $1/r$, attach iid uniform identifiers from $`B=2^{2\ell}`$ values, and prepare the iid thermal edge differences $D$ and fair value array used by the original traversal.

In the elected version determine the smallest candidate identifier bit by bit, most significant first. Test whether any candidate agrees with the chosen prefix and extends it with a zero, using one zero-count comparison on the corresponding flags. Store the next prefix bit everywhere. Mark all candidates matching the completed minimum as leaders. If there are none, or if the minimum is tied, the subsequent unique-leader check fails. Election takes $`O(\ell^2)`$ local and native cost layers: there are $`2\ell`$ comparisons, each with one $`O(\ell)`$ count, an equality-to-zero test, and a reversible $`O(\ell)`$ local prefix comparison. The nonelected version retains the independent leader bits of the original program and includes their sites among the marks.

During each original hop, temporarily broadcast the current sender's identifier and presence. Each marked **non-sender** whose identifier matches the present message records a conflict. Keep the time of the first conflict locally using a controlled transposition of timestamps zero and $t$ at hop $t$. Restore the comparison bits and the temporary message before executing the original hop. This costs $`O(\ell)`$ operations per hop. It works even if later simultaneous senders cancel in the broadcast: the earliest sender with a duplicate identifier already exposed a different, non-sending marked site.

At the end count the leaders, the marks, and the sites with a found predecessor and zero conflict timestamp. Accept exactly when there is one leader, at most $M$ marks, all $k$ sites qualify, and $D$ has even parity. The last bit uses one ordinary parity broadcast. To see equivalence with the original success event, condition on a unique leader, the cap and coverage of all strictly preceding windows. If identifiers are distinct, the traversal proceeds clockwise with one sender, finishing within $M$ hops with no conflict. If there is a duplicate, follow the cycle from the leader to the first mark whose identifier also occurs elsewhere. Every previous sender has a globally unique identifier, so this mark becomes the sole sender at its turn, no later than the number of marks. Its duplicate records the conflict. The failed preliminary guards already force rejection on all other geometries. This argument includes collisions away from the leader.

On success, report the computed heads. On failure, report the preserved initial fair value array by a local controlled selection at each site. Although its bits orient a successful run, the success event depends only on the candidates, leaders, identifiers and differences. Thus this array is uniform conditional on failure. All gates and the selection respect a shift by **one** site. There is one output on every trial.

The [printed gate compiler](../experiments/scored_marker_native_gates.py) uses seven fixed local work flags and the report bit, a conflict-time bank, and the optional $`2\ell`$ elected-prefix bits in addition to the original logical token registers. The population flag and its $w$ data slots reserve only their last path wires. The first three blocks retain the live shift bit and its pinned second port, the two original bus bits and their two pinned pads. All other private wires, including eligible wires in these three blocks, can store data. The original local private swap routes each value to its block's first port and back with the anchor zero. Each site provides at least $`40\ell`$ private wires. In elected mode the data registers, population slots and six original reserves total $`16\ell+39`$, at most $`40\ell`$ already at $k=4$. The new algorithm uses $`O((L+M)\ell+\ell^2)`$ native depth; the one-site-mixer compilation of block swaps adds only a fixed factor. The resource counts use native cost layers with commuting addressed rows, as in the original model.

## An exact score on every microscopic word

Let $`A_h=[z^k](z+\cdots+z^L)^h`$ count ordered lists of $h$ permitted cyclic gaps summing to $k$. Write $`d_h=(B)_h/B^h`$ for identifier distinctness. Conditional on one **independent** leader, fix that leader as the start of the gap list. The remaining $h-1$ marks are candidates among the other $k-1$ sites. This gives the geometric success probability before testing $D$,
```math
 g_{\rm ind}=(1-1/k)^{k-1}
     \sum_{h=1}^M A_h (1/r)^{h-1}(1-1/r)^{k-h} d_h .
```
In the elected case the successful marks are exactly the candidate set. There are $`kA_h/h`$ labeled sets: choose a starting site and an ordered composition and divide by the $h$ possible starting marks. Each set has a unique elected leader when the identifiers are distinct, so
```math
 g_{\rm elect}=\sum_{h=1}^M\frac{kA_h}{h}(1/r)^h(1-1/r)^{k-h} d_h .
```
These formulas include a single mark, the wraparound gap and $r=1$. Iterating bounded compositions with a sliding sum gives all $`A_h`$ in $O(kM)$ integer operations. Their bit lengths and all rational factors and sums are polynomial in the input length.

Let $`\theta`$ be the known native odds of an equal head pair and $`P_X(x)=\theta^{\#\text{equal pairs in }x}/[(1+\theta)^k+(1-\theta)^k]`$. For either choice of $g$, the total success probability is
```math
  s=g\,[1+((1-\theta)/(1+\theta))^k]/2.
```
On success the leader supplies a fair initial bit independent of the even-conditioned differences. The normalized head proposal is therefore $`sP_X(x)+(1-s)2^{-k}`$. With the exact conditional on all remaining native bits, the probability of a complete word $(x,y)$ is exactly
```math
 Q(x,y)=P(x,y)\left[s+\frac{1-s}{2^kP_X(x)}\right].
```
The true score $P(x,y)$ is the known rational native weight divided by its exact partition. Thus every atom can be scored deterministically in polynomial bit time. The full moment $C(P,Q)$ lies between one and $1/s$. Exact classical simulation of a proposal draw with rational product probabilities and conditional completion takes expected polynomial bit time. [Scored proposal and exact draw](../experiments/scored_marker_broadcast.py) · [Independent geometry and complete atom scores](../experiments/check_scored_marker_broadcast.py)

## Cost with elected marks at the original penalty

Take $`r=\lceil\sqrt{k/\ell}\rceil`$. In the elected construction there is no candidate with probability at most $`e^{-k/r}`$. The chance of exceeding the cap is $`e^{-\Omega(k/r)}`$ by the binomial upper tail. A union bound gives at most $`ke^{-(\ell+4)}`$ for a gap failure when $`L\lt k`$; when $L=k$ a nonempty set always covers. For iid uniform identifiers the chance that a pair of candidates collides is at most $`\binom{k}{2}/(r^2B)=O(\log k/k)`$. At the original strengths $`\theta\lt k^{-250}`$. Since $k$ is even, odd difference parity requires at least one equal edge, with probability at most $`k\theta`$. These estimates give
```math
 1-s=O(k^{1-1/\ln 2}+\log(k)/k),\qquad
 C(P,Q)=1+O(k^{1-1/\ln 2}+\log(k)/k).
```
The native cost depth is $`O(\sqrt{k}\log^{3/2}k)`$. For $k=1024,r=11$ the exact composition sum puts $`g_{\rm elect}`$ between $0.99584$ and $0.99585$, and $`k\theta<2^{-2000}`$. This gives the stated finite bound $`C(P,Q)<1.00419`$. Under independent leadership at this spacing $`g_{\rm ind}\to1/e`$, and the corresponding exactly scored proposal still has bounded cost. The depth estimate for the elected, scored circuit does not assume a probability formula for dyadic marker placements. The smallest coherent depth and the general SAT question remain open.

On a four-site ring the native compiler for the independent-leader version emits 16,176 cost layers; the elected version uses 17,250. Complete circuit replays on each printer check an elected winner with two thermal walls and a fallback caused by a duplicate nonminimum identifier. The tests also cover a tie for the minimum, windows ending across the seam, a binding mark cap, and nonzero destinations in the reversible count comparison. [Compiled layouts and native replays](../experiments/check_scored_marker_gate_layout.py)
