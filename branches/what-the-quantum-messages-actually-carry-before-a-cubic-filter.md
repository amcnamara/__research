# What the quantum messages actually carry before a cubic filter

[A common bandwidth across all true wire spectra](the-entropy-of-the-messages-after-a-cubic-challenge.md) prices the marginal entropy in one operator estimate. The bound holds for arbitrarily many rounds.

[Erasing cubic directions](what-a-cubic-verifier-can-still-charge-after-erasure.md) keeps the same causal message price and changes the target incidence. Transverse erasure in a quadratic extension gives a sharp three-halves coefficient.

[Larger insertion tests](how-many-message-projections-can-pass-the-same-cubic-herald.md) have a sharp order for inverse-polynomial success if the full unnormalized successful vector is preserved. Three wires already defeat testing each pair.

The [coherent continuation bound](what-crosses-a-cut-before-the-cubic-tape-is-read.md#model-and-price) charged each transmitted register by its dimension. One can instead pay for an occupied subspace and add the probability outside it to the squared tail budget. The coefficient is sharp even for a product input. Retrospective tests of the accepted output fail on a round trip with just **two messages per cut**. Restricting those tests to compatible final records gives a positive result.

## True incoming marginals

Use the ordered pure blocks, continuation, binary guards, cubic target $`S_b`$, filter $D$ of probability $`p\gt0`$ and notation of the [earlier result](what-crosses-a-cut-before-the-cubic-tape-is-read.md). Keep its physical protocol assumption. At each cut $j$, account for every crossing classical control in $`C_j`$ and consider the chronological quantum transmissions. Pad with one-dimensional idle sends for shorter schedules. The send direction, local identities of the registers and available subspace are determined by the earlier classical crossing record, including any routing information.

At send $s$ with classical past $u$, choose an orthogonal projector $`P_{jsu}`$ on the message of rank $`d_{jsu}\ge1`$. Let $`\rho_{jsu}`$ be its **unnormalized density matrix before the send in the original protocol**, of trace equal to the probability of $u$. This includes paths destined to be rejected. Write

```math
 B_j=\sum_{s,u}\mathrm{tr}\big((1-P_{jsu})\rho_{jsu}\big),\qquad
 q_j(C_j)=\sum_s\log_2 d_{jsu_s},\qquad
 B=\sum_{j=1}^{m-1} B_j.
```

Here $`u_s`$ is the past at that send along the realized record. The best local choice for a prescribed dimension keeps the largest eigenvalues. In an eigenbasis the captured trace is a weighted sum of diagonal entries between zero and one whose sum is the chosen rank. A coherent control still in private memory cannot give the receiver a free choice of subspace. For instance an unreported uniform classical letter sent as an orthogonal state has pure conditional messages given the private letter, but its actual density is maximally mixed.

Let $`\Delta`$ be the sum of squared input Schmidt tails past rank $R$. For each $`0\lt\epsilon\lt1`$ form lists and select cuts $`I\lt J`$ as below. Let $`t_J`$ be the later permission action, including the option of [discarding dead rows](compressing-cubic-crossings-by-their-actions-on-prefixes.md#equality-of-prefix-actions). In bits under retention,

```math
 \begin{aligned}
 H(Y) &\le I(Y;I,J,C_I,C_J,t_J)+\mathbb E[q_I(C_I)+q_J(C_J)] \\[0pt]
 &\quad+\log_2(24R^2/\epsilon^3)+\tfrac12+
 \frac{(\sqrt{(m-1)\epsilon}+\sqrt{\Delta+B})^2}{2p}.
 \end{aligned}
 \qquad (1)
```

In particular, with $`m,R,1/p`$ polynomial in $b$, take $`\epsilon=p/(m(b+1)^2)`$. If the first line is sublinear and $`\liminf H(Y)/b\ge\alpha`$, then $`\liminf(\Delta+B)/(bp)\ge2\alpha`$.

## Why the sum is on the original trajectory

Fix one cut. Purify all local instruments with a separate read-only copy of every classical record, dilating isometries to unitaries on padded spaces. A measured choice is a direct sum over orthogonal histories. At each send insert the direct sum of its projectors controlled by the actual past. These insertions define an analysis vector. There is no division by its norm.

Start this vector from the unnormalized best input truncation of rank at most $R$ at this cut. The squared error starts at $`\tau_j`$. Unitaries preserve the distance. For original vector $x$, current approximation $y$ and common projector $P$, the [archived projection step](sequential-projection-disturbance.md#splitting-the-interval-between-the-endpoints) is

```math
 \|x-Py\|^2=\|P(x-y)\|^2+\|(1-P)x\|^2.
```

The last term sums the true marginal losses at this send. Hence the final squared error over **all records together** is at most $`\tau_j+B_j`$ and the final squared norm is at most one. Fixing the actual crossing transcript, each inserted projector decomposes into $`d_{jsu}`$ rank-one wire terms. They separate the sender from the receiver in each summand. The [rank calculation](../lean/CoherentTapeCrossing.lean) gives rank at most $`R\,2^{q_j(C_j)}`$ across that cut. The only inputs to the [two lists and weighted count](what-crosses-a-cut-before-the-cubic-tape-is-read.md#proof-across-transcripts) are these rank caps, the total squared norm bound and the total squared error bound. Use the projected vector there in place of the image of the input truncation. This proves (1).

This is a statement about the unmodified protocol. It needs neither an efficient eigenbasis finder nor an implementable online compression algorithm. The cuts may use different analysis vectors. Summing errors along the whole trajectory is essential even when rank is charged only at the two selected cuts.

## When the terminal record can guide the choice

There is a second valid test for an entire cut. Choose each subspace using the **complete** crossing transcript $c$, possibly unknown at the send. For each fixed $c$, extend the choices to ordinary wire projections on the padded execution, acting as the identity on incompatible classical prefixes. Keep the same choice on every path compatible so far. In the terminal space denote the projections transported by the remaining original unitaries by $`Q_{sc}`$. They can fail to commute with each other. Let $`F_c`$ project onto final classical record $c$, and let $x$ be the full original final state. Require

```math
 [F_c,Q_{sc}]=0\quad\text{for every }s,c.
```

Now (1) holds with $`q_j(c)`$ the sum of log ranks chosen along $c$ and

```math
 B_j=\sum_{s,c}\|F_c(1-Q_{sc})x\|^2.
```

Indeed, for the terminal image $y$ of the input truncation, the comparison in record $c$ is $`F_c Q_{nc}\cdots Q_{1c} y`$, with $n$ sends. This equals the actual projected contraction for that fixed transcript by cancellation of the intervening unitaries. Its rank estimate holds separately. Move $`F_c`$ to the right, so its squared norm is bounded by $`\|F_c y\|^2`$. Apply the projection identity to $`F_c x,F_c y`$ with the indicated ordered projections, then sum over records using orthogonality. [CommutingWireReadout.ordered](../lean/CommutingWireReadout.lean) checks this squared-error inequality for an arbitrary linear readout commuting with every indicated orthogonal projector. The causal test above requires no commutation with later records.

For example, prepare a local Bell pair, send one qubit, never touch the sender's copy again except to report its computational value at the end. The best causal rank-one cost is $`1/2`$. The late sender record commutes with the sent basis projections in the common dilation, even if the receiver rotates that qubit. Conditional rank-one cost is zero, with the sender's record still charged in (1).

## A false retrospective estimate with no individual errors

Drop only the commutation requirement from the terminal test. The following counterexample uses the [three-box comparison in Leifer and Spekkens, equations 1 and 2](https://arxiv.org/pdf/quant-ph/0412178#page=2), with the pre- and postselected directions interchanged. We grant that interference. The additional issue is transporting an entire uniformly distributed graph label through every cut with those same three paths.

Let $`N=2^b`$, $`b\ge1`$. Start from a product state. Put $`2b`$ tape sites between two endpoints and open all guards. The middle columns are identity bits. The first site's column toggles a fixed bit in the **output** half. The last site's column is zero. Each wire has basis $`0,A_x,B_x`$ for $`x\in\mathbb F_N`$, with zero denoting idle. The left endpoint prepares local memory and one outgoing wire in the state

```math
 \frac{1}{\sqrt3}\left(|0,0\rangle+
 \frac{1}{\sqrt N}\sum_x(|A_x,A_x\rangle-|B_x,B_x\rangle)\right).
```

The wire travels right. Each middle site writes its bit of $`(x,x^3)`$ by reversible addition if the wire is occupied. At the right endpoint map the incoming symbol into private work and a return wire by the isometry

```math
 |0\rangle\mapsto N^{-1/2}\sum_x |x,A_x\rangle,\qquad
 |A_x\rangle\mapsto |x,0\rangle,\qquad
 |B_x\rangle\mapsto |x,B_x\rangle .
```

The images are orthonormal. On the way back add the same bit only for type $A$. Thus every path writes each bit exactly once. The left memory and return wire form one of the three pairs $`(0,A_x),(A_x,0),(B_x,B_x)`$. Relabel them reversibly by $x$ and path number. The final path separates from the uniform graph and the two copies of $x$, in direction $`(1,1,-1)/\sqrt3`$. Project the path onto $`(1,1,1)/\sqrt3`$, writing zero on success and one on failure at the left endpoint. Announce success or failure through the chain after the return. Exact graph validity is precisely success. Hence $`p=1/9`$ and $`H(Y)=b`$.

Before every send in either direction, the true marginal is diagonal with idle probability $`1/3`$ and every occupied symbol of probability $`1/(3N)`$. The left memory separates the outgoing symbols. On return the left memory and right copy together separate all paths and letters. Idle is the **unique leading eigenvector**.

For the future success record choose the idle projector for both sends. For failure choose the identity. Inserting only one idle projection retains just one positive path, with exactly the original unnormalized success vector. Hence every term in the proposed retrospective cost vanishes. Using both idle projectors eliminates every path. The success comparison vector is zero. The classical announcements are fixed on retention, and the selected quantum costs under this test are zero. Even allowing $`O(\log b)`$ bits for the cut locations, (1) would contradict $`H(Y)=b`$ at $`R=1`$. The physical forward charge for the two idle projections is $`4/3`$ at each cut. Dephasing the path removes cancellation, giving success $`1/3`$ before insertion and $`1/9`$ after one insertion.

## Sharp physical sending cost

Prepare the [rare graph state](reading-the-squared-schmidt-tails-of-an-affine-cubic-sampler.md#sharp-mass-including-rare-success) locally at the first site. The input before that preparation is product across every cut. Emit the first tape qubit, send all remaining qubits as **one** register to the next site and repeat. The decoder is the identity and retention is exact graph membership. The outgoing density at cut $j$ is the suffix reduced density of the specified state. Consequently with rank-one message projections the summed spectral charge is exactly the old rank-one sum of squared tails, with no charged dimensions or classical records. The raw total is $`b(2b-1)`$ transmitted qubits. At $`p=b^{-2}`$ and fixed $`0\lt\alpha\le1`$, the retained entropy ratio tends to $`\alpha`$, and $`B/(bp)\to2\alpha`$. Thus even $`B=o(1)`$ can accompany linear retained entropy. This example concerns the width of the actual sends and assumes local preparation of the stated state.

## Checks and comparisons

[The direct replay](../experiments/occupied_quantum_messages_before_a_cubic_readout.py) traces both wire directions at $`b=3,5,7`$. All 66 individual projections preserve the success vector and projecting both directions at each of 33 cuts gives zero. The commuting late record gives zero error. In 64 causal exchanges on two three-bit halves, a weak intermediate measurement chooses the return subspace. The compressed commutator norm is at least 0.44978. The receiver work remains in the output matrix on its actual side. The largest unnormalized squared error is 0.055323 to six decimals, and the largest charged bound is 0.062602. Every trial checks its own error, norm and rank inequalities within $`5\cdot10^{-11}`$. The suffix stream checks marginal singular values through seven bits. The analytic spectrum at 511 bits gives 521,731 physical qubits and $`B/(bp)=1.24633072`$ for $`\alpha=5/8`$. Lean 4.19.0 with pinned Mathlib checks `lean --trust=0 -DwarningAsError=true lean/CommutingWireReadout.lean` using only propositional extensionality, choice and quotient soundness. The dilation, communication and entropy applications remain mathematical arguments.

For gentle sequential measurement, [Gao, Physical Review A, v2 Theorem 1](https://arxiv.org/pdf/1410.5688v2#page=3) bounds failure by four times the sum of original losses, and [O'Donnell and Venkateswaran, preprint v2, Theorem 1.3](https://arxiv.org/pdf/2103.07827v2) relate success and fidelity to that sum. The archived identity at `956d99050` already suffices for the unnormalized vector estimate. [Berta, Christandl and Touchette, IEEE Transactions on Information Theory, v3 Proposition 2](https://arxiv.org/pdf/1409.4338v3#page=20) lower-bound forward communication for one-shot redistribution with feedback. That task requires transmitting a prescribed state with a reference. Here the target is arbitrary dispersion of the retained computational output, with every direction and herald priced. Neither the projection identity nor the three-box interference is a novelty claim. This bounds resources for samplers, with no new requirement that a witness procedure spread its answers over many labels.
