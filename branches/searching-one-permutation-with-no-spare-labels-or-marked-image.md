# Searching one permutation with no spare labels or marked image

**Result.** The [signed forward search](training-without-inverting-a-mixer-that-relabels-its-work.md#what-the-signed-monitor-enforces) on exactly $d$ labels with a fixed plain permutation and independent mark needs at most $`O(d^{3/4})`$ early forward calls for constant probability of a verified submission. This is a worst-case guarantee and applies to the uniform mean. No image of the mark is supplied, and no inverse calls, phases on the hidden columns or additional query positions are used. Thus the linear lower bound for the [padded family](training-without-inverting-a-mixer-that-relabels-its-work.md#plain-permutations-with-additional-input-positions) cannot survive this change. The gap to the square-root lower bound remains open.

The main observation is that **only one successful image per batch needs to be erased**. A successful branch has the input label available and the receiving label in a register. Those are precisely the ingredients for a short forward erasure.

## Comparisons

[Holman, Ramachandran and Yirka, Theorem 2](https://arxiv.org/pdf/2504.03620v1#page=3) give order $`\sqrt d`$ in-place calls when the receiving label is known. [Their Section 4, Lemmas 8 and 9 and Corollary 10](https://arxiv.org/pdf/2504.03620v1#page=14) also address coherent simulation of an inverse. This second comparison suggested combining a large batch and a single expensive cleanup, as in the [limited inverse procedure](counting-scarce-inverse-calls-in-a-signed-work-search.md#reversing-one-trial-in-a-batch). Below a direct contraction specifies the exact amplitude on success, so the bound needs no accumulating approximation claim about an inverse circuit.

[Elbassioni, Gajjala and Ray, Corollary 5.5 and Lemma 5.7](https://arxiv.org/pdf/2609.03628v3#page=18) supply the sparse completion and recording comparisons used for the padded lower bound. The construction here has no private pools of extra positions. Also, in [Embedded PermInv, Definition 11 and Conjecture 13](https://arxiv.org/pdf/2504.03620v1#page=19), a search over order $N$ candidates has permutation domain of size $`N^2`$. The erasure below is priced in the size of that domain. It would already cost order $N$ there. These statements do not settle that conjecture.

## Signed operations

Let $d$ be a power of two at least two. Label $j$ uses the known word unitary $A$. Other labels use $B$. Then the oracle applies the same unknown permutation $`\pi`$ on the work in every call. Controlled forward calls are allowed. The initial candidate is uniform on the work and uses the report phase $`\mathrm i^{t\oplus\sigma}`$ on uniform words. As in the [eight-clause test](counting-early-verifier-queries-for-a-single-report-phase.md#one-signed-verifier-with-a-hidden-accepted-direction), this word goes to the accepted word through $A$ and a fixed orthogonal word state through $B$. All admissible report phases have zero acceptance through $B$, by the two aliases. The original success is $1/d$, with normalized pulled-back work $`|j\rangle`$ and unit squared transition norm.

A signed probe can keep its input label by a basis copy. The original verifier supplies the success flag coherently, and conditional on it the known word can be removed. This leaves a copy of the input, its outgoing image and the flag. A distinct choice of initial word gives a plain query to $`\pi`$ for the same price. Use a common positive eigenvector of $`B^\dagger A`$ and remove the known resulting word. Specifically, taking $`v_\pm=(\cos(\pi/8),\pm\sin(\pi/8))`$, use any target state, $`v_-`$ on the first control, one on the second and $`v_+`$ on every index. The first control factor $XZH$ has eigenvalue $-1$, the second factor $Z$ has eigenvalue $-1$, and each index factor $H$ has eigenvalue one. All these operations are independent of the mark and permutation. In trigonometric expressions $`\pi`$ denotes the circle constant.

## Clearing an unknown image

On a single successful history keep $j$ and put $`r=\pi(j)`$. The circuit can compare an address against the saved $j$ without measuring which histories succeeded. The live register of the erasure consists of a blank amplitude $x$ and a nonblank vector $v$. Start with $x=0$ and $`v=|r\rangle`$. Let $h$ be uniform on the $d$ addresses, $`s=1/\sqrt d`$, $`q=1-s^2`$ and $`y=\langle r|v\rangle`$.

1. On the blank branch prepare two copies of a uniform basis label $z$, rejecting $z=j$. Apply the plain forward permutation to the first label. This gives $`xs\sum_{z\ne j}|\pi(z),z\rangle`$. On the nonblank branch put $`v\otimes|j\rangle`$ in those registers. The second register now determines the branch by equality with $j$, so erase the branch flag coherently.
2. Apply the plain forward permutation to the second register. Reject unequal labels and clear one of two equal labels by XOR. The remaining vector is
```math
 xs\sum_{z\ne j}|\pi(z)\rangle+y|r\rangle
     =xh+(y-sx)|r\rangle .
```
3. Split off its component along $h$ as blank and keep its perpendicular component as nonblank. Hadamards and a coherent zero test implement this split. In particular the next erasure step will discard any perpendicular amplitude on labels other than $r$.

Each rejection can be heralded. No rejection is renormalized in the calculation. The update is

```math
 x'=qx+sy,\qquad
 y'=y-sx'=q(y-sx).
```

Let $`\theta=\arcsin s`$. The coordinates $`(\sqrt q\,x,y)`$ undergo a planar rotation by $`\theta`$ with common attenuation $`\sqrt q`$. At $`T=\lceil \pi/(2\theta)\rceil`$ stop and retain only the blank output. The amplitude, including all earlier failures, is

```math
 \beta=q^{(T-1)/2}\sin(T\theta)
 \ \ge\ q^{T/2}
 \ \ge\ 1-\frac{T}{2d}
 \ \ge\ 1-\frac{2}{\sqrt d}.
```

The sine is at least $`\cos\theta`$, $`2\le T\le 3\sqrt d`$, and Bernoulli's inequality applies. The stop index can be computed exactly as the first nonpositive second coordinate. In units of $`(sx,y)`$ iterate integer numerators from $(0,1)$ by $`(a,b)\mapsto((d-1)a+b,(d-1)(b-a))`$ with a new denominator factor $d$ per iteration. Their bit cost is polynomial in $T$ and $`\log d`$. The erasure uses $2T$ forward slots. Crucially its retained amplitude has no phase or magnitude dependence on the labels. All auxiliary positions are clean on the retained branch.

## Pay that cost once per batch

Take $b$ the largest power of two at most $`\sqrt d`$, and $`u=\sqrt{b/d}`$. Use the [replenished batch](counting-forward-calls-with-cyclic-column-phases.md#replenish-a-batch-with-a-miss). It maps blank to $`h^{\otimes b}`$. On a live address vector it projects perpendicular to $h$, inserts the result at one uniformly superposed position among the $b$ copies and erases the position by coherent tests for the perpendicular slot.

Use $b$ signed probes with input copies. Reject more than one hit. On zero hits return blank with all miss registers left over. On a unique hit remove its known word, keep its input address, and use the eraser on its output work. As before, the hit position is uniform by symmetry, and moving it to the end leaves the remaining slots in their original relative order. With the position erased and the image cleared, refill that position with a fresh signed probe on a uniform address, requiring a miss. This succeeds at amplitude $`\sqrt q`$. Both histories discard precisely $b$ copies of the same normalized state

```math
 \frac{1}{\sqrt{d-1}}\sum_{i\ne j}|i,\pi(i)\rangle .
```

The eraser and refill can be controlled by the hit flag. The surviving nonblank output carries the saved $j$, so the live register itself encodes the flag. No image was given on input. One outer step costs at most $b+2T+1$ forward slots. Its two real amplitudes from blank and the marked label evolve by

```math
 \binom{X'}{Y'} =
 c\begin{pmatrix}1&-u\\ \beta u&\beta(1-u^2)\end{pmatrix}
 \binom{X}{Y},
 \qquad c=q^{b/2}.
```

The unmodified hit row of the earlier batch has simply acquired the erasure amplitude. No branch label may be measured before the interference.

For $`u\le1/32`$, we have $`c\ge1-u^2`$, $`\beta\ge1-4u^2`$ since $`b\ge\sqrt d/2`$, and $`c\beta\ge1-5u^2`$. Start from $(1,0)$. As long as $`X\ge7/8`$ and $`Y\ge0`$ the blank loses at most $2u$ and the marked amplitude gains at least $u/2$. For the latter, both $X$ and $`c\beta`$ are at least $7/8$, while the coefficient of the old marked amplitude loses at most $`6u^2`$. Amplitudes have magnitude at most one by contraction. Therefore $`L=\lfloor1/(16u)\rfloor`$ steps give $`Y\ge Lu/2\ge1/64`$. This is an unconditional success probability of at least $1/4096$. Larger $u$ implies $`d\lt 2^{20}`$, where exhaustive probing still costs at most $`32d^{3/4}`$ calls. The growing schedule has $`L=O(d^{1/4})`$ and $`b+2T+1=O(\sqrt d)`$. A constant number of independent attempts give any fixed success probability below one. The trial uses the measured label and one fresh forward call on the required report phase. The gate and space overhead is polynomial in the query count and signed input length.

Even giving away the full permutation would still leave the [ordinary marked search lower bound](counting-early-verifier-queries-for-a-single-report-phase.md#exact-oracle-optimum) of order $`\sqrt d`$, since the mark is independent. If the implementation exposes an equality gate for $j$, that comparison reveals $j$ directly. The signed clauses also have an elementary classical solution. The improvement concerns only forward access to a hidden operation.

## Controls

[Direct checks](../experiments/searching_one_permutation_with_no_spare_labels_or_marked_image.py) first compared two ordered histories with one hit in two uniform probes. Their vectors are orthogonal before moving the hit. After sorting they coincide, yielding probability $3/8$ at $d=4$. Projecting the image of a single hit onto a presumed zero label instead would retain mean mass only $1/16$, compared with $1/4$ before the projection.

Both signs and all 96 pairs of permutation and independent mark per sign at $d=4$ passed the signed tests. Including sizes 8, 16 and 64 gave 216 instances. The checks applied each forward block on the two registers, counted branch losses and compared the surviving vectors for the two live columns. The final signed word scores were tested after one, two and five rounds. [Lean](../lean/ErasingTheUnknownImage.lean) checks the uniform split, exact damped rotation, attenuation and one-step batch progress.

The 82 numerical schedules through 44 address bits include longer runs beyond the short induction. At 24 bits, batch size 4,096 and 64 batches, the symbolic two-dimensional update gave raw success $0.68855$ in 1,085,760 forward slots, including discarded mass $0.01504$. Testing consecutive labels from a random shift gives $0.06472$ at that budget. These are evaluations of the recurrence. The large tensors were not built.
