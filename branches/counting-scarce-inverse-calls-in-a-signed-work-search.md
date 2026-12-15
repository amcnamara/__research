# How many inverse calls does a fast signed search require?

On the [signed monitor with hidden outgoing work](training-without-inverting-a-mixer-that-relabels-its-work.md#what-the-signed-monitor-enforces), give the algorithm at most $Q$ early forward calls and $R$ early inverse calls. Both may be controlled. Give no image of the mark. Count the final fresh forward verification separately. With $d$ candidate labels, the best worst-case probability of actual verification is

```math
 \Theta\!\left(\min\left\{1,\frac{(Q+1)(R+1)}d\right\}\right).
 \qquad (1)
```

This holds for fixed hidden diagonal phases, for arbitrary hidden outgoing work unitaries and for the mean with a uniform mark and independent Haar work. In the phase case the promise permits arbitrary fixed phases, including all $d$-th roots. The mean over independent uniform $d$-th roots and a uniform mark satisfies the same bound. On either axis the exact optimum is $`\min(1,(Q+R+1)/d)`$. One inverse still requires linearly many forward queries for constant success. To reach constant success in order $`\sqrt d`$ total queries requires order $`\sqrt d`$ of **each** direction.

The upper algorithm uses a batch of tests and reverses just one of them. Its workspace per batch is polynomial in the batch size and the number of wires per test. Its guarantee includes all discarded branches. The earlier [forward simulation](training-without-inverting-a-mixer-that-relabels-its-work.md#simulating-the-phase-average-by-requesting-classical-columns) may use exponential time even on the forward axis. Extending that simulation by keeping only a small number of ordinary coherent queries fails at intermediate budgets.

## Input and readout

Use $`d=2^m\ge2`$. The [two known word operations](counting-early-verifier-queries-for-a-single-report-phase.md#one-signed-verifier-with-a-hidden-accepted-direction) are $A$ and $B$. The mixer applies $A$ at just the hidden work index $j$ and $B$ elsewhere, then applies an unknown fixed work unitary $U$. Call it $`W_j`$. The empty comparison uses $B$ throughout and the same $U$. The verifier accepts the single word $g$ and any work label. On either orientation the uniform word $u$ with phase $`\mathrm i^{t\oplus\sigma}`$ from the ordered failure report obeys

```math
 Au=g,\qquad \langle g,Bu\rangle=0 .
```

The two controls have identical reports when the first control is one and only the second control changes. Thus the projection of any admissible report word under $B$ onto $g$ vanishes, by cancellation in these two aliases. Training may use arbitrary inputs and memory. The terminal trial must use a fresh uniform word, a phase of its report, an assignment-independent trained work register, $`W_j`$ once, then all the original clauses. A general trained rule can do no better than guessing $j$ by measuring its work before the last call. Submitting the guess with $u$ achieves precisely the guess probability. Count unsuccessful training as failure, allowing a dummy guess for an upper bound.

The initial acceptance is $1/d$ with uniform work and the normalized successful pullback has work $`|j\rangle`$. A circuit description containing the equality gate on $j$ gives that label directly, and the signed clauses alone give $g$ by inspection. No query lower bound here applies to either public reading.

## A bound from zero frequency

Take $`U=U_0\mathrm{diag}(z_i)`$ with arbitrary fixed $`U_0`$ independent of the mark, and each $`z_i`$ an independent uniform $d$-th root held fixed for the whole experiment. We can assume $`Q+R\lt d`$, since otherwise the upper estimate in (1) is trivial. Grant even the description of $`U_0`$. Strip it on the output of a forward slot and on the input of an inverse slot. Purify the algorithm, pad by controlled bypasses, and keep a formal signed frequency register for the random phases. A query on address $i$ changes $`c_i`$ by $+1$ forward or $-1$ backward. Bypass leaves the counts unchanged. Other unitaries and the final guess computation do not act on this register.

Starting at count zero, use the joint vector of all frequency coefficients, including the full algorithm state. Taking its reduced density gives exactly the phase average. Indeed, distinct frequencies in $`[-R,Q]^d`$ differ in at least one coordinate modulo $d$, including at intermediate times. This representation retains interference between different histories with the same signed counts. Within a slot, distinct incoming control and address branches remain orthogonal, and for a fixed such branch and output count the preceding count is unique.

Write $e$ for the current empty vector and $v$ for the marked vector, both of norm one. At fixed $j$ let $P$ project onto $`c_j=0`$. Define

```math
 D_j=\max_{\text{times}}\big(1-\Re\langle Pe,Pv\rangle\big).
```

At every time both $`\|(I-P)v\|^2`$ and $`\|v-Pe\|^2`$ are at most $`2D_j`$. This follows for the second by expansion and for the first by orthogonal projection.

In one slot take the mass on branches which enter or leave count zero at $j$. Call the empty and marked masses $a$ and $b$. The change of the real overlap in the definition of $`D_j`$ has absolute value at most $`\sqrt{ab}`$. All terms staying in the zero sector have identical query maps, since they do not touch $j$. The lost overlap on departures and the gained overlap on arrivals are each bounded by Cauchy–Schwarz on their respective incoming branches, then together by Cauchy–Schwarz on the two classes. Known gates commute with $P$ and do not change this overlap.

Let $`E_j,M_j`$ be the sums over slots of $a,b$ respectively. Then

```math
 D_j^2\le E_j M_j,\qquad \sum_j E_j\le Q+R.
```

The first claim follows by summing to the maximizing time and applying Cauchy–Schwarz across slots, since the initial deficit is zero. The second uses the **same empty computation** for all marks. Any active address can cross zero for only one of them.

Orient the counts so the direction with the larger allocation increases them, negating all counts if needed. Write $`r=\min(Q,R)`$. In the marked vector track the mass at positive count minus the mass at negative count for $j$. This quantity starts at zero and is at most $`2D_j`$. Its change is the full crossing mass $b$ on a step increasing counts and $-b$ on a step decreasing counts. Only the steps of the latter type have to be paid separately. On each of them departures are bounded by the final nonzero mass of that step and arrivals by the initial nonzero mass. Thus $`b\le4D_j`$. Telescoping the signed changes gives

```math
 M_j\le (2+8r)D_j,\qquad D_j\le(2+8r)E_j .
```

This also allows a classically adaptive schedule with hard limits in each direction. Retain the history registers. Group all steps in the direction with the larger allocation up to the first call in the scarcer direction, advance that call on paths needing it, and repeat. Pad inactive paths by bypasses. There are at most $r$ scarce slots. The sum of the active masses of the other slots in the empty experiment is bounded by the worst-case budget on any retained history. A coherent choice of directions in one physical gate can be split into two controlled slots, charging both.

If $`g_j`$ is the empty probability of guessing $j$, the marked probability of that event is at most $`2g_j+4D_j`$, by decomposing $v$ as $Pe$ plus the difference. The final guess projector commutes with $P$. Hence the average probability is bounded by

```math
 \frac{2+(8+32r)(Q+R)}d .
```

This proves the upper estimate on success in (1). Independent Haar $`U_0`$ is invariant under right multiplication by the phase table. For one direction only, no count can return. The [unvisited-sector calculation](training-without-inverting-a-mixer-that-relabels-its-work.md#fixed-hidden-phases) then gives the sharp upper bound on both axes by reversing the exponent convention when needed.

## Reversing one trial in a batch

Here is the construction in a form allowing many successful outputs. Take a start vector $h$ with known preparation and inverse, a test unitary $L$ and an output success projector $V$ with a clean coherent test. Write

```math
 p=\|VLh\|^2,\quad q=1-p,\quad
 w=L^\dagger VLh/\sqrt p,\quad
 f=L^\dagger(I-V)Lh/\sqrt q.
```

Assume $`0\lt p\lt1`$ is known. The orthonormal vectors $w,f$ need no supplied preparations or basis labels. We have $`h=\sqrt p\,w+\sqrt q\, f`$. The live input is a superposition of a blank $`|\bot\rangle`$ and $w$ with amplitudes $x,y$. Start with $x=1,y=0$. These are **unnormalized** amplitudes on the surviving branch.

For batch size $b$ implement the following contraction before any query. Write $`\Pi=I-|h\rangle\langle h|`$ and use the map on an arbitrary nonblank vector $v$.

```math
 \begin{aligned}
 |\bot\rangle &\longmapsto \sqrt q\, h^{\otimes b},\\[0pt]
 v &\longmapsto \frac1{\sqrt b}\sum_{i=1}^{b}
 h^{\otimes(i-1)}\otimes \Pi v\otimes h^{\otimes(b-i)}.
 \end{aligned}
```

Use the blank attenuation and the nonblank projection as two controlled branches of one herald, without measuring which branch. The single perpendicular position and the all-parallel state are distinguishable by coherent tests for $h$. Thus one can erase the position and the input type after placing the projected vector in a uniform position. This implements the map by a reversible circuit with a success flag. There is no call to $L$ in this step.

Apply $L$ to all $b$ positions and compute their success bits coherently. Reject if more than one succeeds. If one does, move that position to the end while keeping the other positions in order. If none does, leave the last position at the end. Retain the distinction between a hit and a miss coherently. Uncompute the tests before moving, using the saved position and branch to clear the flags, or move the flags with their systems and then clear them. Undo the selected test by applying $`L^\dagger`$ once to the last system.

On a hit the position record is uniform and can be erased. Indeed both input branches are invariant under permutations of the positions. Every term with exactly one hit has the same amplitude, with $w$ returned by the inverse and the same $`(Lf)^{\otimes(b-1)}`$ in the remaining positions. Keep $w$ as a nonblank output. On a miss the remaining positions are identical to these, and the last register is $f$. Project it onto $h$ and return blank, with amplitude factor $`\sqrt q`$. Erase the known $h$. Neither this last herald nor discarding the other positions distinguishes two surviving histories. This equality of all the remaining work is needed for the next batch.

Put $`u_b=\sqrt{bp}`$. Since $`\Pi w=q w-\sqrt{pq}\,f`$, expanding the two displayed inputs gives exactly

```math
 \begin{pmatrix}x'\\[0pt]y'\end{pmatrix}
 =q^{b/2}
 \begin{pmatrix}
 q&-u_b\sqrt q\\[0pt]
 u_b&(1-bp)/\sqrt q
 \end{pmatrix}
 \begin{pmatrix}x\\[0pt]y\end{pmatrix}.
 \qquad (2)
```

For example the single-hit coefficient from $w$ contains one term with the perpendicular position at the hit and $b-1$ terms with it at a miss. Their signed sum gives $`q-(b-1)p=1-bp`$. Measuring the position record before merging the histories would not justify the same pure-state recurrence on the two branches.

Write the matrix including the prefactor as $`\left(\begin{smallmatrix}a&-b'\\ c&e\end{smallmatrix}\right)`$. For $`u_b\le1/16`$, Bernoulli's inequality gives

```math
 a,e\ge1-2u_b^2,\qquad 0\le b'\le u_b,\qquad
 c\ge (1-u_b^2)u_b .
```

For $`tu_b\le1/16`$, induction gives $`x_t\ge1-2tu_b`$ and $`y_t\ge tu_b/2`$. Indeed all amplitudes are at most one in absolute value by contraction. While $`x\ge7/8`$ and $`y\ge0`$, the decrease in $x$ is at most $`2u_b^2+u_b`$ and the increase in $y$ is at least $`(7/8)(1-u_b^2)u_b-2u_b^2\ge u_b/2`$. Keeping only the nonblank outcome therefore returns the exact normalized successful pullback $w$ with probability at least $`t^2bp/4`$. This part of the proof applies to a general test with the stated access.

## Both orientations on the printed clauses

With a forward majority use $`L=W_j`$ on the uniform word with the report phase and uniform work. The test is ordinary verification, $p=1/d$ and $`w=u\otimes|j\rangle`$. Reading the work now suffices. The projected word at a successful batch is discarded. The final attempt uses the report on a fresh uniform word.

With an inverse majority reserve one last inverse for readout. For each position use the accepted word $g$ and an entangled work pair prepared in

```math
 \frac1{\sqrt d}\sum_i |i\rangle|i\rangle
 =\frac1{\sqrt d}\sum_i U|i\rangle\otimes\overline U|i\rangle.
```

Here $`L=W_j^\dagger\otimes I`$. Test the word for $`A^\dagger g=u`$. This distinguishes it perfectly from $`B^\dagger g`$. The good direction before the test is $`w=g\otimes U|j\rangle\otimes\overline U|j\rangle`$ and $p=1/d$. The pair identity is a description of the state. The algorithm never has to call a conjugate oracle. One final $L$ on the retained branch gives $j$ on the first work half. The same fresh verification follows.

When only forward calls are allowed, the [cyclic ordering](training-without-inverting-a-mixer-that-relabels-its-work.md#what-the-signed-monitor-enforces) achieves the exact axis value. With only inverses use $`s=\min(R,d-1)`$ entangled work inputs in the completely mixed state on the antisymmetric subspace of $s$ factors. Prepare this by selecting an $s$-subset uniformly and antisymmetrizing it, with one word $g$ for each slot. Applying $`(U^\dagger)^{\otimes s}`$ leaves the mixture invariant. This is the work action before the inverse word operations. The measured addresses are therefore distinct and uniform without replacement, and the word tests identify any hit exactly. On a miss guess uniformly among the remaining labels. The resulting probability is $`(s+1)/d`$, including $s=0$. The exact query comparison permits ideal rotations. A reversible shuffle of distinct sorted values with the permutation sign, erasing the permutation by ranking the output order, costs polynomially many elementary reversible operations in $s$ and $`\log d`$ with such rotations.

## Choosing budgets and charging preparation

Take $`Q,R\ge1`$. If $`Q\ge R`$ put $`S=Q,r=R`$. Otherwise put $`S=R-1,r=Q`$ and use the entangled comparison, including the reserved last read. In both cases $`S\ge r\ge1`$ and $`Sr\ge QR/2`$. For $`d\ge256`$ take

```math
 t=\min\{r,\lfloor\sqrt d/16\rfloor\},\qquad
 b=\min\{\lfloor S/t\rfloor,\lfloor d/(256t^2)\rfloor\}.
```

Both are positive. We have $`tb\le S`$ and $`tu_b\le1/16`$. The raw verified probability is at least

```math
 \frac{t^2 b}{4d}\ \ge\ \frac18\min\{tS/d,1/256\}
 \ \ge\ \frac1{8192}\min\{rS/d,1\}.
```

For the last inequality either $t=r$ or $`S\ge t\ge\sqrt d/32`$. At smaller $d$ simply guessing gives a constant lower bound. These estimates prove (1). For example $`R=1`$ never changes the order of the required forward budget for constant success. Budgets $`Q=d^{2/3},R=d^{1/3}`$ give constant probability when rounded up.

In each batch the nonquery operations are reversible register shuffles, arithmetic on $`O(\log b+\log d)`$ bits, preparations and projections onto known vectors, and controlled tests of the verifier or known word operations. They take polynomial time in $b$, $`\log d`$ and the signed input size. At most polynomial workspace in those same parameters is needed per batch, including the other $b-1$ output systems until discarded. Preparing or unpreparing the word costs a reversible scan of the public reports and a controlled phase, and the Bell state uses $`\log_2 d`$ elementary pairs. Fresh verification also costs one scan. For the general test charge its preparation, inverse preparation and clean projection circuits separately. A supplied real $p$ must permit the attenuation rotation to the desired precision. For the signed input $p=1/d$ is explicit. With $N$ elementary operations, operator error at most $`\eta/(2N)`$ per synthesized gate changes any unconditional probability by at most $`\eta`$ by telescoping on a purification. Taking $`\eta`$ below half the guarantee costs polynomial overhead in $`\log N+\log d`$ for ordinary rotation synthesis. None of the estimates rely on conditioning a small-probability branch to unit mass.

## Comparison with hybrid search

A classical request for one unphased column on this family can be answered from a classical membership query when the mark-independent work map is supplied. One coherent query to either signed operation can be implemented with two coherent membership queries, computing and erasing the branch. Hence a model replacing the plentiful forward calls by classical column requests and keeping only $O(R)$ ordinary coherent queries cannot attain (1) throughout. Indeed [Rosmanis, version 2, strengthened Theorem 2](https://arxiv.org/pdf/2202.11443v2#page=7) bounds the success of searching for a unique mark with $C$ classical and $T$ coherent queries by

```math
 \frac{(2\sqrt C+2T+1)^2}{d}.
```

This goes to zero for $`C=O(d^{2/3})`$ and $`T=O(d^{1/3})`$. The [fixed order in the hybrid theorem](https://arxiv.org/pdf/2202.11443v2#page=6) suffices up to constant factors even if the oracle choice may depend on classical history. For $`C\ge T\ge1`$, schedule $`\lceil C/T\rceil`$ consecutive classical slots followed by one coherent slot, repeated $2T$ times. Greedily run the desired sequence, filling unused positions with ignored dummy calls. Every unfinished block either spends a coherent call or fills all classical slots, so this schedule suffices. For $`T\gt C\ge1`$ interchange the roles. A zero budget already has fixed order. The extra supplied work map can simply be chosen independently of the mark. This is why measuring all plentiful calls or using the histogram simulation in isolation can lose a growing factor.

The comparison terms were *limited inverse access*, *asymmetric amplitude amplification*, *noisy oracle search*, *hybrid quantum-classical search* and *state preparation with forward queries*. [Isogai, Yoshida and Murao, version 2, Theorem 3.3](https://arxiv.org/pdf/2609.38403v2#page=17) simulate forward queries with copies for a prescribed column and random completion in their stated dimensions. Here one fixed hidden phase per input can recur with opposite exponents. [Wang, Carolan and Childs, version 1, Theorem 1.1](https://arxiv.org/pdf/2610.05389v1#page=3) treat forward state distinguishing. [Rosmanis on noisy search, Theorem 1](https://arxiv.org/pdf/2309.14944#page=4) charges fresh noise. The mark in (1) persists and each inverse exactly cancels a call. These results guided the choice of comparator. Priority for the asymmetric bound is open.

## Checks on both signs

[The experiment](../experiments/counting_scarce_inverse_calls_in_a_signed_work_search.py) at `206746df2` runs with NumPy. Run `python3 -B experiments/counting_scarce_inverse_calls_in_a_signed_work_search.py`. The numerical comparisons are checks of the derivation.

* On both eight-clause signs the script constructs 480 batch matrices with two, four or eight labels and up to three trials per batch. It constructs the actual forward and inverse actions on basis inputs, including diagonal phases, dense complex outgoing work and plain permutations. It checks the known public gate, the hidden entangled basis and the entire tensor of remaining addresses and work on both input directions. The comparison includes 2,760 rejected multiple-hit tuples. It scores four successive powers at the original verifier. Seventy further checks of exterior powers through eight sites give the exact inverse-only endpoint.
* All sequences of forward and inverse slots of lengths one through five on three labels give 186 marked trajectories and 774 individual crossing checks. The script compares coefficient densities with enumeration of all phase tables of order one larger than the schedule length. Intervening complex gates couple a bypass to both relative eigenvalues. All 387 inverse changes of the restricted overlap in these trials were nonzero. The no-return equality is also tested in the two pure cases.
* For $`d=2^{20}`$, 12,800 forwards and 50 inverses, (2) at $b=256$ gives verified probability $0.489862$ and total discarded mass $0.004425$ before the last read. This is a two-dimensional calculation. It does not allocate a register of this many physical systems. The same budgets pay for only 50 ordinary paired rotations. Even the [earlier one-query-per-step search](counting-early-verifier-queries-for-a-single-report-phase.md#exact-oracle-optimum) on a clean mark with 50 queries gives less than $0.0098$. The forward-only endpoint at 12,800 calls gives less than $0.0123$.

The first calculation used distinct subsets instead of tuples and gave a slightly different number. For comparison on the forward-majority input, put $`s=\sqrt{b/d}`$ and $`c=\sqrt{1-b/d}`$ with $`1\le b\lt d`$. Under the uniform measure on $b$-subsets, use constant function $1$ on blank and $`\sqrt q(1_{j\in S}-s^2)/(sc)`$ on basis label $j$. The latter functions have Gram matrix $`I-\mathbf1\mathbf1^\top/d`$ by the single and paired inclusion probabilities. Evaluate all members. Keep a copy of each address. Remove the hit or a uniform miss with a single inverse. In either case the remaining sorted subset is uniform of size $b-1$ among nonmarks with identical conditional work. On a miss erase the removed address by projection onto the uniform complement of the remaining subset, an extra amplitude $`\sqrt{1-1/(d-b+1)}`$. Thus first scale the label input by $`\sqrt q`$, then apply the rotation with cosine $c$ and sine $s$, then attenuate the blank output by that projection amplitude. The 50th power of this transfer gives $0.495861$ at the same parameters. This initial comparison grants dense synthesis of the subset map. Equation (2) avoids that expense.

[Lean 4.19](../lean/InverseWorkBudget.lean) checks signed crossing summation, the deficit bound after Cauchy–Schwarz, the aggregate probability estimate and the induction for the unnormalized amplitudes. From the adjacent Mathlib workspace run `lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/InverseWorkBudget.lean`. Four declarations use only standard axioms. The phase expansion, circuit identities and preparation cost are separate mathematical arguments.

This establishes a tradeoff in access to a specified verifier, including the ability to produce a general successful pullback in the first direction. It does not by itself implement the second projection of the [two-rotation construction](separating-initial-acceptance-and-report-overlap-in-verifier-training.md) for arbitrary report work. It makes no claim about the complexity of SAT on general public inputs.
