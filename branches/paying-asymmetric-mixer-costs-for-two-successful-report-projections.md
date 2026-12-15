# Two report projections have different costs when inverses are scarce

Keep the [signed training rule](separating-initial-acceptance-and-report-overlap-in-verifier-training.md). With a lower bound $p$ on the original success and $`\kappa`$ on the squared transition norm, take powers of two $`q\ge r\ge1`$ with $`qr\ge1/p`$. A fresh verified probability at least $`\kappa/1024`$, including training failure, is possible with the following numbers of early mixer calls.

```math
 Q=O(q+\kappa^{-1/2})\quad\text{forward},\qquad
 R=O(r+\kappa^{-1/2})\quad\text{inverse}.
 \qquad (1)
```

For example the entire cost of producing the first successful direction can be paid with order $1/p$ forward calls and one inverse per attempt. A second limit remains. There are connected signed inputs with first success $1/4$, a transition of order $`\kappa`$ and **two nonzero principal overlaps plus a kernel** on which any positive constant multiple of $`\kappa`$ in fresh verification requires $`\Omega(1/\sqrt\kappa)`$ early inverses, even allowing arbitrarily many polynomially bounded forward calls. The family has $`\kappa=1/(4n^2)`$ on $n+3$ word bits. The lower bound concerns access to a fixed hidden mixer. Reading the comparison gate of its public implementation suffices without training.

The first eight-clause test alone would suggest a cheaper answer. On that input one can simply keep the work after successful training and throw out the word. Below the same shortcut loses a growing factor on a different mixer.

## The sufficient budget

Let $`\Psi`$ be the initial uniform word with unit work vector determined by its ordered failed-clause report. The mixer is $M$ and the final verifier $V$ accepts good words and pins on every work value. Let

```math
 A=M^\dagger VM,\qquad P=\|A\Psi\|^2,\qquad
 \Omega=A\Psi/\sqrt P,\qquad b=\|XZ^\dagger\|_F^2 ,
```

where $X,Z$ have one work column at each word in $`\Psi,\Omega`$ respectively. The hypothesis is $`P\ge p,\ b\ge\kappa`$. Only the proof uses the normalized vectors and true parameters.

Grant the [phase fit and second projection](separating-initial-acceptance-and-report-overlap-in-verifier-training.md#a-phase-known-before-the-first-mixer-call) at `a6656f0bd`. The fit uses no mixer calls. For the chosen phase word $u$ including scratch, the projected subspace is the range of $`T_u:g\mapsto u\otimes g`$. The recorded unitary making $u$ must be reused with the same seed. With good fit probability at least $1/2$, the mean squared projection of the first success onto that subspace is at least $`\kappa/4`$, including the stated approximation costs. The two-projection decomposition of [Nagaj, Wocjan and Zhang, version 1, Lemma 2](https://arxiv.org/pdf/0904.1549v1#page=13) gives the invariant planes. It does not prepare the input in any plane.

On first success run the original [random-length second rotation](separating-initial-acceptance-and-report-overlap-in-verifier-training.md#keep-all-angles-including-the-kernel). For the least power of two $`L\ge\sqrt{8/\kappa}`$ this takes at most $L-1$ calls of each direction, using the entire $A$ reflection. Unprepare $u$ and project its word and scratch to zero. If successful, keep the work alone. Use that work with a fresh $u$ and charge an additional forward call to verify it. The granted lower bound after first success and good fit is $`\kappa/64`$, including the second flag and the actual fresh verification. In a component with squared principal cosine $a$, the final verification contributes an extra factor $a$ even after a successful projection.

### A schedule without knowledge of the first probability

Set $B=q/r$. A sweep first runs up to $B$ independent forward verification trials on $`\Psi`$. On the first success, use one inverse for the pullback and stop. If all fail, run independent attempts of $t=1,2,4,\ldots,r$ batches each of size $B$. Stop on the first returned direction. Each sweep costs at most $2q$ forward and $2r$ inverse calls.

Use the [one-inverse batch](counting-scarce-inverse-calls-in-a-signed-work-search.md#reversing-one-trial-in-a-batch) at `778d464b4`, with known start $`\Psi`$ and the actual verifier, and omit the attenuation of the blank. This requires no value of $P$. The other branch still projects away $`\Psi`$ and so stays orthogonal. For $`z=1-P`$ and $`h=\sqrt{BP}`$, the unnormalized transfer before reading the nonblank output is

```math
 z^{(B-1)/2}\begin{pmatrix}
 z&-hz\\[0pt]
 h&1-BP
 \end{pmatrix}.
```

For $`P\lt1`$ this multiplies the former first column by $`1/\sqrt z`$. For $`th\le1/16`$ all the earlier induction bounds on the coefficients still hold. The live vectors have norm at most one by the orthogonal construction. Thus the result returns exactly the first successful direction, up to global phase, with probability at least $`t^2BP/4`$. The case $P=1$ already stops on its first verification. When $P=0$ no successful projection occurs.

If $`BP\ge1/1024`$, direct attempts give probability at least $`1-e^{-1/1024}\gt1/4096`$. Otherwise $`r^2BP\ge1`$, so a largest power of two $t$ with $`t^2BP\le1/256`$ exists in the schedule and satisfies $`t^2BP\gt1/1024`$. Its return is greater than $1/4096$. Earlier success also suffices. Run at most 1,024 sweeps, stopping at the first success. This returns the first pullback with probability at least $`1-(1-1/4096)^{1024}\ge1/5`$. The lower bound through fresh verification is therefore $`\kappa/640`$ before additional synthesis error.

Use the full preparation circuit and its inverse to implement every projection against the known start. No reflections about the returned direction are assumed. The per-batch operations are polynomial in $B$, circuit lengths and the word and work widths. Reversible tests retain work until the specified heralds. Charge also the [fit, arithmetic and shared phase preparation](separating-initial-acceptance-and-report-overlap-in-verifier-training.md#round-one-phase-for-all-words). The total time is polynomial in the supplied circuit and input sizes, $q,r,1/p$ and $`1/\kappa`$, with the same caps off promise. For all additional synthesized gates together allow vector error at most $`\kappa/8192`$ on a purification by dividing the error allowance by the number of gates. Even twice this error in probability leaves the claimed $`\kappa/1024`$. Verification remains exact.

## A connected signed input with two hidden banks

Take the [same target and two controls](counting-early-verifier-queries-for-a-single-report-phase.md#one-signed-verifier-with-a-hidden-accepted-direction) and $n$ index bits. Use the $7n+1$ signed clauses with either orientation $`\sigma`$. Write $d=2^n$ and let $x$ be the index. The report reveals $x$ and $`t\oplus\sigma`$ for target bit $t$, since a failed triple identifies its forbidden values, and no failure in that group means the unique allowed triple. When the first control is one, the last control's two values give identical reports. As before the unique accepted word has target $`\sigma`$ and all other bits zero.

The target operation is $`T=(I-\mathrm i X_{\rm bit})/\sqrt2`$. Factor the target $`T^\dagger|\sigma\rangle`$ out of the following word vectors. Its two relative phases are determined by the report. Set

```math
 a=|+\rangle|+\rangle,\qquad
 h=|1\rangle|-\rangle,\qquad
 l=|+\rangle^{\otimes n},\qquad u=a\otimes l .
```

The vectors $a,h$ are on the controls. Include the factored target when computing word probabilities. Any state with $h$ on the controls is orthogonal to all permitted phase words, including any equal scratch on the aliases.

Use $4d$ work labels, partitioned into the $d$ labels of each of $F,H,J$ and a final group with two distinct labels $`\ast,e`$. Let $j$ be a uniform hidden address among the $J$ labels. Put

```math
 \begin{aligned}
 \Phi&=\frac1{\sqrt d}\sum_x a\otimes |x\rangle\otimes|F_x\rangle,\\[0pt]
 v_i&=h\otimes l\otimes|H_i\rangle,\quad
 v=\frac1{\sqrt d}\sum_i v_i,\qquad
 w_i=u\otimes|J_i\rangle .
 \end{aligned}
```

The initial state is $`\Psi=(\Phi+u\otimes|*\rangle)/\sqrt2`$. It uses only the reported index and target phase. Preparing the two work alternatives and undoing the report is polynomial in $n$.

Let $D$ put independent uniform phases on the $2d$ orthonormal modes $`v_i,w_i`$ and act as identity elsewhere. They remain fixed for all calls. Take $`0\lt s\lt1`$, $`c=\sqrt{1-s^2}`$. Let $`R_j`$ take $v$ to $`cv-sw_j`$ and $`w_j`$ to $`sv+cw_j`$, with identity on the remaining space.

Use a known unitary $K$ whose inverse sends the $4d$ accepting directions on these non-target registers to

```math
 \frac{\Phi+v}{\sqrt2},\qquad
 \Big(\frac{u}{\sqrt d}+\sqrt{1-1/d}\ h\otimes l\Big)\otimes |e\rangle,
 \qquad h\otimes l'\otimes|i\rangle \quad (2\le i\lt4d).
```

Here $l'$ is $l$ with the first plus replaced by a minus. These vectors are orthonormal. To realize $`K^\dagger`$, first send the all-zero controls and index to $`h\otimes l'`$ on each work value, then swap the first two resulting directions with the two displayed alternatives. Each swap is a reflection in the normalized difference of orthogonal vectors. The difference states have known preparations with size polynomial in $n$ and the precision cost. For instance the superposition terms of the first difference are separated by work labels or by orthogonal control and index patterns in known bases. A selector for the terms can be erased by computing those patterns reversibly.

Use $`M_j=T\otimes(K R_j D)`$. It commutes with the target flip. Keep this same operation and its inverse during training and use it again on the fresh trial. Public gates can read the address in the controlled rotation. The lower bound grants the known outer gates but only query access to $`R_jD`$.

### Two angles and a price for every successful fresh rule

Only the first accepting direction has nonzero amplitude on the initial state. Consequently

```math
 \begin{aligned}
 P&=1/4,\qquad
 \Omega=(\Phi+cD^\dagger v+sD^\dagger w_j)/\sqrt2,\\[0pt]
 b&=\frac14\big(2/d+s^2(1+1/d)\big)\ \ge\ \kappa=s^2/4 .
 \end{aligned}
```

Indeed $b$ is the trace product of the two reduced word densities. In the sector with controls $a$ they are $`(I/d+ll^\dagger)/2`$ and $`(I/d+s^2ll^\dagger)/2`$ on the index. The first has no other sector. For the product projection with phase word $u$, the successful directions project to two mutually orthogonal work vectors of squared norms

```math
 \lambda=(1/d+s^2)/2,\qquad 1/d .
```

The rest project to zero. These are distinct for $`s^2\ne1/d`$. In particular the first projection followed by the fresh test on its unnormalized projected work yields $`\lambda^2`$ conditional on having obtained $`\Omega`$. Simply discarding the old word gives this same value. The remaining work in $`\Omega`$ after subtracting its component along word $u$ consists of a private $H$ component and $F$ components orthogonal to the uniform $F$ vector. All are in the kernel of this fresh test.

Let $g$ be the trained work state and allow **any** admissible scalar phase on the fresh word. Its product with $g$ has amplitude at most $`1/\sqrt d`$ along $`\Phi`$, by the uniform Schmidt coefficients. The alias terms vanish and the extra accepted direction contributes probability at most $1/d$. Thus for any training procedure, writing $`p_j`$ for the probability of outputting address $j$ by measuring $g$ on the $J$ labels,

```math
 \Pr[\text{fresh verification}]\le 2/d+s^2 p_j .
 \qquad (2)
```

Here the first direction uses $`|a_1+a_2|^2/2\le |a_1|^2+|a_2|^2`$. Mixtures, failures and retained phase scratch obey the same bound. Even if the scratch is correlated with the trained work it suffices that paired reports have identical auxiliary amplitudes and the work marginal is independent of the fresh word. For work probability $`p_{F_x}`$ on label $`F_x`$, summing the eight target and control terms at index $x$ against their normalized vector costs at most $`\sqrt{p_{F_x}/d}`$ in norm. Summing over $x$ with the additional $`1/\sqrt d`$ in $`\Phi`$ gives at most $`1/\sqrt d`$ by Cauchy–Schwarz.

With a public circuit choose $`|J_j\rangle`$ and the original phase $u$ to get $`s^2/2`$. Independently the underlying signed formula can be solved by reading the monitor and setting all remaining bits to zero.

## Why polynomially many extra forward calls do not suffice

Let the phase order be greater than $Q+R$. We prove, averaging over a uniform address and the two phase banks,

```math
 \mathbb E p_j\le 2/d+24s(R+1)
 \quad\text{if}\quad d\ge Q^3 .
 \qquad (3)
```

Training has arbitrary memory, controlled calls, the preparation and its inverse, and arbitrary free known gates. The comparison circuit replaces the rotation by identity, leaving $D$ unchanged. Remove all known outer factors. Purify the phase table using [signed frequency registers](counting-scarce-inverse-calls-in-a-signed-work-search.md#a-bound-from-zero-frequency). Distinct frequencies in the coordinate interval $`[-R,Q]`$ are distinct characters. We can therefore work with pure vectors on a larger space whose reduced states are the required averages.

Treat an inverse as the inverse rotation followed by the negative phase shift. At each forward call inspect the state just **after the positive shift and before rotation**. Address $i$ means a mode in one of the two orthogonal banks. It increments its own frequency by one. Other inputs, including bypass, cause no shift. All the following mass estimates sum only over active forward calls. For classical adaptive schedules use the [scarce-slot padding](counting-scarce-inverse-calls-in-a-signed-work-search.md#a-bound-from-zero-frequency) with inverse slots as separators regardless of which direction is rarer. Keep the branch history. Each path has at most $Q$ active forward slots, so the total forward mass is at most $Q$ even when the padded length is larger. The support bound on the number of positive frequencies also follows pathwise.

### Negative counts are a limited resource

Each forward slot with the addressed mode at **nonpositive** frequency after shifting has consumed one negative count. More precisely the expected sum of negative parts of the counts decreases by exactly the input mass of these branches. Orthogonal modes and unique predecessors at fixed address justify adding their squared norms. Gates acting only on the algorithm, including the rotations, preserve the expected sum. An inverse can increase it by at most one. The initial value is zero. Therefore the total mass on such nonpositive readings, summed over the two banks and over all forward slots, is at most $R$ in either computation.

Take the direct sum over forward times, frequencies and any retained registers. The norm of the component along $v$ in either computation is at most

```math
 B_0=\sqrt R+Q/\sqrt d.
```

In fact at any frequency vector there are at most $Q$ positive coordinates. Their amplitude on the equal superposition $v$ is at most $`\sqrt{Q/d}`$ times their vector norm. The combined norm of all active forward inputs is at most $`\sqrt Q`$. The nonpositive part costs at most $`\sqrt R`$ by the preceding calculation. The triangle inequality gives the stated sum.

### The second bank prevents reuse as a marked accumulator

Let $E,F$ now denote the empty and marked purified computations and use subscripts to select mode amplitudes in the forward direct sum. Include uniform averaging over $j$ in its squared norm. In particular $`E_v,F_v`$ each have norm at most $`B_0`$. We have

```math
 \|E_{w_j}\|\le\sqrt{Q/d},\qquad
 \|F_{w_j}\|\le\sqrt Q .
```

The first uses independence of the empty state from the mark. The second alone would give an expensive estimate against $`E_v`$. Split that pairing by the frequency at the **second** bank address $j$.

* Where this frequency is nonpositive, $`\|F_{w_j}\|`$ on the restriction is at most $`\sqrt R`$ by negative-count consumption.
* Where it is positive, $`\|E_v\|`$ on the restriction is at most $`Q/\sqrt d`$. Indeed for each empty frequency vector the fraction of indices with a positive frequency in that bank is at most $Q/d$. Bound the total active empty mass by $Q$.

Consequently $`|\langle E_v,F_{w_j}\rangle|\le B_0\sqrt R+Q\sqrt{Q/d}`$. This uses equal frequency on the two sides of the inner product, without revealing either register to the algorithm.

Let $`\Delta`$ be one minus the mean real inner product at the end of training. Known operations and common phase shifts preserve it. In one inverse slot the difference of the two oracle maps has norm $`\sqrt{2(1-c)}\le2s`$. On forward slots, expand $`I-R_j`$ on its two modes, sum over the slots and apply the bounds above to its four entries. This gives

```math
 \begin{aligned}
 \Delta
 &\le 2sR +(1-c)(B_0^2+Q/\sqrt d)\\[0pt]
 &\quad+s\big(B_0\sqrt{Q/d}+ B_0\sqrt R+Q\sqrt{Q/d}\big)\\[0pt]
 &\le 6s(R+1).
 \end{aligned}
```

The last line uses $`d\ge Q^3`$, $`1-c\le s`$, $`B_0\le\sqrt R+1`$ and $`(\sqrt R+1)^2\le2(R+1)`$. The average squared distance of the final vectors is $`2\Delta`$. Projecting onto the guessed address in the empty state costs at most $1/d$ on average. Decomposing the marked vector as the empty vector plus their difference proves (3).

Combining (2) and (3), any guarantee $`\epsilon\kappa`$ throughout the family implies

```math
 \epsilon s^2/4\le (2+2s^2)/d+24s^3(R+1).
```

Once $`(2+2s^2)/d\le\epsilon s^2/8`$, this forces $`192s(R+1)\ge\epsilon`$. Take $s=1/n$ for $`n\ge2`$, with the order of phases at least $2d$. For any fixed polynomial forward budget the dimension hypothesis eventually holds. If $R$ is already at least $d$ there is nothing to prove. Otherwise the phase order eventually exceeds the total budget. This proves the inverse lower bound for any fixed $`\epsilon\gt0`$. The same printed clauses and initial preparation are used across all these mixer choices. The upper procedure with $p=1/4$ matches the order of the necessary inverse count.

### Size and visibility of the hidden operation

For a specified query cap the example need not store an exponential phase table. Take a field of power-of-two order at least $2d$ and greater than $Q+R$. Assign distinct field points to the modes and evaluate a uniform random polynomial of degree less than $2(Q+R)$, interpreting the fixed binary coordinates of its values as exponents of roots of unity of the field order. For zero calls any table suffices. On up to $2(Q+R)$ points the outputs are independent uniform by Vandermonde interpolation. Each term of a density entry uses at most this many addresses, so the final probability average agrees with that under full independence. The proof can use the latter average throughout.

The two mode families are selected by known changes of basis on controls and index and the work address. The rotation mixes two efficiently preparable orthogonal vectors whose work groups distinguish them. Given the hidden data, reversible field evaluation and the rotation to polynomially many bits of accuracy have cost polynomial in $n$, the stated query cap and the precision. If each invocation has error at most $`\eta/(Q+R+1)`$ in operator norm, telescoping changes fresh probability by at most $`2\eta`$. One may choose $`\eta=o(s^2)`$. The size of this implementation depends on the cap, and a resource bound polynomial in the size of a revealed implementation is a different hypothesis. The lower bound always charges **oracle access**, even if the description of the initial preparation and the signed input are free.

## Removing just the second set of phases

Keep phases on $`v_i`$ but none on $`w_i`$. Strip the free public gates. One inverse on $v$ gives $`cD^\dagger v+s w_j`$. On measuring the $J$ bank a hit reveals $j$. Otherwise the normalized residue is $`D^\dagger v`$. With $t$ early forward calls set

```math
 \alpha_i=\frac{s c^{t-i}}{\sqrt{1-c^{2t}}},\qquad 1\le i\le t .
```

Split the **single** residue coherently across these time slots with amplitudes $`\alpha_i`$. Use a bypass on unreleased and retired branches. At step $i$ route its portion into the same active register as the retained amplitude $`-y_{i-1}w_j`$. The incoming banks are orthogonal so the routing does not require $j$. Retire the $v$ output to a distinct time label and continue with

```math
 y_i=s\alpha_i+c y_{i-1},\qquad y_0=0 .
```

One can uncompute the time for a released portion because its input bank is different from the retained bank. The phases on the first bank cancel exactly. Thus $`y_t^2=1-c^{2t}`$, and total discovery has probability $`1-c^{2t+2}`$ before the fresh test. The fresh word $u$ with that address passes with probability $`s^2/2`$ conditional on discovery. Without the second set of phases, one inverse and $`O(1/s^2)`$ forwards attain the desired order. With those phases, the retained address acquires an unknown phase at each step. Inequality (3) covers all possible alternative strategies.

## Which comparison changed the test?

The neighboring problems were *amplitude amplification with restricted access*, *state restoration from one copy*, *oblivious amplitude amplification* and *state distinguishing without inverse queries*. [Farhi and others, version 2, Theorem 1](https://arxiv.org/pdf/0912.3823v2#page=3) assume measurement of a projector onto the specified pure state. Here the entire successful subspace accepts and a measurement of the projector onto its unknown selected direction is unavailable. Even the full accepting-space measurement in pullback coordinates ordinarily costs an inverse.

[Tang and Wright, version 2, Theorem 1.4](https://arxiv.org/pdf/2507.23787v2#page=3) already give a forward-only lower bound for ordinary amplitude amplification. Their [discussion of inverse queries at the end of the purification argument](https://arxiv.org/pdf/2507.23787v2#page=12) identifies the loss of a one-way count when inverses can reduce an index. This prompted the charge to the amount of negative frequency a bounded number of inverses can create. In (3), the initial probability is constant and the terminal task is to prepare a product which passes the same verifier. The two banks, including the cost of reading the hidden address before the fresh trial, are part of this argument. The comparison does not establish priority.

## Signed checks

Run [the NumPy checks](../experiments/paying_asymmetric_mixer_costs_for_two_successful_report_projections.py) at `5d1545b4e`. They use the unchanged full verifier on each orientation and check impossible opposite pins.

* On the [eight-clause three-axis control](separating-initial-acceptance-and-report-overlap-in-verifier-training.md#signed-examples-and-failures), the initial and transition probabilities are $31/2048$ and $271/1984$. After first success, projection followed by verification gives $0.0323762$. Keeping only the reduced work and verifying with the same phase gives $0.136593$. Here each axis has a conserved work label. In an orthogonal work basis controlling the mixer, the mean of the sector success probabilities weighted by the postselection work distribution is precisely the fresh return after discarding the word. In this example each sector has a single accepted word, so that mean is the projected mass itself. Two batches of eight at known initial probability give first success $0.331934$ including all heralds, hence raw $0.0453397$ by this shortcut. The public first axis gives $1/4$.
* Applying the unknown-probability sweep instead and using the second random-length rotation gives the following hard caps and total probabilities on each sign. These counts include the first failure paths, given fixed phase and actual second projection. The last verification uses one additional forward call. Each row uses one sweep. A separate grid of 4,216 choices tested the first sweep at true probabilities at or above the promised bound, with minimum $0.6640775$ on that grid.

Early forward | Early inverse | First success | Fresh verified
---:|---:|---:|---:
263 | 9 | 0.897692 | 0.0473228
135 | 11 | 0.753007 | 0.0396956
71 | 15 | 0.802457 | 0.0423024
39 | 23 | 0.881232 | 0.0464551

* The bank reader uses $s=1/4$ and $d=2,8,32,64$. It tests the actual unitary, its inverse, target-flip commutation, pin, initial success, hidden angles and fresh check on both signs. For $d=2,8$ it also runs the full spectral decomposition, reduced work test and independent report phases obeying the aliases. For $d=64$ the two squared cosines are $0.0390625$ and $0.015625$, and $b=0.023681640625$. Immediate projection gives $0.00152588$ conditional on the first success. The public gate gives $0.03125$. At $d=16$ removing the second bank of phases lets one inverse and sixteen forwards find the hidden label with probability $0.6661805$ before the final factor of $0.03125$. Restoring the second phases in these particular trials lowers discovery to $0.0646052$ and $0.124611$ respectively.
* The independent frequency calculation checks all 30 nonempty schedules of length at most four on two modes per bank, and 14 through length three on eight per bank. The smaller case also sums over every root table at order one greater than the schedule length. The comparison includes bypasses and intervening complex gates. It checks negative consumption, the two restricted masses and the overlap estimates. This finite computation tests the inequalities before their asymptotic simplification.

[Lean 4.19](../lean/TwoHiddenWorkBanks.lean) checks the negative-count summation, bank norm arithmetic, overlap aggregation and the inverse threshold. Run `lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/TwoHiddenWorkBanks.lean` in the sibling Mathlib workspace. The four declarations use only standard axioms. The coherent procedures and the signed-frequency argument are outside Lean.

The result isolates the inverse budget of the second projection on a supplied preparation. It does not settle optimal joint budgets for all values of $`p,\kappa`$ or give a procedure for finding the initial preparation for general SAT.
