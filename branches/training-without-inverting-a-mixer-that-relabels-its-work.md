# Training with forward calls when only the outgoing work is changed

Use the [connected signed hidden-work test](counting-early-verifier-queries-for-a-single-report-phase.md#one-signed-verifier-with-a-hidden-accepted-direction). The accepting work label is $j$ among $d$ possible inputs. Postcompose the mixer with a fixed hidden unitary on its work output. This leaves the verification probability unchanged **on every input state**. Permit $Q$ early controlled forward calls on arbitrary states, with quantum memory, followed by one fresh trial. This trial may insert any fixed work state learned in training. Its word is uniform with a phase of the ordered failed-clause report. Then apply the same mixer once and test all clauses, pins and all work labels. Count all failures.

## Results

* Independent hidden column phases, even restricted to $d$-th roots of unity, give exact optimal probability $`\min(1,(Q+1)/d)`$. This holds in the worst case and for independent uniform mark and phases. It holds with an additional fixed work unitary, and for the uniform mean under Haar outgoing work.
* Promise a plain unknown permutation and **reveal the output image of the mark**. Constant success then costs order $`\sqrt d`$ forward calls. Add hidden phases to those same columns, still revealing the image, and the optimum returns to $`\min(1,(Q+1)/d)`$. Here the hard mean uses a uniform permutation with the mark defined by that public image.
* A plain permutation alone can already cost order $d$ forward calls with $d$ candidates and $`d^3`$ total work labels, without the supplied image. All extra inputs may be queried, including in superposition. On [just the candidate labels](searching-one-permutation-with-no-spare-labels-or-marked-image.md), a later batch procedure gives $`O(d^{3/4})`$ forward calls with no supplied image. The exact order remains open.

All three tests have initial success $1/d$ and [verified transition](separating-initial-acceptance-and-report-overlap-in-verifier-training.md) of rank one and squared Frobenius norm one. With inverses the worst-case cost for constant success is order $`\sqrt d`$ without the supplied image and at most one with the supplied image. An explicit comparison circuit printing which input is special reveals the mark without any queries. These are oracle access results.

## What the signed monitor enforces

Keep the target, signs, index bits and controls of the previous test. To avoid confusing the control with a probability, call the two controls $b,z$. For each index bit there are seven triples requiring the target sign $`\sigma`$, $b=0$ and the index bit zero. The monitor rules out $`(\sigma,0,1)`$ at target and controls. The report reveals the phase $`\mathrm i^{t\oplus\sigma}`$ where $t$ is the target. At $b=1$ it cannot distinguish the two values of $z$. Let $u$ be the uniform word with the displayed phase.

As [verified on the actual prints](counting-early-verifier-queries-for-a-single-report-phase.md#one-signed-verifier-with-a-hidden-accepted-direction), the word unitary $A$ takes $u$ to the solution. Under $B$ reaching the solution requires a difference of the two amplitudes at $b=1$ and opposite $z$. This difference vanishes for every admissible report phase. Write $`M_j`$ for $A$ on work input $j$ and $B$ on all other inputs, leaving the work label alone. For any work unitary $U$, take

```math
 W_j=(I\otimes U)M_j.
```

The verifier $V$ accepts all work values so $`W_j^\dagger V W_j=M_j^\dagger V M_j`$. This also preserves target-flip commutation. With $h$ uniform on the candidate work labels, $`u\otimes h`$ has successful pullback $`u\otimes |j\rangle`$ after normalization. Its transition is $`h\langle j|`$.

For *any* terminal rule, the passing probability is bounded above by the probability of guessing $j$ by measuring the trained work **before** the fresh call. The other labels have zero accepted component before the postcomposition. This reasoning is unchanged for mixed work or retained report scratch with identical behavior on aliases. One may give an aborted training branch a dummy guess. Conversely, any guess of $j$ can be checked with the stated probability of correctness using $u$. Thus we only have to price producing the mark. Take the candidate count to be a power of two. A uniformly shifted cyclic ordering, testing the first $Q$ distinct labels or stopping at the first hit and then submitting that hit or the next guess, attains $`\min(1,(Q+1)/d)`$ on every instance. Take at most $d-1$ tests. Each uses one forward call and actual verification. The shift requires only a logarithmic number of fair bits and maintains a strict trial cap.

With inverse access the sign $`W_j^\dagger(I-2V)W_j`$ acts on $u$ times the candidate space as the marked reflection. Hence two queries implement one ordinary search step. This gives the upper bound without a supplied image. The [hidden-label lower bound](counting-early-verifier-queries-for-a-single-report-phase.md#exact-oracle-optimum) applies by fixing the final relabeling independently of the mark, even granting its full description. With padding, only the candidate input labels can be marked, and the same symmetrization over them bounds the empty query load. Inspecting the signed monitor by itself gives a linear classical solver for the underlying word.

## Fixed hidden phases

Write $`U=U_0\mathrm{diag}(z_1,\ldots,z_d)`$ with arbitrary fixed $`U_0`$ and independent uniform $d$-th roots $`z_i`$ held constant throughout. Only the case $`Q\lt d`$ needs proof. Grant the [nonnegative phase-count expansion](controlled-forward-queries-to-a-positive-cubic-attempt.md#isolating-the-column) at `aabdad980`. There a prescribed first column has no phase, and very many random columns hide a small subspace. Here the same empty mixer, with every word branch equal to $B$, serves every mark.

Purify the whole training circuit and pad it to $Q$ controlled slots with a bypass. Route queries through one register. Just before any slot, or at the end, the state has the form

```math
 \sum_c z^c v_c,\qquad z^c=\prod_i z_i^{c_i},\qquad
 c_i\in\mathbb N,\quad \sum_i c_i\le Q .
```

A bypass contributes no exponent. On each active input label $i$, factoring out $`z_i`$ leaves a fixed isometry, which depends on the marked choice only through the word operation at $i$. This proves the expansion inductively, allowing arbitrary independent known unitaries and retained memory. A coefficient sums all histories with the same counts **before** it is squared. Since $Q$ is smaller than the phase order, averaging the density keeps exactly $`\sum_c v_c v_c^\dagger`$. In particular the squared norms sum to one.

Let $`S(c)=\{i:c_i\gt0\}`$. If $`j\notin S(c)`$, the coefficient is identical to that of the empty computation. Include the final guess in an output register. Write $`\mu(c,g)`$ for the joint mass of count $c$ and guess $g$ in the averaged empty computation. For mark $j$ the probability of a wrong guess is at least the empty mass with $`j\notin S(c)`$ and $`g\ne j`$. Thus

```math
 \sum_j\Pr[\text{hit on }j]
 \le \sum_{c,g}\mu(c,g)\big|S(c)\cup\{g\}\big|
 \le Q+1 .
```

The mean therefore matches the elementary strategy. This upper bound on a mean also bounds the worst-case guarantee. It applies after a fixed outgoing permutation, after a known or unknown further unitary and for arbitrary outgoing unitaries in the worst case. With Haar outgoing work independent of the mark, multiply that work unitary on the right by an independent such diagonal. Right invariance gives the same Haar law, so the same exact upper holds on the Haar mean. The phase argument uses only forward calls. An inverse can erase a visit in the exponent.

## Holding the marked image fixed

Now take $`U|i\rangle=z_i|\pi(i)\rangle`$ and supply $`y=\pi(j)`$. In this comparison the image is given on **both** sides. A single forward use of this in-place work map supplies $`W_j`$ by applying $B$ on all words and $`AB^\dagger`$ at output $y$. Undoing those two known word operations recovers the work map from $`W_j`$ just as cheaply. These reductions preserve controlled queries. A single inverse query on work $y$ reveals $j$, even with phases.

For $`z_i=1`$ throughout, [Holman, Ramachandran and Yirka, Theorem 2, TQC 2025](https://arxiv.org/pdf/2504.03620v1#page=3) gives order $`\sqrt d`$ in-place calls for constant success. The matching lower holds even with coherent control, since each controlled in-place call can be implemented with a known image of one fixed point and a single query as in their Section 2. Their procedure uses the receiving value at the marked element to clean a temporary register. Without image advice this step can leave an arbitrary label.

For the phased comparison fix $y=0$ by relabeling. Draw a uniform permutation and set $`j=\pi^{-1}(0)`$. We can no longer combine one empty distribution over all marks because the mark depends on the permutation. The following accounting avoids that independence assumption.

Fix the permutation while expanding the state in independent phases. A coefficient at count $c$ depends only on the permutation values in $`S(c)`$. Let $`f_t`$ be the total averaged mass at time $t$ with $`j\notin S(c)`$, including the permutation average. Then $`f_0=1`$. For $`0\le t\lt Q`$, decompose a coefficient among the bypass and the query input projections $`P_i`$. At the next count the incoming summands from distinct current labels or bypass have orthogonal outputs because the query is unitary. For a given label and next count the preceding count is unique. Hence the mass leaving the unvisited sectors is exactly the mean, over those sectors, of $`\|P_j v_c\|^2`$, summed using the unnormalized coefficients.

Condition on the restriction of the permutation to $`S(c)`$ missing output zero. The coefficient is determined and $j$ is uniform among $`d-|S(c)|\ge d-t`$ unseen indices. The sum of the squared label projections is at most $`\|v_c\|^2`$. This proves

```math
 (d-t)f_{t+1}\ge(d-t-1)f_t .
```

The same inequality holds at $t=Q$ with $`f_{Q+1}`$ the actual failure probability, by applying the same bound to the final guess on unvisited sectors. Therefore $`d f_{Q+1}\ge d-Q-1`$. This proves the exact upper, and the cyclic testing strategy still attains it. No padding or ancillary input promise is needed for this comparison.

## Plain permutations with additional input positions

For $d$ candidate labels let the work basis be $`(i,r)`$ with $d$ groups and $L$ positions each, both powers of two. Initialize the work uniformly on $`(i,0)`$. A single input $`(j,0)`$ uses $A$ and all others use $B$. After the word operation apply independent uniform permutations $`\rho_i`$ within the groups. They are fixed across all calls. Take $j$ uniform and independent. There are **no phases** in the hidden postcomposition. All positions, including those with $`r\ne0`$, are legal training inputs. There is no image advice.

The mean probability of a verified submission is at most

```math
 \frac{Q+1}{d}+\frac{3Q}{L}
     +2(\sqrt 2+\sqrt5)\frac{Q}{\sqrt L}.
 \qquad (1)
```

Consequently $`L=d^2`$ forces order $d$ calls for constant success. The work dimension is then $`d^3`$. The bound is in the number of candidates, equivalently reciprocal original acceptance. For an explicit polynomial-size family take at least $d$ printed index bits and implement every permutation by a reversible lookup with a forward and reverse table. The public description or an actual inverse changes the problem.

The comparison is [Elbassioni, Gajjala and Ray, version 3, Corollary 5.5 and Lemma 5.7](https://arxiv.org/pdf/2609.03628v3#page=18). Grant the sparse correction and the persistent record idea for a permutation completion. Their Theorem 3.2 compares distributions satisfying a restriction condition. Their Section 5 solves a Simon promise. Here the hidden change is at one candidate, the word operation there is unitary, and an empty computation must pay once across all marks. We use one independent completion per group and give the estimates directly.

### An isometry for a random completion

For each group independently, choose a uniform $w$ among its $L$ positions, independently of the real permutation $`\rho`$. Set

```math
 \pi=\rho\circ(0\,w),\qquad t=\rho(0).
```

Here $w=0$ means no transposition. The pair $`(\pi,t)`$ is a uniform permutation and an independent uniform position. Indeed $`w=\pi^{-1}(t)`$ recovers the input pair. In the comparison query, append a fresh cleanup bit and route the position as follows, preserving the same word operation.

```math
 0\longmapsto(t,0),\qquad
 r\ne0\longmapsto(\pi(r),[\,\pi(r)=t\,]).
```

This is an isometry. Only a collision of two position outputs can require the bit. No subsequent operation of the algorithm sees that bit. Compare the real call with an appended zero. Conditional on the real permutations the two calls disagree only at nonzero $w$ in each group. The two images there are orthogonal and groups have disjoint outputs. Therefore on any unit input independent of the swaps given the real permutations, expected squared difference is at most $2/L$. This remains true on a controlled call with a bypass, arbitrary word data and entanglement. Telescoping with a real prefix and comparison suffix bounds the change of a final event probability by $`2Q\sqrt{2/L}`$.

### A contractive recording of the input groups

Fix all comparison permutations $`\pi_i`$. Purify the independent positions $`t_i`$ in cells initialized to their uniform vectors, with queries controlled on cell basis values. This realizes the comparison average when the cells are traced out. In a group let $P$ project its cell onto the uniform vector and $`R=I-P`$. The spaces are called unrecorded and recorded. Let $T$ be its comparison isometry, $D$ the input projection onto $`r\ne0`$ and an unrecorded cell, and $`T_0`$ the action on these background positions always writing $`(\pi(r),0)`$. Replace the active query block in that group by

```math
 \widetilde T=T_0D+RT(I-D).
```

The bypass remains an isometry in its own control space. The two displayed terms have orthogonal inputs and orthogonal cell outputs, so the map is a contraction even on a superposition of special and background addresses. A recorded cell stays recorded, and querying position zero always puts its cell in the recorded space.

Here are the operator costs on the three orthogonal input types.

1. On position zero the deleted uniform component has norm $`1/\sqrt L`$. Copying $t$ into the output makes its different basis values orthogonal.
2. On unrecorded background, only the equality test $`t=\pi(r)`$ changes the bit. Its difference matrix on that input has norm $`\sqrt{2/L}`$.
3. On recorded background the map deletes $PTR$. The baseline has zero such block. The difference from baseline is a bit change times a projection onto the one basis value $`\pi(r)`$ in the cell, followed by the uniform projection. Its norm is at most $`\sqrt{2/L}`$ here too.

For each of the last two estimates distinct $r$ have distinct output positions. The word operations preserve norms in every case. Cauchy–Schwarz across the three input types bounds $`\|T-\widetilde T\|\le\sqrt{5/L}`$. Further, loss of squared norm for an input $v$ equals $`\|PT(I-D)v\|^2`$. Only types one and three enter this loss, so it is at most $`3\|v\|^2/L`$. Direct sums over the groups and spectators preserve the estimates.

### One empty computation suffices

The recorded computation differs from the comparison by at most $`Q\sqrt{5/L}`$ in vector norm. Its event probabilities differ by at most twice this, even though it is subnormalized. After $Q$ calls its total squared mass is at least $`1-3Q/L`$. In a decomposition by the set of recorded cells, every set has size at most $Q$. The sector with $j$ unrecorded is exactly the same for the marked and empty recorded computations. Indeed their only different word action occurs at position zero of group $j$, which necessarily records that cell. No later operation can remove the record.

On the empty recorded computation examine the recorded set and terminal guess. The mean mass whose set or guess covers $j$ is at most $`(Q+1)/d`$. Its complement is a common failure event, so the **mean failure mass** on the marked recorded computations is at least $`1-3Q/L-(Q+1)/d`$. Include the two hybrid errors to obtain (1). Measuring a record in this proof is only an analysis of a final joint state. The algorithm is never given the record.

## Original input and finite checks

[Signed experiment](../experiments/training_without_inverting_a_mixer_that_relabels_its_work.py) at `c05cb2fff`. Run `python3 -B experiments/training_without_inverting_a_mixer_that_relabels_its_work.py` with NumPy. The following are numerical checks, separate from the proof for growing inputs.

* Both signs of the eight-clause case give 512 combinations of mark, dimension, padding and postcomposition. The tested candidate counts are 2, 4, 8 and 16. The largest work space has 64 labels, including the example of four candidates with sixteen positions each. The tests check every direction in the verifier output, the reciprocal initial mass, rank-one transition, basis probes, conjugated reflection, each prefix of distinct trials and the explicit reader. The relative word unitary has both signs as eigenvalues. With its positive eigenstate the outgoing work map is available for one forward call after undoing the known empty word action. With the negative eigenstate it includes a sign on the marked input.
* On eight labels, the [former one-call rule](counting-early-verifier-queries-for-a-single-report-phase.md#exact-oracle-optimum) gets $25/32$ with identity relabeling and $1/32$ with a cyclic shift. Thirty-two cases include both orientations. This failure of one strategy is not an unpadded permutation lower bound.
* When the receiving image is given, the Holman–Ramachandran–Yirka computation retains the abort weight at each iteration. Its positive eigenstate restriction is formed as an explicit matrix for the simulation, counting one invocation per matrix use. With $`\lfloor\sqrt d\rfloor`$ iterations and the preliminary check, the early budgets 5, 9, 17 give verified probabilities $0.598145$, $0.701754$, $0.719740$ respectively at $d=8,16,64$, on both signs. This includes all aborts. Adding hidden column phases to these particular gates gives at most $0.061$ in these six examples. The asymptotic loss follows from the visit calculation.
* With four possible marks the experiment expands three controlled slots, with bypass, both signs on the word eigenstates and intervening complex unitaries. The complete density matches the sum over 35 visit vectors after enumerating all 256 tables of fourth roots. A separate run uses a dense outgoing unitary. In the given-image case all 24 permutations on four inputs satisfy the restriction and hazard tests. Two and three slots give 75 and 244 distinct restricted coefficient keys, respectively.
* The completion check runs all 718 pairs of one real permutation and one swapped index for two through five positions, plus 64 larger controls. It checks the full operator estimates and the actual special-input leakage. Three cells and three calls including basis changes, word controls, unused positions and retained cleanup bits verify all unvisited sectors directly. Their empty contraction has total mass about $0.878361$.

[Lean 4.19](../lean/ForwardWorkVisitBudget.lean) checks the number of visited inputs, equality along untouched paths, the finite guess charge and the unvisited mass recurrence including its last guess. From the sibling Mathlib workspace use `lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/ForwardWorkVisitBudget.lean`. The six declarations use only standard axioms. The coefficient orthogonality, unitary comparisons and contraction proof are outside Lean.

The primary comparisons used the names *in-place permutation inversion*, *forward-erasing queries with random garbage* and *state distinguishing without inverse queries*. [Wang, Carolan and Childs, version 1, Theorem 1.1](https://arxiv.org/pdf/2610.05389v1#page=3) give a forward lower bound for a small rotation in a high-dimensional state-distinguishing test. Their input and the known receiving label here are different promises. A global phase alone cannot substitute for the independent column phases. The paid [two-rotation upper bound](separating-initial-acceptance-and-report-overlap-in-verifier-training.md) therefore genuinely uses access that can affect its cost, even with identical probabilities for every individual verification. Nothing here establishes a separation for polynomial-time algorithms on the printed signed input.

## Simulating the phase average by requesting classical columns

There is a query-only consequence for any fixed unphased oracle table. A classical request at label $i$ returns a full description of its isometry $`V_i`$ on a publicly identified input subspace $`P_i`$. These projections partition the register. The isometries have mutually orthogonal output ranges. Add an orthogonal bypass, label zero, with known action and phase one. The quantum algorithm makes $Q$ controlled forward queries with the same independent uniform column phases of order greater than $Q$. Allow an exact probability sampler and unrestricted computation on classical descriptions, for instance gates with algebraic entries. Purify all intermediate measurements, retain the classical answers coherently and include any final decision in the measured output.

The output law averaged over phases can be sampled with at most $Q$ classical requests. Start with the zero histogram. After each interposed gate take the current count $c$ and recompute its vector $`v_c`$ from the start, coherently adding the contributions of **all** ordered histories having these counts. They use only the previously requested labels. Select the next $i$ with probability

```math
 \frac{\|P_i v_c\|^2}{\|v_c\|^2}.
```

Only now request the selected column if new. Add one visit to its count, with no increment on bypass. Inductively the count law is $`\|v_c\|^2`$. For a given new count and last label there is at most one preceding count. Distinct last labels contribute orthogonal vectors even after the next common gate. The transition therefore adds exactly their squared norms. Zero vectors are never sampled. Finally measure the classical description of the normalized vector at the sampled count according to the prescribed terminal measurement. The phase average proved above gives the claimed law.

This does not simulate a specified phase table, and the reconstruction may try up to $`(Q+1)^Q`$ histories with exponentially large state vectors. [Direct replay](../experiments/replaying_the_visit_histogram_of_a_tagged_work_oracle.py) at `d9940888d` tries four three-slot circuits with a two-dimensional payload per label. All 105 transitions in each circuit reconstruct the complete density averaged over 256 phase tables. There are 125 paths and up to six with a common histogram. Measuring every visited address and forgetting it instead changes computational-basis probabilities by $0.044$ to $0.076$ in total variation, rounded to three decimals.
