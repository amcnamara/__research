# One quantum state about the count before a public hash

In [the verified search with count advice](pricing-a-count-message-before-the-verified-public-hash.md), replacing the sender's classical letter by one quantum state gives the **same required dimension** as the size of the randomized classical alphabet. This holds even when the receiver can keep the state until after seeing the complete history, couple it coherently to all subsequent queries and adapt after measurements. No decoding at the start of the search is required.

## Quantifiers

Use $n$ names, $`q=2^d=2^{\lceil\log_2(n+2)\rceil}\ge8`$ widths, and a known affine space of size $`N=2^R`$. Draw a uniform hidden $M$-set in that space. Grant reversible membership including queries outside the selected hash. A sender knows the count $M$ only, besides the public parameters. It sends a single state of dimension $D$ **before** the public history, independently of the actual set. There is no prior entanglement or other channel. Shared classical randomness independent of the history and the set is allowed. There is no second state, preparation oracle, reflection about the input state or free indication of force.

Keep the [actual ordinary history](searching-a-public-bucket-without-the-witness-count-under-both-clocks.md#experiment-and-comparison), including all rows, unused and disabled choices, mask and polarity. Call $F$ the event that at least one genuine word passes the active affine hash and all such words give the same answer on this mask. Credit only a verified member surviving the hash. Charge every call including failures, inverse queries and the final verification. A measurement can end an attempt. A controlled call that is executed costs a full call. The ordinary and forced expected costs must each be at most $T$ separately for every $`1\le M\le N`$, with $`T\ge1`$. Expectations include the set, history, advice and receiver randomness. The conditional verified score on $F$ must be at least $`a S(M)`$, for a fixed $`a\gt0`$, where the [size-informed scale](reading-a-forced-mask-by-searching-the-public-hash-bucket.md) is

```math
 S(M)=\min\{1,(T^2M/N)^{1/3},T\sqrt{q M/N}\}.
```

Write $`\tau=\lfloor\log_2 T\rfloor`$, $`H=\max(0,R-2\tau)`$. Then

```math
 D=\Omega_a(1+\min(H,d)).
```

Conversely $`D=O(1+\min(H,d))`$ suffices for an absolute positive $a$. Encode the [randomized count letter](pricing-a-count-message-before-the-verified-public-hash.md#randomizing-the-count-message) in an orthogonal basis, read it, and run the earlier policy including its global aborts. That construction respects both clocks on each fixed set. The lower bound actually uses only the forced clock, and only counts in a short range.

## The empty computation gives a measurement

Take $`g=\min(d,\lfloor H/2\rfloor)`$ large. For bounded $g$ the dimension bound follows from $`D\ge1`$. Use levels $j$ with

```math
 M_j=2^j,\qquad h_j=H-j,\qquad 7g/4\le h_j\le2g.
```

These are legal nonnegative levels. At them $`S(M_j)\ge S_j=2^{-h_j/3}`$ by direct substitution. We can first truncate the receiver to a common finite clock while retaining at least $`a S_j/2`$ on every selected level. Verified outputs arrive in finite time, and there are only finitely many levels for each parameter choice. This needs no termination hypothesis on the empty oracle.

For a consistent hash of rank $i$ restricted to the affine space there are $`Y_i=N2^{-i}`$ surviving addresses to search. Write $`D_i`$ for this rank-and-consistency event. Width probabilities lie between $`1/(2q)`$ and $`5/q`$. For every $`0\le i\le R`$,

```math
 \frac1{8q}\le \Pr(D_i)\le\frac{10}{q}.
```

Width $i$ gives full rank with probability at least a quarter. Use the product of $`1-2^{-k}`$ for $`1\le k\le i`$, bounding the tail after its first factor below by one minus the sum of the omitted probabilities. For the upper bound use consistency probability $`2^{i-m}`$ at width $`m\ge i`$ given rank $i$, and sum.

For each $i$ define a yes/no test of the supplied quantum message.

1. Draw the **ordinary** history conditioned on $`D_i`$, including its independent mask and polarity.
2. Choose a uniform index from one to $`L_i=\lceil\sqrt{Y_i}/4\rceil`$.
3. Run the receiver up to that call with the empty membership oracle. Say yes if the call is reached.

This simulation has no hidden-set input. For a fixed shared seed the resulting yes probability is linear in the input density matrix, hence given by an effect $`0\le E_i\le I`$. The effect depends on the receiver and public parameters only. For a sender at level $j$, denote its mean power by $`e_{ij}`$, also averaging over shared seeds. If $`C_j(w)`$ is the expected empty expense at history $w$ up to $`L_i`$ calls, then

```math
 b_{ij}=\mathbb E_w[1_{D_i} C_j(w)]
       =\Pr(D_i)L_i e_{ij}.
```

The search itself need never actually run this test. Its entire use of the message, including possible measurements before the first query, enters the simulated receiver.

### Correct level and false alarms

Let $`s_{ij}`$ be the contribution of rank $i$ to conditional verified success at $j$. Use the [initial empty-run comparison](searching-a-public-bucket-without-the-witness-count-under-both-clocks.md#the-empty-run-through-the-first-expensive-step) and [large-bucket bound](searching-a-public-bucket-without-the-witness-count-under-both-clocks.md#large-buckets-under-the-target-count) at each fixed state. These estimates still hold because the message is independent of the actual marked set. All cost charges are linear after fixing the count, so we can average over shared seeds. With $`\alpha_j=2^j/N`$ they give

```math
 \begin{aligned}
 \sum_{i\lt l}s_{ij}&\le O(T\sqrt{2^l/N})\quad(l\ge j),\\[0pt]
 s_{ij}&\le O(q\alpha_j\sqrt{Y_i}\, b_{ij})
        \le O(2^{j-i}e_{ij}),\\[0pt]
 b_{il}&\le O(T\,2^{i-l}/q)\quad(i\ge l).
 \end{aligned}
```

The second inequality credits only verified answers and includes all attempts that run longer than the tested horizon. In the last inequality the **input is the message for level** $l$. For a fixed history in $`D_i`$, exactly one survivor under that count occurs with probability at least $`2^{l-i}/e`$. This makes the history forced regardless of the indicated signs. Each address then has mark probability at most $`1/Y_i`$, including outside the bucket. Its actual short-run charge bounds the empty expense up to a constant factor. This use of a separate input at each level is why no prior assumption on the overlap of message states is necessary.

Select the rank window

```math
 W_j=\{i:|i-j-h_j/3|\le b\}
```

for a large constant integer $b$ depending only on $a$. For sufficiently large $g$ the window fits within the legal ranks and its first rank exceeds every selected level. Ranks below it contribute at most $`O(S_j2^{-b/2})`$ by the first estimate. Ranks above it contribute at most $`O(S_j2^{-b})`$ by summing the second estimate with power at most one. Take $b$ so that the middle contributes at least $`aS_j/4`$. Since its coefficients $`2^{j-i}`$ are at most $`2^b S_j`$, a uniform choice of rank in $`W_j`$ yields a test $`Q_j`$ with mean power at least a constant $`\kappa\gt0`$ on the $j$ message.

On the other hand, for any later selected level $`l\gt j`$ and any rank $`i\in W_j`$, use the third estimate with the lower bound on $`\Pr(D_i)L_i`$. It gives

```math
 e_{il}\le O\left(T2^{i-l}/\sqrt{Y_i}\right)
   = O\left(2^{j-l+3(i-j-h_j/3)/2}\right)
   \le K2^{j-l}
```

with $K$ depending only on $a$. This bounds the mean false alarm of the whole $`Q_j`$ test as well.

## A single measurement on a single message

Retain every $s$-th level in increasing order, with spacing $s$ an integer constant chosen below. Implement each $`Q_j`$ as a projective test with fresh ancillas. For example purify the public draws, defer all receiver measurements, simulate the empty computation reversibly up to its test flag, measure that flag and undo the computation. This is projection in the original coordinates of the message and work. On yes, output $j$ and stop. On no, retain the resulting disturbed state and use new work registers for the next test. There is one copy throughout.

To see why fresh-state powers suffice here, fix the true retained level $l$. Purify its input including mixed advice and all work. Include classical shared seeds in a direct sum with their probability weights, taking each operation blockwise. For this calculation write the resulting unit vector as $v$, the enlarged yes projectors as $`P_j`$, and the corresponding no projectors as $`N_j=I-P_j`$. The vector on the all-no branch before the true test is the unnormalized product of previous no projectors applied to $v$. Its distance to $v$ is at most

```math
 \sum_{j\lt l}\|(N_j-I)v\|
 =\sum_{j\lt l}\|P_jv\|
 \le\sqrt K\sum_{b'=1}^{\infty}2^{-b's/2}.
```

The sum is over retained levels. To prove the first inequality, at each step compare the current vector and $v$ **after the same contraction**, then add the displacement on $v$. Equivalently apply the argument per seed and use the triangle inequality on root mean squares. No test has to commute with another. Choose $s$ so the bound is at most $`\sqrt\kappa/2`$. The fresh yes norm is at least $`\sqrt\kappa`$. The actual norm of the branch that first says yes at $l$ is at least half that much. Thus this one decoder identifies $l$ with probability at least $`\kappa/4`$, including all erroneous early stops.

The number of retained levels is $`\Omega_a(g)`$. Apply [Nayak and Salzman, January 2006, Theorem 3.1](https://www.math.uwaterloo.ca/~anayak/papers/NayakS06.pdf#page=6) to their uniform distribution. For completeness, with $L$ levels and any fixed shared seed, the sum of the traces of the decoder's positive effects is at most $D$. The probability of identifying a uniform level is at most $`D/L`$ since each message density matrix is at most the identity. Averaging over seeds proves the dimension bound. This step needs absence of shared entanglement.

This uses the same elementary probability principle as the [sequential clause checks](measurement-memory-test.md). [Gao, version two, Theorem 1](https://arxiv.org/pdf/1410.5688v2#page=3) gives more general disturbance estimates. Here the sum of square roots converges, so direct contraction suffices even when the final fresh yes probability is small. [Montanaro, Section 2](https://arxiv.org/pdf/0908.3066#page=5) assumes advice on mark locations. The measurement constructed here instead obtains information about the **count** from hypothetical early expenses.

### Gate cost if a uniform receiver is available

The dimension proof only needs existence of the measurement. There is also an implementation under extra hypotheses. Suppose $T$ is polynomial, the receiver is uniform with a known polynomial expected gate bound on forced histories, and it permits reversible simulation on a bounded horizon. Its required forced scores in the selected range are at least $`a q^{-2/3}`$. A common gate cutoff of $`2q/a`$ times the bound suffices by Markov, with an independent fair answer on timeout. Each rank test uses a call index at most $`O_a(Tq)`$ since $`h_j\le2d`$. Empty-oracle calls in the test are identities.

Conditioning on $`D_i`$ costs $`O(q)`$ ordinary history draws in expectation, each with polynomial binary elimination. Uniform rank selection within a window and uniform call indices use bounded rejection from powers of two with acceptance at least a half. Use polynomial cutoffs on all these draws to make the probability of any failure smaller than $`\kappa/8`$ over the selected grid, and declare a miss on failure. They can be chosen classically ahead of the sequential measurement. Purify the remaining bounded receiver, use the flag test and the inverse once per selected level, and keep every earlier ancilla separate. This yields a polynomial-time count decoder on the selected grid under these hypotheses. It has no query to a live oracle and no call to a source of further advice states. The elapsed gate bound does not follow from the search's query count alone.

## Controls

[The checker](../experiments/sending_one_quantum_state_about_the_count_before_a_public_hash.py) at `3b81e8bb8` begins with a qubit for three levels represented by $`(1,0)`$, $`(3/5,4/5)`$ and $`(0,1)`$. Even the three projectors onto those states have first-yes powers $`1,0.4096,0.1296`$ in that order despite fresh powers all one. In a separate mixed-state test of 25 levels the fresh powers are at least 0.75. With spacing six, the minimum sequential success is about 0.7271. The tests use the positive square root for the no operation, another valid instrument with the same telescoping bound since $`(I-\sqrt{I-Q})^2\le Q`$ for an effect $Q$.

### A message still coherent through the verifier

Use fourteen names, $`q=16`$, $`R=12`$, $`T=2`$, and the above three states in order for counts two, four and eight. The receiver chooses to start with probability a half on consistent ranks four through six only. Put $`Y=Y_i`$, $`L=L_i`$, and index the $Y$ addresses by free coordinates. Prepare a uniform address. On its second half rotate the qubit by

```math
 U=\frac15\begin{pmatrix}4&-3\\[0pt]3&4\end{pmatrix}.
```

The joint state has Schmidt rank two before the membership query. Mark the true addresses by a sign, reflect about the uniform address and undo the controlled rotation. Test the qubit against the state indexed by this **rank**, with rank four testing the first state. A failure stops. On success perform another $`L-2`$ Grover steps on the address and then verify the measured address, accounting for all $L$ calls on this branch. This implementation measures the qubit only after the first query. These are constant-size real unitaries in the query comparison.

If $P$ is the corresponding rank-one qubit projector, empty membership swaps the two uniform halves under the first diffusion. The reach-test effect is

```math
 E_i=\frac{I+(L-1)(9I+7P)/25}{2L}.
```

Indeed the qubit test averages the two opposite conjugations by $U$. The first two effects have commutator of Frobenius norm about 0.006652. The three fresh powers are 0.365, 0.38 and 0.41, while sequential positive-square-root testing gives about 0.365, 0.26675 and 0.19826. This is a finite cost comparison. These closely spaced levels do not instantiate the asymptotic spacing guarantee.

The exact rational calculation groups the marked and unmarked addresses on each half. Conditional on rank and total occupancy, their split is hypergeometric. The full rank law includes inconsistent and disabled histories. For the three counts every possible surviving tag set has full linear rank by the [odd-power argument](searching-a-public-bucket-without-the-witness-count-under-both-clocks.md#public-implementation-and-checks). Thus on a nonempty set of $X$ survivors the mask forces with probability $`2^{1-X}`$. All 405 compressed calculations agreed to within $`10^{-12}`$ with direct state-vector evolution. The following values are rounded.

| Mark count | Forced success | Ordinary success | Forced mean calls | Ordinary mean calls |
|---:|---:|---:|---:|---:|
| 2 | 0.002070879 | 0.000465384 | 0.054461591 | 0.145391746 |
| 4 | 0.006083136 | 0.000804385 | 0.164383317 | 0.145414076 |
| 8 | 0.008518352 | 0.000887067 | 0.336243141 | 0.135820730 |

### The visible signed shortcut

At the same dimensions take the first twelve names free in the supplied affine space. On the actual signed input four clauses per later name after the first three force it to zero. A truth table on the first three names allows precisely the first two, four or eight words. Read those signed tables by public offsets and check the received rows. One can try the whole list directly, with no advice. On selected live histories at ranks four, five and six the qubit search's respective success probabilities were about 0.123055, 0.230475 and 0.330625. All hits in each case have equal amplitude and answer. A representative word on each polarity passed the actual check, the opposite pin failed, and three dead controls had no success. The layouts have 18,029 names and respectively 70,225, 70,223 and 70,219 active clauses. The separate [translated ball](reading-a-forced-mask-by-searching-the-public-hash-bucket.md#a-public-formula-with-exponential-dilution) replay gave twelve successful original checks and six dead controls. Use the earlier public implementation cost including both signed prefixes, the $`8\binom{J}{3}`$ positions per $J$-name layout with fixed disabled defaults, and the full deterministic completions. The experiments operate on the active offsets. No membership lower bound transfers to unrestricted signed inspection.

[Lean 4.19](../lean/QuantumCountWindow.lean) checks accumulation of distances on an unmodified vector for a list of arbitrary contractions, the resulting yes bound and the geometric sum. From the adjacent Mathlib tree run `lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/QuantumCountWindow.lean`. The declarations `QuantumCountWindow.accumulated`, `finalYes` and `separated` use `propext`, `Classical.choice` and `Quot.sound`. The effects, probability estimates and uniformity argument are written proofs. The comparison with random access codes, state discrimination and sequential testing supplies the final dimension charge once the early-work measurement exists. Priority is open. The sender still receives the count, and the test gives no unconditional SAT algorithm.
