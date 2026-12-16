# Seeing every public mask before the first answer

December 16, 2026 · `MISS` · r1869 · Family 947.

**Direct test.** Take one public signed hash. Give a menu of readers every mask and every trial in advance. The readers can solve the original clauses, coordinate their answers, and see earlier truths before replying. Can one always avoid giving the same reply on two opposite forced labels? On the actual law of a batch conditioned jointly forced, **any inverse-polynomial excess over the menu's fair-label success suffices for randomized polynomial SAT search**, assuming this on every satisfiable source. The fraction of true answers at each individual position can be exactly one half. The decisive quantity uses whole strings.

There is a sharp single-preparation quantum lower bound on verified mass for the more general task of listing possible labels. A classical reduction uses a randomly chosen parity of the list. Neither proof requires a supplied isolated seed, the ability to recognize forced questions, or agreement on an approximate answer. Neither establishes the required excess or an unconditional failure of direct search.

## Price and scope

Use the [one public hash and its tag](one-witness-from-the-average-over-forced-histories.md) on $n$ names. Retain its exact law of the seed $s$, including all unused affine rows and the extra width-zero settings. Use **one** such seed. Draw a matrix $M$ of $b$ independent uniform masks of length $D$. The number $`b\ge1`$ may be polynomial. Take a fixed public vector $z$ of polarity bits, or sample it independently. One can use the same polarity everywhere. Print both signed trials for every mask. There is no mask oracle. The printed history includes the seed and the mask.

A seed has a bucket of source solutions. If nonempty, write the affine hull of their tags as $`u+V`$, with $`d=\dim V`$. The event $E$ that **all** questions are forced requires a nonempty bucket and every row in $`V^\perp`$. Then the true label vector is $`Y=Mu+z`$. Any one bucket word supplies a legal completion in every true arm. Conditional on a nonempty fixed seed the event has probability $`p_s=2^{-bd}`$. Use zero for dead seeds. Write $`\rho=\mathbb E_s p_s`$. This conditioning weights each seed **once** by $`p_s`$. It differs from choosing independent seeds for the positions or choosing a seed conditioned on a single forced history.

Grant the prior singleton and tag bounds. For nonempty source and the original width parameter $q$,

```math
\frac{3}{32q}\le \rho\le\frac{18}{q}.
```

The lower bound uses the probability of exactly one survivor, independent of $b$. The upper bound uses just the first column question. At $`d\lt t`$, every vector in $`u+V`$ can be decoded to an odd number of at most $t$ actual bucket solutions. Indeed take an affine basis of $`d+1`$ survivor tags and use the odd power-sum decoder. The receiver needs no such basis. Decode, re-encode and check the original formula and hash. For the original superlogarithmic $t$, seeds with larger dimension have joint forced mass at most $`2^{-bt}`$.

A uniform procedure on the full batch produces a distinct list $`C(M)`$ of label strings with size at most $L$. Dependence on the seed, polarity, source, precomputation and independent coins is suppressed. Charge polynomial time on **all** calls including false histories, flexible and dead rows. Put $`Q=2^b`$. The comparison and tail allowance are

```math
\Delta=\mathbb E\left[1_{\{Y\in C(M)\}}-\frac{|C(M)|}{Q}\ \middle|\ E\right],
\qquad
\gamma=(|\Delta|-2^{-bt}/\rho)_+.
```

Thus a negative excess works too. The uniform comparator keeps the same conditional public inputs and list, replacing only the labels by a uniformly random string. With $L$ a positive power of two, a single coherent list preparation returns a verified witness with probability at least

```math
\boxed{\frac{\rho\,\gamma^2}{(1-1/Q)L}}. \qquad (1)
```

The start is **before** conditioning. Round an arbitrary list cap up to a power of two or include the cost of preparing its uniform index. Generate the list with bounded reversible work, read one index in uniform superposition, mark invalid slots as failures and use the distinct listed entry to erase the slot number on valid slots. Reverse the list generation. For example, store the listed bits by sorted rank and reversibly compute the inverse rank by scanning for equality. On invalid slots keep separate failure garbage. Nothing is discarded by assuming a successful projection. This charges the entire classical generation and its inverse, including any search, deduplication, all failed trials and all public circuit preparation. All subsequent transforms use Hadamards and bit signs. We make no forward-only claim for a black box producing a list in unknown work.

## The actual amplitude calculation

Fix the seed, polarity and coins. Work on a nonempty bucket of rank below $t$. Put $`R=2^{bD}`$. On the clean flag the initial amplitude at $`(M,y)`$ is $`1_{\{y\in C(M)\}}/\sqrt{RL}`$. Translate the label by $z$ and transform both registers. For nonzero label frequency $a$, define

```math
f_a(M)=\sum_{y\in C(M)}(-1)^{a\cdot(y+z)},\qquad
\widehat f_a(W)=\mathbb E_M\, f_a(M)(-1)^{W\cdot M}.
```

The dot on matrices sums over all entries. The amplitude at $`(W,a)`$ on the clean flag is $`\widehat f_a(W)/\sqrt{QL}`$. For this $a$ use all $`W\in S_a`$ with row $i$ in $`a_i u+V`$ at every index $i$. There are $`p_s^{-1}`$ such matrices. Every one gives a valid odd sum at the first index with $`a_i=1`$. No test of membership in $`S_a`$ is needed.

For a forced $M$, every character of that coset equals $`(-1)^{a\cdot Mu}`$. Otherwise a failed orthogonality at one row supplies a translation by an element of $V$ pairing opposite characters. Hence

```math[0pt]
\begin{aligned}
\sum_{a\ne0}\sum_{W\in S_a}\widehat f_a(W)
&=p_s^{-1}\mathbb E_M\,1_E
  \sum_{y\in C(M)}\sum_{a\ne0}(-1)^{a\cdot(y+Y)}\\
&= Q\,\Delta_s,
\end{aligned}
```

where $`\Delta_s`$ is the analogous conditional excess with the present seed, coins and signs fixed. The omitted zero frequency subtracts the actual size of each list, including duplicate predictions only once. Cauchy on $`(Q-1)/p_s`$ cells gives verified probability at least $`p_s\Delta_s^2/((1-1/Q)L)`$. Average over the draws. On retained seeds the signed mean of $`p_s\Delta_s`$ has absolute value at least $`\rho\gamma`$, and the total retained weight is at most $\rho$. Weighted Cauchy proves (1).

[ForcedPublicMaskBatch](../lean/ForcedPublicMaskBatch.lean) at `4a186efab` checks the sign cancellation, actual-list subtraction and squared-energy inequality on a general finite matrix. Apply `joint_energy` to translated labels and unnormalized sums with $`p(M)=1_E/p_s`$. Its hypotheses are the coset identity and nonzero label orthogonality just used. The product law, reversible implementation, tag decoding and outer weighted Cauchy are separate steps. Lean 4.19 at trust zero checks all three declarations with `propext`, `Classical.choice` and `Quot.sound`.

## A classical extraction without advice on which seed to use

Credit [Goldreich and Levin, Lemma 4](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=5) for selecting a random binary matrix at a prescribed nonzero output combination. Their statement covers multiple hard-core bits for padded functions. [Adcock and Cleve, Theorem 2](https://arxiv.org/pdf/quant-ph/0108095v1#page=6) and the earlier [single-column extraction](one-witness-from-the-average-over-forced-histories.md#one-coherent-attempt) give the one-bit comparisons. The additional issue here is the unobserved conditional distribution of **all** rows with nonunique inverses. No claim of independent priority for the projection or the hard-core theorem.

Draw the original seed and signs unconditionally. Fix a nonzero $a$ uniformly and a pivot $j$ where it is one. Draw all rows except $j$ uniformly once. For a variable aggregate row $m$ set

```math
M_j=m+\sum_{i\ne j}a_i M_i.
```

Use a single uniform list index throughout this attempt. On input $m$ generate the entire list for that substituted batch and return the sign $`(-1)^{a\cdot(y+z)}`$ of the indexed word. An absent slot gives a fair sign fixed once for this attempt. All coins are fixed before the listing algorithm's calls. Denote this Boolean sign function by $g$.

In analysis only, retain nonempty seeds with $`d\lt t`$ and every other row in $`V^\perp`$. On a retained attempt put

```math
X=\mathbb E_m\, 1_{\{m\in V^\perp\}}g(m)(-1)^{m\cdot u}
  =2^{-d}\sum_{w\in u+V}\widehat g(w).
```

Put $`X=0`$ otherwise. Substitution is a bijection of the entire random matrix and carries the retained test including $m$ to the all-forced event. Averaging the index gives $`f_a/L`$. Summing the nonzero label characters gives

```math
\mathbb E X
=\frac{1}{(1-1/Q)L}\,\mathbb E_s 1_{\{d\lt t\}}p_s\Delta_s,
```

with dead seeds contributing zero and signs and coins averaged on the right. In particular $`\mathbb E|X|\ge\rho\gamma/L`$. For any known inverse-polynomial lower bound $\eta$ on this quantity, at least an $`\eta/2`$ fraction of all attempts have $`|X|\ge\eta/2`$. On these, the single-row sign oracle has a coefficient of magnitude at least $`\eta/2`$ in the true affine hull. Use the [Goldreich–Levin listing algorithm](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=4) at that threshold with constant success. Decode and verify all returned candidates. This needs polynomially many calls and time in $n$, $b$, $L$ and $`1/\eta`$, including calls that find no legal word. A zero $a$ from uniform independent bits can simply waste the attempt for a bounded clock. Constant-fold amplification takes $`O(1/\eta)`$ attempts for fixed success when the coefficient lister has constant success. Nothing is assumed about replies on dead rows. The algorithm never accepts an unsatisfied formula.

## Applying the test to the readers

Give $G$ deterministic polynomial-time modes **all** public masks and trials before any answers. They may see previous true labels as they go. Even a permutation of the order chosen adaptively by each mode is allowed, provided it answers each position once before receiving that position's truth. Count any extra advice as additional modes. A mode whose replies never agree on opposite labels must, when both labels occur, give either the true vector or its complement. So include both constant label strings and try the two orientations of every mode. Feed back the putative truth after each prediction. The first divergence argument shows these paths give exactly the noncolliding label set after deduplication. Size is at most $`2G+2`$. This counts **all** orientation paths and all replays. A direct verifier-based search gets precisely the same opportunity. The two constant truth vectors are essential when the inputs have not been preselected for balance.

Consequently, if on every satisfiable instance some mode escapes with probability greater than the fair-label comparator by an inverse polynomial on jointly forced batches, then $`\mathrm{NP}=\mathrm{RP}`$. It suffices to exceed $`(2G+2)2^{-b}`$ by that margin. Polynomially many modes and polynomial $b$ are allowed. This also applies with the absolute value of the excess. One may use a fixed list of polynomially many such procedures and try them all, even if the successful choice, the polarity or the sign of the excess is unknown. No learner or solution oracle has been supplied.

Conversely if $`\mathrm{NP}\ne\mathrm{RP}`$, for every such finite menu and every inverse-polynomial tolerance there are arbitrarily large **ordinary satisfiable sources** on which the conditional escape probability is at most $`(2G+2)2^{-b}`$ plus that tolerance. Otherwise hardcode finitely many small inputs and use the extraction. For $`b=\lceil\log_2(2G+2)\rceil+1`$ this gives a common collision for all modes on one batch, with probability at least one half less the tolerance. The same is true simultaneously as a probability bound on each of the two polarity laws at that same source. Repeated public masks have probability at most $`\binom b2 2^{-D}/\rho`$ conditionally and can be excluded for existence. All opposite labels are genuinely forced. With logarithmic $b$ one can also take as the list **all strings accepted by any one polynomial-time test** of the public batch with proposed labels. The same conclusion then bounds the distinguishing gap to independent uniform labels on the identical conditional batch. Every fixed finite family can be handled on one common source. A diagonal subsequence gives negligible advantage for each fixed uniform tester in an enumeration, with no algorithm asserted to find the subsequence.

There is no such unrestricted fake-label conclusion for long $b$. For $`b=D+k`$ just check that the proposed labels plus $z$ are in the image of $M$. All real labels pass and at most $`2^{-k}`$ of the uniform strings pass. This test can recognize a large list without generating a small one.

The external premise $`P=BQP`$ would make $`P\ne NP`$ suffice for the negative conclusion since $`\mathrm{RP}\subseteq\mathrm{BQP}`$. Without it the randomized premise is stronger. A direct polynomial SAT solver on the original numbered formulas could solve every call exactly and always escape. No unconditional exclusion of this possibility is established.

## Exact controls

The [joint batch checker](../experiments/joint_public_labels_on_one_forced_hash.py) at `55373f5ae` uses the old three-word source on 271 names with 904 active clauses and the corresponding empty source with 907. It rechecks all 524,288 original single-column completions and both trials. It additionally recovers the three projected mask bits with a blank reader layout and evaluates 2,048 complete printed witnesses over all survivor subsets, projections and both signs. Each of the eight projections has exactly 128 preimages among the 1,024 masks. The three tags are independent, so a reader using only those three projected mask bits per row has exactly zero amplitude outside their span. For four masks there are 4,096 projected matrices. The checker uses the full transform over these matrices and all sixteen label strings. This is an exact finite evaluation of the amplitudes rather than an execution on quantum hardware.

One mode predicts from the parity of the three projected bits with the public sign. It cancels the prediction at the **last** mask from its reply at every position and toggles again after a disagreement with the previously disclosed label. With all three words present and all four masks forced, every prediction equals the true label before these two adjustments. The last prediction is fair and there are no disagreements with the initial estimate. Hence the replies are correct exactly half the time at each position, yet this mode always escapes. Exhausting 256 possible estimate and true-label pairs checks the orientation simulation. Four of sixteen estimates give duplicate candidate labels. The actual fair-label comparator on the three-word bucket is $`15/64`$. The unconditioned mass of the counted Fourier cells there is $`343/1024`$. The XOR of the raw three words is the nonsolution 7. Decoding their tag sum recovers 1, 2 and 4 separately.

At the original uniform seed probabilities the joint forced fraction is $`792786841/8589934592`$. With this same three-tag rule the conditional escape probability is $`114565417/453021052`$, against $`15/64`$, at either sign. The checker independently performs every nonzero pivot projection on the same lookup tables, retaining flexible calls in the variable row. The direct enumeration comparator instead uses the least received survivor and escapes always on the forced inputs. It reads the clauses and tests all eight small assignments. This search has no general polynomial clock.

An initial sharpness check was false. Continuing the one-word list of the first survivor through flexible matrices gives verified sector mass $`15/16`$ on the three-word bucket, above the $`15/4096`$ lower bound. Erasing the list on flexible matrices attains the latter number exactly, and attains (1) also after weighting every seed. This control checks forcedness by enumeration and charges empty lists as failures. On a separate rank-ten print of seventeen masks, the full-label consistency test accepts exactly 1,024 of 131,072 fake strings and both real signed vectors.

```sh
python3 -B experiments/joint_public_labels_on_one_forced_hash.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/ForcedPublicMaskBatch.lean)
```
