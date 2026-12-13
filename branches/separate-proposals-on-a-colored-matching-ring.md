# Separate proposals for joint color parities on a connected matching ring

Control for the [opening cover comparison](../FRONTIER.md#joint-color-parity-at-the-three-cycle-marker), family 947. A distant exchange changes the ground marker probability from \(2/3\) to zero. Both alternatives have simple exact local samplers. Nevertheless a positive sampler that repeatedly proposes the two sides separately can pay exponentially even with arbitrary distributions on each side. A related bound applies to estimating each sector by nonnegative contributions from proposed matchings. It does not apply to an algorithm computing just the marker or aggregating completion weights before proposing.

## A control with two complementary ports

Use the two twelve-row programs of the [three-cycle reduction](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md#joint-color-parities-at-the-marker). Each of the following lists gives four rows by taking entries in the same position modulo four, numbered from one.

- The first list is \(1,2,\ldots,12\).
- The second is \(1,2,3,4,11,12,7,9,5,8,6,10\).
- The third is \(1,2,3,4,8,7,12,6,11,5,9,10\). The negative control interchanges its last 10 with 11.

The positive solutions are \(\{1,2,3,4\},\{3,5,8,10\},\{1,7,10,12\}\). Only the first survives the negative exchange. Thus labels 10 and 2 are complementary in both controls. Call the value of 10 the marker \(z\).

Make two chains, one for each label. A chain consists of \(m\) pairs of Latin blocks, a core and its satellite. Each block is the complete \(3\times3\) bipartite graph with edge \((i,j)\) colored by its own copy of \(i+j\bmod3\), indices starting at zero. Exchange the colors on the two \((0,1)\) edges of each pair. In each chain take the third-class positions for the core edges \((0,2)\) and the position of its control label. Rotate the labels by one along this cycle, from the control to the first core, through successive cores and back to the control. Keep the first two classes fixed.

At least one private color remains per block. A nonrotation permutation on three points uses one color three times and the others zero times, so even a single private color forces a rotation \(j=i+b\bmod3\). A repaired color row requires the incoming indicator to equal the exported indicator. Thus the two rotations in each pair agree on the flag \(x=[b=1]\). The core tests \([b=2]\) copy the control value around their chain. In particular both indicators returned to the control equal the ones it exported, so the original control rows still apply. Conversely these tests suffice, with each labelled matching counted once.

| Chain value | Core and satellite rotation shifts | Number of choices per pair |
|---|---|---:|
| 0 | \((0,0),(0,2),(1,1)\) | 3 |
| 1 | \((2,0),(2,2)\) | 2 |

Read the marker at the \((0,2)\) edge of a middle core in the first chain. Every path in the quotient incidence graph from there to the altered control must follow at least \(\lfloor(m-1)/2\rfloor\) consecutive joins. The full graph is connected. The first two classes are identical across the two programs. The marker-off/on counts are
\[
 (6^m,2\cdot6^m)\quad\hbox{and}\quad(6^m,0).
\]
For **either nonempty sector**, in the chain with value zero the \(m\) common flags are independent with probability \(1/3\) of one. This gives a nonuniform diagonal law across the cut between all satellites and everything else.

Choose the original default in the control, core shifts 0 and 2 in the respective chains and shift 0 in every satellite. Put each default choice first and the marked position second in the first row. The [linear service compiler](../experiments/linear_positive_triples_on_a_programmable_prism.py) preserves each solution once, including repeated incidences in the quotient. Its cycles visit the three classes. The exchange swaps two nondefault positions in the last class and changes four successor entries. The frame, default, readout, numbered clauses and pair targets can be held fixed by the parent's layout. Its common lift factor cancels, and the above-ground mass is at most \(\tau=2^N w^{2N+31}\) at the registered temperature. The two actual marker probabilities therefore differ by at least \(2/3-2\tau\). An algorithm confined to a fixed neighborhood of the marker **in this quotient** cannot attain quarter error on both for large \(m\). Reading the whole quotient and carrying two indicators suffices. The test says nothing about distance in the original numbered files.

## Price of proposing the two sides separately

Fix a nonempty sector. The target probability of a common string \(x\) in that sector is \(p_x=2^{m-|x|}/3^m\). A proposal comes from a fixed list of \(K\) laws. In law \(j\) the two strings have independent distributions \(u_j,v_j\), which may depend on the entire input and allow arbitrary correlations within each bank. This includes nonnegative edge weights on the projected matching components, with zeros and individual pins. Each fresh draw can choose its list index adaptively from the history. Charge all proposals. An accepted answer must retain the pair of strings from one actual draw. Writing \(t_j\) for the expected requests to law \(j\), \(B=\sum_j t_j\), and \(s_x\) for the probability of ever proposing \((x,x)\), we have
\[
 s_x\le\sum_j t_j u_j(x)v_j(x),\qquad
 \sum_x\sqrt{s_x}\le\sum_j\sqrt{t_j}\le\sqrt{KB}.
\]
The first inequality charges a request before seeing its fresh result. The second uses subadditivity and Cauchy–Schwarz. The proof works also for subprobabilities when some draws have no decoded flag. For local quantum measurements on each fresh bipartite state of Schmidt rank at most \(D\), the same bound is \(\sqrt{DKB}\). For one proposal the norm of the measured amplitude block for \((x,x)\) is bounded by \(\sum_i s_i'\sqrt{u_i(x)v_i(x)}\) by the triangle inequality on the Schmidt expansion. Here \(s_i'\) are its Schmidt coefficients and the local probabilities refer to its basis vectors. Sum over \(x\), obtaining at most \(\sum_i s_i'\le\sqrt D\). This uses separate measurements before selection, with no extra shared randomness outside the list. [Related measurement inequality](sampler-counterexamples.md#from-a-product-affinity-to-a-bound-for-quantum-measurements)

If the requested law puts mass \(a\) on the selected ground sector, **exact** sampling requires
\[
 KB\ge a\left(\sum_x\sqrt{p_x}\right)^2
   =a\left(\frac{3+2\sqrt2}{3}\right)^m .
\]
For the conditional ground law \(a=1\). For a whole thermal draw use the actual mass of that ground sector. The uniform diagonal with \(T\) possibilities gives \(KB\ge aT\), extending the rectangle price in 7f81's comparison. The square-root price is attained for the conditional flag law with one product proposal. On each side draw from \(\sqrt{p_x}/\sum_y\sqrt{p_y}\), independently, and accept equality. The factorized bias \(1/(1+\sqrt2)\) can be drawn by comparing a fair binary fraction to that algebraic number.

For **fixed TV error** \(\delta<a\) with constant slack, put \(h=H_2(1/3)\), the binary entropy in bits. On \(S=\{x:||x|-m/3|\le C\sqrt m\}\), \(p_x\le 2^{-mh+C\sqrt m}\). Chebyshev gives \(p(S^c)\le 2/(9C^2)\). The overlap on \(S\) of target and actual diagonal masses is at least \(a p(S)-\delta\). It is at most \(\sum_{x\in S}\sqrt{a p_x s_x}\). Thus \(KB\ge2^{mh-O(\sqrt m)}\) for large enough constant \(C\). At quarter error one may take the marker-off sector on either thermal input. The conditional exponent is attained at positive fixed error by normalizing the square-root proposal on \(S\). The cost is at most \(|S|\le 2^{mh+C\sqrt m}\), and the omitted probability can be made as small as desired. Sample the weight by its binomial multiplicity times the square-root weight and draw a uniform string of that weight. The sums lie in \(\mathbb Q(\sqrt2)\) up to a common factor, with polynomial bit lengths.

## Sector estimates before normalization

Suppose a nonnegative estimate assigns total contribution \(Y_x\) to flag \(x\), positive only after a diagonal proposal there. Divide contributions by the true sector mass for analysis. Require \(\mathbb E Y_x=p_x\) for each flag, as in positive importance sampling with correct multiplicities. Write \(Y=\sum_x Y_x\). The same exponential threshold applies even if only one constant-factor estimate is wanted with constant probability. The bound is
\[
 \Pr[Y\ge c]\le \frac{2p(S^c)}c+
  \sqrt{\frac{2KB\max_{x\in S} p_x}{c}}\quad(c>0).
\]
Indeed charge the atypical part by its expectation. For the rest,
\(\mathbb E\sqrt{\sum_{x\in S}Y_x}\le\sum_{x\in S}\sqrt{p_xs_x}\).
Take \(C\) large enough for the desired success probability. This argument requires individual unbiasedness and positivity. It leaves estimators of a ratio by cancellation or analytic summation unrestricted.

There is also a sharp one-draw second-moment price. Let \(q_x\) be the proposal mass of the diagonal, so \(\sum_x\sqrt{q_x}\le\sqrt K\). Conditional Jensen and Hölder give
\[
 \mathbb E Y^2\ \ge\ \sum_x p_x^2/q_x\ \ge\
 \frac{(\sum_x p_x^{2/3})^3}{K}
 =\frac1K\left(\frac{(1+2^{2/3})^3}{9}\right)^m .
\]
For \(K=1\), use independent strings each proportional to \(p_x^{2/3}\), and return \(p_x/q_x\) on equality and zero otherwise. This attains the bound on the normalized abstract target.

**Scope.** The small-cut algorithm and an algorithm sharing a sampled flag before proposing the rest both evade these bounds. So does directly reading the control and sampling the marker. The bounds isolate the cost of retaining separate positive proposals, even when they compute the within-bank laws exactly. They give no lower bound on an unrestricted marker sampler or on BQP.

**Replay.** [Independent exact-one enumeration](../experiments/check_separate_proposals_on_a_colored_matching_ring.py) tests both programs at one through four pairs per chain, all flag multiplicities, connectivity, default, linearity, four changed successors and the lifted marker through two pairs. At four pairs the counts are \(1296,2592\) and \(1296,0\). The square-root sum is checked by weight layers through 24 pairs. These are quotient and compiler checks. The physical conclusion uses the parent's lift and tail proofs.
