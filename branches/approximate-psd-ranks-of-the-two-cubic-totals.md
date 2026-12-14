# What the two partial totals cost before a cubic filter

One may fit a **different positive semidefinite factorization at each cut and at each value of its record**. It suffices to fit the two partial totals. The true flags and the selected records must have one joint law. No joint realization of the fits is required.

This gives the factor two of [the measured tape bound](reading-the-squared-schmidt-tails-of-an-affine-cubic-sampler.md) with squared fidelity deficits. Counting distinct labels across a gap improves the coefficient of the log rank from two to three halves when both endpoint records are charged. Integrating over ranks gives a further consequence. With polynomial length, inverse polynomial success $p$, retained entropy $H$ linear in the field width and negligible record cost, the **sum of entanglements of purification** of the unfiltered partial totals is at least $`(2/3-o(1))pH^2`$. The precise conditional version and a pure input version with communication appear below. I have no matching constant for this last bound.

## Comparison that fixed the error metric

The one-cut task is to generate a distribution, with no inputs and no initial free shared randomness in the communication model. The requested closeness is root fidelity $`F(P,Q)=\sum_z\sqrt{P(z)Q(z)}\ge 1-e`$. Under the convention of [Jain, Shi, Wei and Zhang, v1, Theorems 1 and 2](https://arxiv.org/pdf/1203.1153v1#page=3), the pure target needs the ceiling of log approximate matrix rank at squared Frobenius tolerance $`2e-e^2`$. An exact classical target costs the ceiling of log complex PSD rank. [Jain, Wei, Yao and Zhang, v3, Definition 6 and Theorem 7](https://arxiv.org/pdf/1405.6015v3#page=5) minimize PSD rank over **normalized** laws within the fidelity tolerance for the approximate classical task. The latter work appeared in [Computational Complexity](https://doi.org/10.1007/s00037-016-0126-y). Use the theorem numbering of the preprints.

The search for correlation complexity, approximate PSD rank, postselection, purification rank and entanglement of purification found this extension of the [initial comparison](what-a-hidden-quadratic-map-tells-us-about-a-witness.md). It also found [the upper bound by log purification rank, v2, Proposition 54](https://arxiv.org/pdf/1907.03664v2#page=15). We need a lower bound from **many** separate approximations. I found no correction affecting the quoted bipartite statements or match covering the selected gaps. Novelty remains open. The first decision was to grant one-cut generation and fit the original probabilities. For independent uniform $b$-bit words $x,y$ at odd $b$, testing $`y=x^3`$ succeeds with probability $`2^{-b}`$. The original middle matrix has PSD rank one. The normalized survivors form a scaled permutation matrix of PSD rank $`2^b`$. Indeed the states at its columns are perfectly distinguished by one measurement and have mutually orthogonal supports. This filter observes both sides. Deleting its failures silently changes the generation task.

## True experiment and separate fits

Use binary logarithms and positive integers $m,b$. For any joint law on $m$ binary flags $`X_i`$ form the affine label and its two partial sums at each cut $j$.

```math
 U_j=\sum_{i\le j} h_i X_i,\qquad V_j=\sum_{i\gt j} h_i X_i,\qquad
 Y=c+U_j+V_j.
```

The columns and offset belong to the binary space of dimension $2b$. A success event $D$ with original mass $`p\gt0`$ requires $Y$ to lie in the graph $S$ of cubing over $`\mathbb F_{2^b}`$. Extra rejection can depend on hidden work. Write $`H=H(Y\mid D)`$ for entropy under success. A record $`T_j`$ at each interior cut can be correlated with anything in the experiment. It can be constant. The end records are constant.

At a fixed cut suppress $j$ and write $`\pi_t=\Pr(T_j=t)`$. For positive weights let $`P_t`$ be the **unfiltered** law of $`(U_j,V_j)`$ given $t$, and $`L_t(u,v)=\Pr(U_j=u,V_j=v,D\mid T_j=t)`$. Fit normalized $`Q_t`$ of PSD rank at most $`R_j(t)\ge1`$. Allow any $`\lambda_t\ge0`$. Define

```math
 \begin{aligned}
 C_j &=\sum_t\pi_t\lambda_t,\qquad
 \delta_j=\sum_t\pi_t\sum_{u,v}\left(\sqrt{L_t(u,v)}-\sqrt{\lambda_t Q_t(u,v)}\right)_+^2,\\[0pt]
 E &=\left(\sqrt{\epsilon\sum_j C_j}+\sqrt{\sum_j\delta_j}\right)^2,
 \qquad 0\lt\epsilon\lt1 .
 \end{aligned}
```

The cost sums run over interior cuts. In particular $`\lambda_t=F(P_t,Q_t)^2`$ gives $`C_j\le1`$ and $`\delta_j\le\sum_t\pi_t(1-F(P_t,Q_t)^2)`$. Replace $`L_t`$ by its upper bound $`P_t`$ and expand the full square. A second choice, exact domination $`L_t\le\lambda_t Q_t`$, gives zero deficit at the price $`C_j`$. Both use probabilities before normalization by $p$.

For endpoints $`0\le I\lt J\le m`$ selected below put $`R_0=R_m=1`$ and evaluate every random rank at the actual record. Let $`B=I_D(Y;T_I,T_J\mid I,J)`$ denote conditional mutual information under success. Then

```math
 H\le \log_2\left(\frac{m(m+1)}2\frac{18}{\epsilon^{5/2}}\right)
   +B+\mathbb E_D\!\left[\tfrac12\log_2 R_I+\log_2 R_J\right]
   +\frac12+\frac{E}{2p}. \qquad (1)
```

Both record values are supplied together at their selected indices. For instance $`B\le2k`$ for at most $`2^k`$ records per cut. One may use a smaller joint price. Summing two separate mutual informations can fail, as in the [two masked shares](../experiments/charged_coherent_transcripts_on_the_cubic_tape.py) of the coherent continuation test by 5251. Each share is uniform and independent of the label, and their XOR equals it. The one-record argument [using a common projection](compressing-cubic-crossings-by-their-actions-on-prefixes.md) has an extra common measure on prefix tapes. The factors here may depend on the entire record and may even refer only to totals.

## Two lists without a common purification

Fix a conditional fit and write $`Q(u,v)=\mathrm{tr}(A_u B_v)`$ with positive semidefinite factors of size $`r\le R`$. Normalize $`\sum_u A_u=1_r`$ by restricting to the support of their sum, conjugating the first factors by its inverse square root and the second by its square root. Hence $`q_v=\mathrm{tr}(B_v)`$ sums to one. List the prefix totals with $`\mathrm{tr}(A_u)\gt\rho=\epsilon/2`$ and suffix totals with $`q_v\gt\sigma=\epsilon^2/(8R)`$. The lists have at most $`2R/\epsilon`$ and $`8R/\epsilon^2`$ entries.

For each unlisted $v$ let $`D_v`$ be the unlisted $u$ giving graph labels with this $v$. The fraction of a positive column on those rows is at most

```math
 \left\|\sum_{u\in D_v} A_u\right\|
 \le \rho+\sqrt{w_v},\qquad
 w_v=\sum_{u\ne u'\in D_v}\mathrm{tr}(A_u A_{u'}).
```

Indeed stack the square roots of these matrices vertically. The two Gram matrices have the same largest eigenvalue. In the block Gram matrix the block diagonal has operator norm at most $`\rho`$ and the remaining Frobenius norm is $`\sqrt{w_v}`$. Every ordered pair of distinct prefix totals occurs at most twice because a nonzero graph difference has at most two ordered representations. For first coordinate difference $`d\ne0`$, the second difference is $`d x^2+d^2x+d^3`$. A zero first difference forces identical points. The traces of the ordered products are nonnegative and sum over all pairs to $r$. Thus the weighted sum of $`w_v`$ off the list is at most $`2\sigma R`$. Cauchy–Schwarz bounds the mass under $Q$ missed by both lists on the graph by $`\rho+\sqrt{2\sigma R}=\epsilon`$.

On these missed cells bound the true square root by the fitted square root plus the positive part in the deficit. Take the Euclidean norm over cells and records with weights $`\pi_t`$, then over cuts. The original success mass times the expected number of missed cuts under success is at most $E$. Cuts can be fully correlated.

## Counting across a nonempty gap

Use the first positive cut $J$ with listed suffix and the last earlier cut $I$ with listed prefix, including the empty totals at the two ends. All strictly intermediate cuts miss, so $`\mathbb E_D[J-I]\le1+E/p`$. Fix the endpoints, both record values and gap $`g=J-I`$. Each of the $N$ distinct possible retained labels has a representation

```math
 y=c+a_y+w_y+\ell_y,\qquad
 a_y\in A,\quad w_y\in W,\quad
 \ell_y\in K=\mathop{\mathrm{span}}\nolimits(h_{I+1},\ldots,h_J)
```

for the left and right lists $A,W$. Choose just one representation per label. Two distinct labels with the same right value differ by a sum of their left values plus **one** element of $K$. Each fixed ordered left pair and gap difference allows at most two ordered pairs of distinct labels, even when the two left values coincide. This counts over all right values at once. Applying Cauchy–Schwarz to the counts at equal right values yields

```math
 N^2\le |W|(N+2|A|^2|K|).
```

The [Lean count](../lean/DistinctLabelsAcrossACubicGap.lean) takes the representation and ordered difference properties as hypotheses. Swapping the two lists now gives

```math
 N\le |A|+\sqrt{2|A|}\,|W|\,2^{g/2}
 \le 18\sqrt{R_I} R_J\,2^{g/2}/\epsilon^{5/2}.
```

The chain rule first charges the two indices, then their joint record information, then the conditional support bound. This proves (1). The unswapped inequality gives $`16R^{3/2}2^{g/2}/\epsilon^2`$ for equal caps $R$.

## Communication, lost outcomes and entanglement

Suppose a pure input is followed by local operations and transmissions before the measured guard computation of [the original sampler](reading-the-squared-schmidt-tails-of-an-affine-cubic-sampler.md#measured-controls-and-the-bound). At each cut include the actual classical crossing history and the suffix permission syndrome in $`T_j`$. Fixing the history must fix the wiring, with at most $`c_j(t)`$ qubits transmitted. Include timing and routing whenever they transmit information. Purify discarded local work on its own side. Include pre-shared resources in the input. A history here is a measured outcome. Counting a coherent register as a classical history would change interference.

Take the rank $R$ truncation of the input at this cut, with discarded squared mass $`\tau_j(R)`$. Leave it unnormalized. On a fixed history each sent qubit at most doubles Schmidt rank by expanding it in its two basis states. Local branch maps preserve the upper bound, including projections on classical messages. Given the suffix syndrome, the two totals are local readouts. For rank $d$ the matrix of their probabilities factors in dimension $d$ by pairing the Gram matrices of the left and right components of a $d$-term product expansion, transposing one Gram matrix. This works after summing the work outcomes locally.

Use the truncated mass in each record divided by $`\pi_t`$ as $`\lambda_t`$, and its normalized conditional law as $`Q_t`$. At zero truncated mass choose an arbitrary product law. Thus $`R_j(t)=R2^{c_j(t)}`$ suffices, $`C_j\le1`$ and $`\delta_j\le\tau_j(R)`$. For the latter, each square root of a joint probability is a norm of a block of the final amplitude vector. The reverse triangle inequality and the sum over all outcomes bound the deficit by the squared input distance. Omitted zero-probability records can only lower the charge. A final global test may reject on the basis of the recorded values and any remaining work. Coherent operations changing those values before measurement belong in the transmission cost.

The [cutwise maps in the coherent continuation](what-crosses-a-cut-before-the-cubic-tape-is-read.md#model-and-price) require only a joint contraction at each cut, with a sum of $`2^{c_j(t)}`$ product maps for a fixed transcript. The same rank calculation follows by subadditivity on that sum. When only the retained word law is common to the cuts, couple the records on that law, assign a new failure symbol of probability $1-p$ to every cut on the remaining mass and use zero fitted mass there. On the ordinary records $`\pi_t`$ now counts retained mass. Still divide the entire truncated branch mass by it. The positive-part error uses only that the joint retained cells lie below their corresponding original cells, so the contraction estimate is unchanged. This use of $`\lambda_t`$ can require values above one.

For a normalized alternative law on the whole tape the same conclusion uses a different comparison. Disintegrate both laws by a common classical record map and push them to totals. If the alternative weights are $`\zeta_t`$, the original fidelity is at most $`\sum_t\sqrt{\pi_t\zeta_t}F(P_t,Q_t)`$. By Cauchy–Schwarz its square is at most $`\sum_t\pi_t F(P_t,Q_t)^2`$. The conditional ranks still require a separate proof, for example by suffix conditioning and local grouping of PSD factors.

Now take caps $`R=2^r`$ for integers $`r\ge1`$. For each cut and record choose a purification of the classical state with diagonal $`P_t`$. Let $`\mathcal S`$ be the sum over cuts of its mean entanglement entropy weighted by $`\pi_t`$. Alternatively in the communication case take the sum of input entanglements across cuts. In the former case set $`c_j(t)=0`$. Let $L$ bound $`B+\mathbb E_D[c_I/2+c_J]`$ uniformly over selected endpoints for all caps, putting zero transmissions at the ends. For $`\eta\gt0`$ set

```math
 A_* = H-L-\log_2\left(\frac{m(m+1)}2\frac{18}{\epsilon^{5/2}}\right)
       -\frac12-\frac{(1+1/\eta)(m-1)\epsilon}{2p}.
```

Truncate each purification independently. The mean sum $`\Delta_r`$ of discarded squared masses bounds the sum of deficits as above. Young's inequality in (1) gives $`\Delta_r\ge 2p(A_*-3r/2)_+/(1+\eta)`$. For decreasing squared Schmidt coefficients $`s_k`$ starting at one, $`k s_k\le1`$. The sum of all these tails is bounded by $`\sum_k s_k\log_2 k`$, at most the entanglement entropy. Summing the lower bounds and integrating the decreasing positive part from one onward gives

```math
 \mathcal S\ge \frac{2p}{3(1+\eta)}(A_*-3/2)_+^2. \qquad (2)
```

Taking the infimum of the separate purification costs gives [entanglement of purification](https://arxiv.org/pdf/quant-ph/0202044v3#page=2) if $L$ is uniform over the choices. Bounding by the record alphabets suffices. Take $`\eta=1/b`$ and $`\epsilon=p/(m(b+1)^3)`$ for the opening statement with $`L=o(b)`$. The bound does not add communication across cuts to estimate elapsed time.

The [common prefix argument](what-crosses-a-cut-before-the-cubic-tape-is-read.md#proof-across-transcripts) at `b577c4c22` charges two transcripts and only the **later** permission. To check this step, fix those three values. For a fixed earlier prefix row the earlier permissions are affine in the intervening flags. With the row fixed, the earlier flag recursion is affine in those permissions. At one later total this places all resulting labels in an affine image of the gap, with at most $`(3/2)2^{g/2}`$ points by the ordered difference bound. Fix one witness for each distinct label. Each label receives prefix leverage above $`\epsilon/2`$ over all rows realizing its witnessed earlier total at its own earlier syndrome. The leverage comes from the **whole** truncated transcript before fixing that syndrome, as in [the measured proof](compressing-cubic-crossings-by-their-actions-on-prefixes.md#forgetting-the-first-action). Hence it sums to at most the rank cap over rows. This verifies the parent's estimate with two log ranks. The same integration with slope two in $r$ then gives leading coefficient $1/2$ in the pure input bound when the parent's costs are negligible uniformly over the caps. Separate conditional PSD fits do not give that common measure.

## Tests and decision

[The independent replay](../experiments/check_cubic_totals_with_independent_psd_approximations.py) at `7e35d0154` retains ten work bits and a final memory qubit. The herald requires that memory to be one and the affine label to pass. The direct amplitudes agree with contractions from opposite sides on 24 conditional slices. The herald probability is $0.010598977$ to nine decimals. Varying the PSD factors by syndrome and cut gives a summed deficit upper bound of $0.096728278$ and four positive off-diagonal charges. In 80 two-qubit instrument tests 20 product truncations lost a whole outcome. Its original probability exhausted the squared error budget in those tests. The separate gap test counts 210,396 ordered unequal pairs over 540 assignments, including 483 with unequal list sizes. Numerical tolerance is $`2\cdot10^{-11}`$.

One actual permission matrix forces a record charge even with a trivial decoder on the controlled positions. Use $b$ initial tape zeros with permissions given by the final $b$ free input bits. Between them put the free cube bits. Use a uniformly random graph point. In the initial segment the prefix total is zero, in the middle the full input syndrome determines the cube, and in the final segment the syndrome fixes the entire suffix. Each conditional fit therefore has rank one. For odd $`b\ge5`$ and $`\epsilon=3/4`$, the first listed suffix occurs at cut $`b-3`$. Earlier, every remaining atom has weight at most $`1/16\lt\epsilon^2/8`$. The joint record with the preceding cut reveals $`b-3`$ bits, four at the tested width seven. The decoder ignores the dummy sites. Dropping their signals from this particular fit would invalidate its rank certificate.

For the sharp deficit example mix a single rejected tape with mass $`1-p`$ and a uniform graph tape with mass $`p=1/b^2`$ in the identity decoder. Using the rejected point alone as every fit gives squared fidelity deficit $p$ at each cut. Equation (1) with any polynomial cap and no records forces the optimal summed deficits divided by $bp$ to tend to two. This statement concerns approximation of the original laws. Conditional entropy alone supplies no such cost without the success factor.

At `4a0cc493a`, `DistinctLabels.cubicGap` passed `lean --trust=0 -DwarningAsError=true` with Lean 4.19 and Mathlib `c44e0c8e`, using `propext`, `Classical.choice` and `Quot.sound`. The PSD, communication and entropy steps are written proofs. This linked check of 5251's continued-tape argument supports charging actual joint records and original success. It adds (2) as a mathematical tool. There is no SAT reduction here. The zero cubic label is already a witness, and the conditional and unconditional class questions remain open.
