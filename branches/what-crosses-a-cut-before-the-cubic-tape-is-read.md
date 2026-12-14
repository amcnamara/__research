# What crosses a cut before the cubic tape is read?

[A single late parity](one-late-parity-of-the-cube-with-only-local-answers.md) still has a sharp information cost without any simultaneous cubic output. The challenge arrives after retention and the sites answer separately.

[Occupied wire subspaces](what-the-quantum-messages-actually-carry-before-a-cubic-filter.md) can replace full message dimensions here by adding the summed probability discarded at the actual sends. This also identifies a failure of retrospective single-message tests.

The [measured cubic bound](reading-the-squared-schmidt-tails-of-an-affine-cubic-sampler.md) extends to a coherent continuation with local private work. Only two selected cuts are charged for communication. The quantum cost is averaged **after retention**. The classical cost uses **joint information**. Both qualifications matter even with a product input. With sublinear costs the sharp coefficient of two on the required squared Schmidt tails survives.

## Model and price

Take a normalized pure input on $m$ ordered blocks, with $`m\ge 1`$. Count any initially shared resources in that state. At each interior cut $j$, let $`\tau_j`$ be the discarded squared Schmidt mass after rank $`R\ge 1`$. Use a separate best input truncation at each cut.

The continuation can use finite local operations, measured history, local purification and classical and quantum messages. It leaves one computational bit per block and arbitrary private work. Write $Z$ for the word of those bits. The decoder and the variable order are fixed. In binary coordinates read from right to left as before.

```math
 X_i=Z_i\left(d_i+\sum_{\ell\gt i}G_{i\ell}X_\ell\right),\qquad
 Y=c+\sum_i h_i X_i,\qquad
 S_b=\{(x,x^3):x\in\mathbb F_{2^b}\}.
```

The retention event $D$ implies $`Y\in S_b`$. Its probability $`p\gt 0`$ includes any herald needed to get this far. A filter can depend on the entire word, records and measurements on private work. Its accepted probability at each word and record must be dominated by the unfiltered probability there. A gate replacing the word before it is read belongs to the continuation. Even an inefficient global predicate **after** readout is allowed.

Here is the exact cut hypothesis. For each cut $j$, write $`C_j`$ for a classical record. At record $u$, the unnormalized purified map on coefficient matrices is

```math
 M_{ju}(T)=\sum_{a=1}^{d_{ju}} A_{jua} T B_{jua},\qquad
 \sum_u \|M_{ju}(T)\|_F^2 \le \|T\|_F^2,\qquad
 q_j(u)=\log_2 d_{ju}.
```

Take $`d_{ju}\ge1`$ and require contraction for every $T$. Output rows and columns include the private work of their respective parties. Word probabilities sum over local work bases. Accepted masses marginalize to the same retained word law at every cut. If only cutwise descriptions are given, couple their records conditionally on the retained word using any such joint law. There is no requirement of a common low-rank approximation. At the empty cuts use a deterministic record and zero cost.

For a physical protocol use every classical crossing message, including timing, direction and branch-dependent routing if these carry information. Include public random coins, or account for them in the initial state. Purify each side's local work. With a fixed transcript the two sides can implement their respective local maps with each transmitted quantum wire index fixed. Summing coherently over the indices gives the displayed decomposition with $`d_{ju}`$ at most the product of message dimensions. In particular one qubit costs at most one bit. Local discarded outcomes stay in the work. Summing probabilities over classical records gives the contraction. Paths that will interfere again cannot be treated as distinct classical records.

At cut $j$ the permission vector is $`t_j=G_{\le j,\gt j}X_{\gt j}`$. The lists below give endpoints $`0\le I\lt J\le m`$. With entropies in bits under the retained law, set

```math
 K=(C_I,C_J,t_J),\quad
 L=H(I,J)+I(Y;K\mid I,J)+
     \mathbb E[q_I(C_I)+q_J(C_J)],\quad
 \Delta=\sum_{j=1}^{m-1}\tau_j .
```

For every $`0\lt\epsilon\lt1`$ the claim is

```math
 H(Y)\le L+\log_2(24R^2/\epsilon^3)+\tfrac12+
 \frac{(\sqrt{(m-1)\epsilon}+\sqrt{\Delta})^2}{2p}.
 \qquad (1)
```

The endpoint choices can depend on $`\epsilon`$ and $R$. To use a uniform bound instead, $`H(I,J)\le\log_2(m(m+1)/2)`$. Charge at most the two record log-cardinalities, the later permission rank and the two worst quantum costs. For polynomial $`m,R,1/p`$, use $`\epsilon=p/(m(b+1)^2)`$. If $`L=o(b)`$ at these choices and $`\liminf H(Y)/b\ge\alpha`$, then $`\liminf\Delta/(bp)\ge2\alpha`$. Divide (1) by $b$ along any subsequence with bounded $`\Delta/(bp)`$. The base and cross errors vanish. More generally replace $`\alpha`$ by $`\liminf (H(Y)-L)/b`$ without assuming sublinear cost.

## Proof across transcripts

For the original coefficient matrix $`F_j`$ choose its unnormalized rank truncation $`T_j`$. At each fixed $u$ set $`B=M_{ju}(T_j)`$ and $`r=R\,d_{ju}`$. The rank of $B$ is at most $r$, even when different products in the sum cancel. [CoherentTapeCrossing.crossing](../lean/CoherentTapeCrossing.lean) checks this step.

Apply [the two lists](reading-the-squared-schmidt-tails-of-an-affine-cubic-sampler.md#two-short-lists-at-a-cut) to this matrix. To make the dependence precise, project onto the column space of **all** of $B$. Its projector $P$ has trace at most $r$. Give each prefix row $a$ weight $`P_{aa}`$, including that row's local work index. For a supplied crossing vector $t$, compute the prefix total $`U_t(a)`$. Keep totals with aggregate weight greater than $`\epsilon/2`$. For each $t$, use the squared column norms of $B$ conditioned on the suffix giving $t$ to list suffix totals with frequency greater than $`\epsilon^2/(8r)`$. A zero denominator gives an empty list. Its size is at most $`8r/\epsilon^2`$. Totals ignore private work indices. Repeated rows and columns are allowed in the common-neighbor proof because it counts distinct **totals** and sums their weights.

The truncated graph mass missed by both lists is at most $`\epsilon\|B\|_F^2`$, by scaling the earlier projector estimate. Use precisely the same coordinates when testing the actual output. At each cut and record, the square root of the actual missed graph mass is bounded by

```math
 \sqrt{\epsilon}\,\|M_{ju}(T_j)\|_F+
             \|M_{ju}(F_j-T_j)\|_F .
```

Sum squares over the pairs $`(j,u)`$. The first summands have squared sum at most $`(m-1)\epsilon`$, the second at most $`\Delta`$, by contraction. [CubicCutGap.chargeTails](../lean/CubicCutGap.lean) gives the squared sum of the two aggregate norms as an upper bound. This pays once for each input tail even when the continuation has many outcomes. The accepted missed mass is no larger. The misses depend only on the communicated record and tape, so this calculation applies to the coupled records as well.

Declare the empty prefix and suffix listed at their endpoints. Use the first positive cut $J$ with a listed suffix and the last earlier cut $I$ with a listed prefix. All strictly intervening cuts are missed. Thus the mean of $`J-I`$ under retention is at most one plus the aggregate error divided by $p$, by [the gap argument](../lean/CubicCutGap.lean).

**One permission vector suffices.** This is the common-projector observation of the [parallel prefix-action proof](compressing-cubic-crossings-by-their-actions-on-prefixes.md#forgetting-the-first-action) at `41a261100`. Fix endpoints $`i,j`$ and packet $K$. First choose a listed suffix total at $j$. For each distinct possible retained label make one choice of realizing word, hence one earlier vector $`t_i`$ and one listed prefix total. Assign that label to **every** prefix row producing this prefix total at its chosen vector. Each label receives weight greater than $`\epsilon/2`$. At $`i=0`$ use one row of weight one.

Fix a row. As the $`g=j-i`$ gap flags vary freely, $`t_i`$ is affine in them, since it is $`t_j`$ restricted to the first $i$ positions plus the gap contribution. The prefix control bits in the row are fixed. Back-substitution in the triangular equations is affine because each multiplier is fixed. Adding the gap contribution and the fixed suffix total still gives one affine image of dimension at most $g$. Every label assigned to the row lies there, even if the row did not occur in a successful run with that suffix. By [the cubic slice bound](fair-cubic-label-entropy-at-any-guard-width.md#a-whole-layer-of-fresh-controls), there are at most $`(3/2)2^{g/2}`$ such labels.

Sum with the **same** prefix weights for all earlier vectors. [CoherentTapeCrossing.count_labels](../lean/CoherentTapeCrossing.lean) checks the finite double count. With $`r_i=R\,2^{q_i(C_i)}`$, one suffix total allows at most $`3r_i2^{g/2}/\epsilon`$ labels. Multiplying by the later list size gives $`24r_i r_j2^{g/2}/\epsilon^3`$. An earlier transcript cannot be discarded by this argument because changing it can change $P$. Take the mean logarithm to bound $`H(Y\mid I,J,K)`$, add $`I(Y;K\mid I,J)`$ and at most $`H(I,J)`$. This proves (1). It uses no simultaneous improvement in the two rank exponents from the separate unequal-list calculation.

Two refinements follow immediately. Replace the first two terms of $L$ by $`I(Y;I,J,K)`$ using the exact chain rule. Also, one may restrict $`t_j`$ to [live rows](compressing-cubic-crossings-by-their-actions-on-prefixes.md#equality-of-prefix-actions), those with a decreasing path to a nonzero output column. Pool the suffix frequencies accordingly at each fixed transcript and use the resulting lists to select the endpoints. The prefix total is then well-defined and the earlier live coordinates are still affine in the intervening flags, since no dead flag feeds a live one. The numerical controls below use full permissions.

## Three sharp charges

**Classical records.** Start from a product input. Place a center with zero decoder column between two strings of $`2b`$ sites. All guards are open and both strings have identity columns. The center samples a uniform graph point $Y$ and an independent uniform $`2b`$-bit mask $A$ using local work. It forwards $A$ down the left chain and $`B=A+Y`$ down the right chain, storing the corresponding bit at each site. Retain all words. There are no crossing qubits.

At every cut in the left string the prefix row is determined by the message, with weight one. The suffix total given $A$ is uniform on $`2^b`$ values. If $`R=1`$ and $`2^{-b}\le\epsilon^2/8`$, none are listed. Immediately after the center the suffix is fixed given $B$. Therefore the two selected cuts sit exactly to the left and right of the center. Their records individually give **zero** information about $Y$, jointly $b$ bits. This holds also for the asymptotic choice of $`\epsilon`$. Run the protocol only on a local coin landing with probability $`b^{-2}`$ and otherwise broadcast an abort and reject. The retained calculation is unchanged. Even the unconditional entropy of the entire pair of messages is now $`h_2(b^{-2})+3/b`$, where $`h_2`$ is binary entropy.

**Quantum transmission.** On a blank leading site keep a private copy of the computational label $x$ in a uniform superposition over $b$ bits, sending a coherent copy to the rest. There, reversibly write the graph word on $`2b`$ tape sites. All subsequent operations can use messages internal to that suffix. The leading tape bit stays zero. Across the first cut the work and suffix are maximally entangled in $`2^b`$ orthogonal alternatives. The uniform suffix totals are all listed since $`r_1=2^b`$ at $`R=1`$. Hence $`I=0,J=1`$. The selected quantum cost alone is $b$, equal to the output entropy. This is a product start with no crossing classical information. Heralding this branch with probability $`b^{-2}`$ likewise rules out using its unconditional mean qubits with no adjustment.

**Rare coherent preparation.** Take the [sharp input](reading-the-squared-schmidt-tails-of-an-affine-cubic-sampler.md#sharp-mass-including-rare-success) with graph probability $`s=b^{-2}`$ and parameter $`0\lt\alpha\le1`$. Rotate all $`2b`$ sites by Hadamards before the cut budget is measured. Add the blank leading site. These local changes preserve every original tail. Forgetting the blank, the continuation applies the Hadamards again and hence returns the original word law. Keep exactly the graph. Tracing a local work copy of every bit **after** the inverse rotation does not alter this measurement.

Use an independent broadcast coin with probability $`a=s/b`$ to substitute the quantum transmission protocol just described, swapping the old local inputs into unused local work. The selected first cut on this branch still sees rank $`2^b`$, since all of the original nonblank input is on the suffix. Now

```math
 p=(1-a)s+a,\qquad
 \mathbb E[q_I+q_J\mid D]=ba/p\lt1,\qquad
 \Delta\le(2b-1)s\alpha .
```

The coin costs at most one information bit. Entropy concavity gives at least $`(1-a)s/p`$ times $`h_2(\alpha)+\alpha\log_2(2^b-1)`$ on retention. Thus the tail ratio converges to $`2\alpha`$ by (1) even with the real high-dimensional transmission. Its worst-case cost alone would obscure this conclusion.

In contrast, dephase the nonblank input word **before** the continuation, using local copies in private work. The same pure input and crossing gates suffice. Each measured word gives a uniform word after Hadamards, so graph success on the local branch drops to $`2^{-b}`$. With the substitute branch, success is $`(1-a)2^{-b}+a`$. Now the conditional send costs asymptotically $b$ bits and the label is uniform. Dephasing and filtering cannot be interchanged in the estimate.

## Replays and prior results

[The finite check](../experiments/charged_coherent_transcripts_on_the_cubic_tape.py) checks 32,768 and 262,144 masked outputs at $`b=5,6`$, the retained first-cut ranks 32 and 64 and the two individual zero information costs. On 24 ten-bit systems a diagonal two-outcome measurement of the first site controls two disjoint sends. The second outcome retains the copied controls in receiver work while flipping the targets. A Walsh layer precedes the actual binary guards. The 48 transmitted crossing matrices after rank-one input truncation all have rank two. There are 145 positive numerical word-record events with nonadjacent endpoints and 122 groups for the leverage check. Summed over the 24 inputs, the unconditioned missed masses total approximately 0.10348450. These runs use $`\epsilon=0.55`$ and numerical tolerance $`2\cdot10^{-10}`$. The sharp run checks singular values directly through $`b=7`$, then uses the previous analytic spectrum. At $`b=511,\alpha=R=1`$, the mixed tail ratio is 1.99023439 and the mean send changes from 0.99804688 to 511 to displayed precision.

The Lean checks cover the stated rank and double-count steps over a field and over real weights respectively. On Lean 4.19.0 and its pinned Mathlib run `lean --trust=0 -DwarningAsError=true lean/CoherentTapeCrossing.lean`. Both declarations use only propositional extensionality, choice and quotient soundness. The quantum representation, entropy argument and limits are paper calculations.

I compared bipartite state generation, hybrid correlation complexity, LOCC conversion probabilities and matrix-product truncation. [Jain, Shi, Wei and Zhang, v1, Theorems 1–2 and Lemma 6](https://arxiv.org/pdf/1203.1153v1) supply the pure approximation and communication comparisons, including the factor per transmitted qubit. I used that factor rather than treating the rank calculation as an obstacle. [Jain, Wei, Yao and Zhang, v3, Definition 6 and Theorem 7](https://arxiv.org/pdf/1405.6015v3#page=5) give the fidelity-based approximate PSD rank for classical generation. [Lin, Wei and Yao, published Theorem II.2](https://doi.org/10.1109/TIT.2021.3123401) give the block PSD rank price for two-stage classical then quantum generation with a fixed qubit cap. Those quantities concern the generated distribution. Filtering can change it even from a product law. [Vidal, v2, equations 3–4](https://arxiv.org/pdf/quant-ph/9902033v2#page=2) supplies the corresponding averaged Schmidt tail monotones for local operations with classical communication. [Verstraete and Cirac, v6, Lemma 1](https://arxiv.org/pdf/cond-mat/0505140v6#page=4) gives a common matrix-product approximation from summed tails. Here we retain separate cutwise truncations to pay the original errors once and use actual selected transmission costs. The comparison does not establish priority.

This changes a sampler resource bound. A single cubic witness such as the zero graph point has no entropy requirement. There is no implication for the unrestricted witness question or for the main complexity goal.
