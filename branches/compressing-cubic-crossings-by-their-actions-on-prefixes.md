# One crossing record for measured cubic labels

Consider the [measured tape](reading-the-squared-schmidt-tails-of-an-affine-cubic-sampler.md) of `ca44a2d89`. The earlier of the two crossing records can be dropped **even if every guard is observable**. The later record needs only its action on prefix totals. The cost of the gap remains half a bit per flag. This is a support and entropy bound on the actual filtered law. Preparing a successful state for a hard decision problem remains a separate task.

## Statement

Measure the $m$ qubits of a normalized pure state in the computational basis to get $Z$, and compute binary flags in descending order. For binary columns $`h_i`$ of length $`2b`$ and the same length offset $c$, put

```math
 X_i=Z_i\left(d_i+\sum_{k\gt i}G_{ik} X_k\right),\qquad
 Y=c+\sum_i h_i X_i,\qquad
 S_b=\{(x,x^3):x\in\mathbb F_{2^b}\}.
```

Use a strictly upper triangular matrix $G$. An arbitrary filter on the tape accepts with probability $`p\gt0`$, only on $`Y\in S_b`$. Probabilities in the spectral calculations are before filtering. All entropies and mutual informations below use the retained law, with base-two logarithms.

At cut $j$ the crossing vector $`t_j=G_{\le j,\gt j}X_{\gt j}`$ depends only on the suffix controls. Its **action** $`C_j`$ is the function sending every hypothetical prefix control string to the resulting prefix decoder sum. Let $W$ be the largest number of such functions at any cut, allowing every suffix control string. For integer $`R\ge1`$ let $`\tau_j`$ be the squared Schmidt tail beyond $R$ across cut $j$ of the original tape. For $`0\lt\epsilon\lt1`$ set

```math
 \Delta=\sum_{j=1}^{m-1}\tau_j,\qquad
 E=(\sqrt{(m-1)\epsilon}+\sqrt{\Delta})^2 .
```

For the retained tape, the two random cuts $`I\lt J`$ are chosen below. Then

```math
 \begin{aligned}
 H(Y)
 &\le I(Y\,;\,I,J,C_J)
   +\log_2\!\left(\frac{24R^2}{\epsilon^3}\right)
   +\frac12+\frac{E}{2p}\\[0pt]
 &\le\log_2\!\left(\frac{m(m+1)}2 W\,\frac{24R^2}{\epsilon^3}\right)
   +\frac12+\frac{E}{2p}.
 \end{aligned}
```

The earlier bound has $`2^{2k}`$ in place of $W$ when the crossing matrices have rank at most $k$. Always $`W\le2^k`$. The same leading tail coefficient in [the sharp example](reading-the-squared-schmidt-tails-of-an-affine-cubic-sampler.md#sharp-mass-including-rare-success) remains necessary, since there $W=1$. In particular with polynomial $`m,R,1/p`$, entropy $`\alpha b+o(b)`$ and $`\log_2 W\le\beta b+o(b)`$, we obtain $`\liminf\Delta/(bp)\ge 2(\alpha-\beta)`$ by the same choice $`\epsilon=p/(m(b+1)^2)`$ and subsequence argument as in the parent.

## Equality of prefix actions

For deterministic one-way communication, the sender can index distinct response rows. Conversely two rows with different responses somewhere require different messages. See [Mande and Sanyal, ECCC TR21-065 revision 1, Section 2.5, proof of Claim 2.14](https://eccc.weizmann.ac.il/report/2021/065/revision/1/download/#page=10) and the [later STACS 2022 paper with Sherif](https://doi.org/10.4230/LIPIcs.STACS.2022.49). Only the elementary total-function criterion is needed, also valid for vector answers. The [ordered decision diagram comparison](gate-budgets-for-recoding-ordered-grid-decisions.md) uses matrices across similar cuts. Here the receiver returns a sum. We require equality on **all** prefixes, including controls of zero probability.

The [bipartite preparation comparison](https://arxiv.org/pdf/1203.1153v1#page=3) of Jain, Shi, Wei and Zhang, Theorems 1 and 2, concerns approximate pure-state generation by singular tails and exact classical correlations by positive semidefinite rank. The calculation here takes the amplitude matrices at all cuts as given. One-cut preparation costs alone never fix which gap gets selected by a filter. The common earlier measure below is on *prefix tapes*, which is stronger information than separate factorizations on the two totals for each possible crossing. We make no priority claim for row equivalence, pruning or one-cut approximations.

Draw an arrow from $k$ to $i$ for $`G_{ik}=1`$. Call a site live if it has a decreasing path, possibly of length zero, to a nonzero decoder column. At cut $j$ the exact name of the action is the restriction of $`t_j`$ to live rows. Dead flags never enter any live equation and have no output column. Conversely, suppose two vectors differ at a live position $`k\le j`$. Choose a path from $k$ to a nonzero column. In the difference of the two prefix sums as multilinear polynomials of the prefix controls, the monomial on exactly the vertices of this path has that nonzero column as coefficient. Indeed every monomial is produced by following a decreasing chain, and its set determines the unique ordering, start, end and all intervening edges. The initial difference at $k$ is one. A nonzero multilinear polynomial cannot vanish on the whole Boolean cube. This also explains why deleting all rows with zero decoder column without testing indirect reachability is wrong.

A forward pass in increasing site order marks the live set. To enumerate reachable names, start at the empty name at cut $m$. At a live site $j$, the name and $`Z_j`$ determine $`X_j`$. Drop row $j$ and add the projected column $j$ times $`X_j`$. At a dead site dropping the row suffices. Equal resulting names are merged. Both values of the next control are available on the full cube, proving exactness by induction. A threshold test for $`W\le D`$ can stop as soon as $`D+1`$ distinct names appear in a layer. It takes polynomial time in $`m,b,D`$ on either answer. Computing one name or testing equality does not require that enumeration. The width may be exponential. This gives no polynomial algorithm for extracting singular spaces from an arbitrary quantum circuit.

## Pooling suffix weights

At an interior cut write $`a,s`$ for the prefix and suffix controls and $`U_C(a),V(s)`$ for the two sums at action $C$. Thus $`Y=c+U_C(a)+V(s)`$. Take the same unnormalized rank truncation $T$ of the amplitude matrix as in [the two-list calculation](reading-the-squared-schmidt-tails-of-an-affine-cubic-sampler.md#two-short-lists-at-a-cut). Let $P$ be its column space projector and put

```math
 \ell(a)=P_{aa},\qquad \mu_s=\sum_a |T_{as}|^2,\qquad
 q_C(v)=\frac{\sum_{s:C_j(s)=C,\ V(s)=v}\mu_s}
                   {\sum_{s:C_j(s)=C}\mu_s}.
```

Use zero at zero denominator. List a left total $u$ if $`\sum_{a:U_C(a)=u}\ell(a)\gt\rho=\epsilon/2`$. List a right total $v$ if $`q_C(v)\gt\sigma=\epsilon^2/(8R)`$. These lists have sizes at most $`R/\rho`$ and $`1/\sigma`$. Recompute the entire denominator and numerator over the class. Taking the union of old right lists need not respect the size budget.

Within each class the prefix partition is common, so the parent projector proof applies. Briefly, among unlisted left blocks that complete a fixed unlisted $v$ to a graph point, the block diagonal of the restricted $P$ has norm at most $`\rho`$. For any two **distinct** left totals, at most two values of $v$ can complete both, since the cubic graph has at most two ordered representations of each nonzero difference. Thus the conditional average over unlisted $v$ of the squared off-diagonal Frobenius norm, with the unrenormalized weights $`q_C(v)`$, is at most $`2\sigma\lVert P\rVert_F^2\le2\sigma R`$. The squared fraction of a truncated column on the selected rows is bounded by the norm of this restriction. Cauchy–Schwarz bounds the missed graph fraction in the class by $`\rho+\sqrt{2\sigma R}=\epsilon`$. Multiply by the truncated class mass before summing. No factor of $W$ occurs.

Restoring the original amplitudes costs at most $`(\sqrt{\epsilon}+\sqrt{\tau_j})^2`$ in missed graph mass at cut $j$. Use a listed zero left total at cut zero with unit leverage on the empty string, and a listed zero right total at cut $m$. Take $J$ to be the first positive cut with listed right total, and $I$ the last preceding cut with listed left total. Each strictly intervening cut is missed. Cauchy–Schwarz on the sum of cut errors gives $`\mathbb E[J-I]\le1+E/p`$ in the retained law. Conditioning the singular spaces themselves on the filter would not justify this step.

## Forgetting the first action

Fix values $`i,j,C`$ of $`I,J,C_J`$, and fix a listed right total $v$ at cut $j$. Write $`g=j-i`$. Choose **one** retained tape per distinct possible output $y$ with this record. Record its actual gap flags $`x_y\in\mathbb F_2^g`$, earlier action $`D_y`$ and earlier left total $`u_y`$ for the argument only. The set

```math
 A_y=\{a:U_{D_y}(a)=u_y\}
```

has total earlier leverage greater than $`\rho`$. All these lower bounds use the **same** weights $`\ell_i(a)`$ of sum at most $R$, no matter how many earlier actions occur.

Fix a row $a$. Choose a representative vector $t$ of the later action by filling the omitted entries by zero. The earlier vector on live positions is the restriction of $`t_{\le i}+G_{\le i,(i,j]}x_y`$. For fixed controls $a$ the response of the earlier prefix is affine in this vector. Indeed descending substitution only multiplies a variable response by a *fixed* bit of $a$. Write $`F_a(w)`$ for the prefix sum at controls $a$ and vector $w$. For every $y$ with $`a\in A_y`$,

```math
 y=c+v+\sum_{k=i+1}^{j}h_k (x_y)_{k-i}
      + F_a\!\left(t_{\le i}+G_{\le i,(i,j]}x_y\right).
```

All such labels therefore lie in one affine space of dimension at most $g$. We may allow every possible gap flag word in this containment, without solving its guard constraints. Each space contains at most $`(3/2)2^{g/2}`$ labels by the [affine slice bound](fair-cubic-label-entropy-at-any-guard-width.md#a-whole-layer-of-fresh-controls). For $n$ distinct labels in this record,

```math
 n\rho\le \sum_y\sum_{a\in A_y}\ell_i(a)
       =\sum_a\ell_i(a)\,\#\{y:a\in A_y\}
       \le R\,\frac32\,2^{g/2}.
```

[OneCrossingCubicLabels.representatives](../lean/OneCrossingCubicLabels.lean) verifies this weighted double count given the row and column bounds. Summing over at most $`1/\sigma`$ right totals gives at most $`(24R^2/\epsilon^3)2^{g/2}`$ outputs at fixed cuts and later action. Taking conditional log support and adding the information in the retained record proves the stated inequality. The earlier action has disappeared even as a charge conditional on the later one.

**An additional count for long gaps.** For the same fixed cuts and later action let $B$ be the right list size. Choose one tape per distinct label across *all* these right totals. At a fixed row $a$, let $`n_v`$ count the labels using this row and right total $v$, and set $`N_a=\sum_v n_v`$. The linear part of the affine map above is independent of $v$. Hence every ordered pair of different labels counted at the same $v$ has difference in the same subspace of size at most $`2^g`$. Because a label was assigned once, at most two such pairs across all $v$ have each nonzero difference. Thus

```math
 N_a^2\le B\sum_v n_v^2\le B(N_a+2(2^g-1)).
```

The same double count now bounds the support by $`(R/\rho)(B+\sqrt{2B\,2^g})`$. For $`2^g\ge B`$ the second term dominates and the rank cost at fixed precision is at most a constant times $`R^{3/2}`$ in front of $`2^{g/2}`$. The paired argument was suggested by the independent comparison on total-only positive semidefinite factorizations. Its use here is per common prefix row. Distinct rows need not have the same gap image.

## Tests and limits

Run `python3 -B experiments/compressing_cubic_crossings_by_their_actions_on_prefixes.py`. Add `--spectra` with NumPy and SymPy for the [parent replay](../experiments/heavy_partial_sums_on_a_coherent_cubic_tape.py). The [new checker](../experiments/compressing_cubic_crossings_by_their_actions_on_prefixes.py) uses zero-based low bits first. The exact rank-one tests set $`\epsilon=3/4`$.

* Seventy-two small systems check equality against the complete response table, including unreachable vectors. An indirect edge gives the nonzero product of two prefix bits even though the second decoder column vanishes. With 256 independently transmitted bits, the recursion certifies two names when only one transmitted permission affects the output. With every earlier permission directly visible it exceeds the cap 32. The exact maximum then equals $`2^{256}`$ by independent suffix bits and distinct responses.
* Take four old controls gated by the last four of eight free controls. Decode all eight free bits in place, XORing the first old flag into bit zero. Although all four permissions vary, at most two names suffice anywhere. Of the 4,096 equally likely tapes, all 256 retained words select cuts 5 and 8. Reusing right lists from unpooled syndromes would change 78 cut and syndrome entries. XORing all four old flags into the low four bits instead restores 16 names and gives 112, 96 and 48 retained words on cut pairs $`(4,5),(3,5),(1,5)`$. With just six free controls, the one-observable test instead gives all 128 retained words at adjacent cuts 5 and 6.
* For a direct loss of the earlier record, fix the first four controls to one. The following ten controls are independent fair bits. The old flags copy the four controls just after the first two free ones. The low nibble is these copies XOR the first two free bits in its lowest two positions. The high nibble is the final four free bits. Every one of the 64 retained words selects cuts 5 and 11. The later action is constant and the earlier action takes 16 equally likely values. Given the label, the earlier action has four equiprobable values, so even its information about the output is two bits. The five later totals give groups with 4, 3, 3, 3 and 3 distinct outputs. All use multiple earlier names. The fixed-row test checks every gap word including those outside the original slice.
* The spectral replay repeats the six-control parent result $`105/200`$ against the constituent-only value $`121/224`$. For 18 measured ten-qubit states with varying guards, a tape filter and rank caps one through three, 1,209 retained words give 328 affine slice checks, 54 positive tails and 16 gapped groups. We apply the archived cut routine to the live equations, verify each pooled weight threshold independently, and score the original flags throughout. These floating point checks used NumPy 2.4.4 and SymPy 1.14.0, with the inherited spectral tolerances. Lean 4.19 passed `cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/OneCrossingCubicLabels.lean` with `propext`, `Classical.choice` and `Quot.sound`. The action classification, affine argument and entropy calculation remain written proofs.

The proof uses measurement before classical guards. It needs a single dominating leverage measure for all earlier actions at a fixed cut. Separate models for conditional totals need not supply one. It does not give a method to compute a successful prefix from little information about the final law. In particular the zero graph point is always available as an isolated witness. This changes an information bound, with neither a class decision nor a witness search procedure on general inputs.
