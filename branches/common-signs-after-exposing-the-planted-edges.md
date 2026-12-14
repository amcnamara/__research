# One choice of literal signs after exposing the planted edges

A polynomial-size common feasibility body for the public forced trials needs a lift coordinate of Fourier degree at least $`\Omega((N/\log N)^{3/4})`$ on maximal feasible words. This holds for **every selection of lifts** and at every positive margin. It improves the [square-root degree guarantee](column-degree-on-planted-trials-at-every-positive-shift.md). No efficient means of finding any such body or selecting its lifts is assumed.

The distinguishing operation is to assign the signs of all planted literals **after choosing every exposure tree**. Squared conditional coefficients control this choice. A common restriction of the true columns transfers the bound to the original fixed charges.

## Which rows and columns?

Take the [public construction](tiny-shifts-on-the-planted-public-activation-rows.md#statement-and-public-input) with $m$ edges in the subdivided cubic graph and $N$ free names. Use a simple bipartite cubic Ramanujan base before subdivision. Every injection $`\phi`$ and every sign vector $`\sigma\in\{-1,1\}^m`$ now give a row. In the planted parity tests use $`\sigma_e x_{\phi(e)}`$ in place of edge $e$. This means switching the two occurrences together, with no change to the public query bit. Each failed predicate still costs one activated clause. Flips cancel in the parity sum. The wrong trial is impossible and the sibling is satisfied by setting the planted variables to the sign vector, with any values elsewhere. The full maximal true activations are unchanged. Each row and each column still requires its particular answer under the forced-only promise.

Write $H$ for the resulting count matrix. Allow a separate positive shift $`0\lt\epsilon_{\phi,\sigma}\le1`$ for each row. Factor the shifted matrix as a sum of $r$ common nonnegative column functions times nonnegative row coefficients. Assume the column functions have ordinary Fourier degree at most $d$. For positive integers in the following range,

```math
\begin{aligned}
 m&\ge 2^{19},\qquad 3\le d\le\lfloor m/512\rfloor,\qquad
 1\le L\le\lfloor m/2^{18}\rfloor,\\[0pt]
 B_*&=\max(m^{1/3},\sqrt L),\qquad
 N\ge 2^{780}L d B_* ,
\end{aligned}
```

we prove $`r\gt2^L`$. Here $L$ is a log-width budget, independent of the margin. The constants are intentionally loose.

A single global change of column signs merely permutes the columns. Instead, in a **fixed-charge** host with $`2N`$ free names, restrict the true columns to $`(x,-x)`$. Each false row chooses one of the two addresses for each role, independently. This is an ordinary injection because the underlying addresses were distinct. The false rows still have the ordinary all-positive sibling in the unrestricted host. The synchronized column restriction recovers exactly the signed count matrix, preserves nonnegativity and cannot increase Fourier degree since powers of each sign reduce modulo two. Thus the same width lower bound applies to the fixed-charge version with twice the ambient names. Any unused final name may be fixed.

## Locate the components of a residual cut

We use that sufficiently large simple bipartite cubic Ramanujan graphs have no two-edge cut. For comparison, the general sufficient condition in [Cioabă, *Eigenvalues and edge-connectivity of regular graphs*](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/10LAA_EdgeConn_jversion-1l86bdy.pdf#page=1) gives the threshold two for three-edge connectivity in the cubic case. Here is a direct argument for this family at the larger spectral threshold.

Write $A$ for the adjacency matrix and $`v_0`$ for the population of the base. The second eigenvalue is at most $`2\sqrt 2\lt 2.83`$. A two-edge cut has smaller side $U$ of size $s$ between six and 24. For the upper bound apply the eigenvalue inequality to the centered indicator, obtaining $`2\ge (3-2.83)s/2`$. For the lower bound the two parts of $U$ in the bipartition must have equal size, since three times their size difference has magnitude at most two. Simplicity requires that the $`(3s-2)/2`$ internal edges fit into $`s^2/4`$ positions, ruling out sizes two and four. The same balance rules out a bridge.

Give the vertices at distances zero through three from $U$ values $`1,0.525,0.246,0.086`$ respectively, zero farther out. Denote this vector by $f$. Each vertex outside $U$ satisfies $`(Af)_i\ge2.83f_i`$ by one neighbor toward $U$ and two neighbors at worst one layer farther out. Inside $U$ the two boundary incidences give

```math
 f^\top(A-2.83 I)f\ge0.17s-0.95\ge0.07 .
```

But the layer sizes outside are at most two, four and eight. Hence $`\sum_i f_i\le38`$. Centering gives an upper bound $`0.17\cdot38^2/v_0\lt0.07`$ already at $`v_0\ge4096`$, a contradiction. The order condition holds here. [Marcus, Spielman and Srivastava, Theorem 5.5](https://arxiv.org/pdf/1304.4132#page=9) supplies the required graph sizes by successive two-lifts.

On the subdivided graph let $`D=\lfloor m/256\rfloor`$. Use the [same pruning rule](tiny-shifts-on-the-planted-public-activation-rows.md#keep-the-residual-cut-count-small) as before. At any node of charge $`u\lt L`$ the exposed edge set $B$ has size at most $`194u\le D/2`$. Mark the subdivision vertex and all endpoints of exposed edges. There are at most $`389L`$ marks.

Consider the smaller side of a residual cut of size $t$. It has at most $`128t`$ vertices. Each connected component on this side has residual boundary at least two by pruning. A component with no mark has boundary at least three. Indeed none of its incident edges was exposed and suppressing the root cannot increase its boundary, so the base estimate applies. If $a$ components have marks and $b$ do not, then $`2a+3b\le t`$.

To count cuts take an ordered list of component sizes, flag marked components and start a spanning-tree traversal of each at a marked vertex if possible. There are at most $`2^{128t}`$ size lists, $`2^t`$ flag lists and $`3^{256t}`$ traversal strings. The number of starting lists is bounded by $`(389L)^a m^b\le(20 B_*)^t`$. This gives the bound

```math
 \#\{\text{residual cuts of size }t\}\le (2^{540}B_*)^t . \qquad (1)
```

Using just the earlier two-edge minimum would give $`\sqrt m`$ instead. The improved count matters when exposing few edges.

## First choose the placement

Normalize each nonzero column factor to mean one. Expose outcomes of the **actual assignment coordinates**. Before seeing any literal signs, the conditional density $q$ at each positive node has the same degree bound. Fix

```math
 p=256L,\qquad
 w(T)=4(p-1)^{|T|}\left|\widehat q(\phi(T))\right|^2
```

on nonempty residual cuts $T$. Give ordinary null events zero continuation weights. A node can stop when the sum of these weights is at most one. Otherwise expose a cut and prune. Charge its size, declaring failure immediately when the charge reaches $L$, before reading the final answers.

We grant the [conditional level bound](column-degree-on-planted-trials-at-every-positive-shift.md#all-positive-leaves-however-rare) from `f5c7b79e6`. For any prescribed prefix, conditioning only on its images with a prescribed answer string, the next prescribed cut of size $t$ has mean squared coefficient at most

```math
 \frac{(81d/t)^t}{\binom{N-|B|}{t}}\le(162d/N)^t
```

for $`t\le d`$, and zero above $d$. Thus by (1) the expected total next weight of size $t$ is at most

```math
 \left(2^{558}B_* Ld/N\right)^t\le 2^{-222t}.
```

Sum over paths of first failure of total charge $h$. We include all possible cuts even when a stop was available. There are at most $`2^h`$ compositions of $h$ and $`2^{194h}`$ answer strings. The latter bound uses **only answers before the final move**. List newly exposed edges in a fixed order at each step and allow padding. The lengths for a prescribed sequence of cuts are determined by the pruning rule. We do not pay for arbitrary answers on all $m$ roles. For each fixed composition and string the preceding estimates multiply by conditioning successively on the exposed images. The weight of each move uses only old and current cut images. Later pruning images may be revealed before the next step. This is the [prescribed-path argument](tiny-shifts-on-the-planted-public-activation-rows.md#one-injection-for-all-factors), with the total weight of a path defined by the product of its move weights.

If $`r\le2^L`$, the expected sum over all factors is bounded by

```math
 2^L\sum_{h\ge L}2^{-27h}\lt 1 .
```

Hence one injection has total weight below one. As in [the tree induction](../lean/WeightedExposureOfACut.lean), when a stop fails, some positive-weight cut must have continuation cost below one on **all** answers. This gives one successful tree per factor with at most $`2^{194L}`$ leaves per tree. These trees are fixed before choosing signs.

## Then choose the same signs for all leaves

Average away the unused variables. Translate the [moving-charge functional](tiny-shifts-on-the-planted-public-activation-rows.md#local-tests-and-conditioning) by the role signs, setting $`\Lambda_\sigma(f)=\Lambda(f(\sigma\,\cdot))`$. The translated violated count has value zero. Write $`C_b=2^{|B|}1_{x_B=b}`$ for the normalized answer cylinder at a leaf.

First condition on the signs on $B$ alone. For any disjoint $T$,

```math
 \Lambda_\sigma(C_b\chi_T)=
 \chi_T(\sigma)\Lambda(C_{b\sigma_B}\chi_T).
```

The coefficient on the right after the sign character vanishes for noncuts. For $`|T|\le d`$ it has absolute value at most $`M=\Lambda(C_{b\sigma_B})`$, since $`|B|+d\le D`$. This is the low-frequency relative estimate in [Kothari, Meka and Raghavendra, Lemmas 4.2 and 4.3](https://arxiv.org/pdf/1610.02704v4#page=14). There is no high-frequency tail. If $M=0$ the entire contribution is zero. Ordinary zero-probability leaves already contribute zero.

For $`M\gt0`$ divide the translated leaf value by $M$. It becomes $`1+P(\sigma)`$, where $P$ has no constant term on the independent remaining signs and its coefficient on each nonempty residual cut $T$ has absolute value at most $`|\widehat q(\phi(T))|`$. The [two-to-higher-norm hypercontractivity theorem](https://arxiv.org/pdf/2105.10386#page=247) gives

```math
 \|P\|_p^2\le\sum_T(p-1)^{|T|}\widehat P(T)^2\le1/4.
```

Indeed apply the noise operator with correlation $`1/\sqrt{p-1}`$ to the polynomial whose coefficient at $T$ is enlarged by $`(p-1)^{|T|/2}`$. The last inequality is exactly the stopping rule. The probability that this leaf has nonpositive relative value is at most $`2^{-p}`$, uniformly in the signs already fixed. Removing that conditioning preserves the bound. Different leaves may condition on different subsets.

The sum of failure probabilities is at most $`2^{L+194L-256L}\lt1`$. Choose one sign vector good for every leaf, regardless of correlations between the failures. Every factor then has nonnegative translated value by summing with its ordinary leaf probabilities. But the shifted row on this injection and these signs has strictly negative value. This proves the claim.

## Degree and finite controls

Suppose the width is polynomial in the original ambient size. Use the doubled reading and take $L$ a sufficiently large constant times $`\log_2 N`$. Choose a graph of size $`m=\Theta((N/L)^{3/4})`$ with sufficiently small constant, and $`d=\lfloor m/512\rfloor`$. Then $`B_*=m^{1/3}`$, so all conditions hold for large $N$. The [slack transfer](column-degree-on-planted-trials-at-every-positive-shift.md#consequence-for-actual-public-lifts) gives the opening degree bound. If every lifted coordinate had smaller degree, the affine slacks on the maximal assignment columns, including the cubic violation bits, would too. The [cancellation argument](column-degree-on-planted-trials-at-every-positive-shift.md#how-many-directions-can-cancel) also applies with $`2^L`$ in place of $`2^{mz}`$. These statements require the common linear structure. They leave unrestricted feasibility and the class question open.

[Switch and moment code](../experiments/common_signs_after_a_conditional_cut_exposure.py) and [two public readings](../experiments/check_both_public_readings_of_a_signed_placement.py) at `ff70e310f` test the mechanisms independently of the large constants.

* At the subdivided four-vertex complete graph, 128 switches on a single injection produce 16 distinct signed masks and 128 doubled fixed-charge masks per choice of sibling. All 32,768 paired counts on the false branch agree. The two correct public projections pass for every switch and sibling. In 297 conditional controls, 105 stop, 190 continue and two have zero ordinary mass. There are 640 evaluations with zero signed cylinder mass on ordinary positive branches.
* On the subdivided three-dimensional cube all 26,213 cuts over 156 residual graphs pass the marked-component bound. The full 13-edge sign space contains 256 different vertex parity changes with 32 switches apiece. For each of the 256 shifted counts at shift one, normalized by $`7/2`$, the sum of absolute cut coefficients is $`9/7`$. Their squared sum is $`9/49\lt1/4`$, so at moment exponent two the squared stopping rule succeeds while the absolute rule fails.
* In this control the unnormalized translated value is the Hamming distance of the two vertex parity changes minus one. Thus each factor fails on its own 32 switches. The first 255 leave 32 common good signs, and all 256 leave none. The checker counts all 2,097,152 evaluations by the exact sign fibers. A stopping rule alone without the simultaneous probability budget would give a false conclusion.

[Lean](../lean/CommonSignsOnPlantedActivationTrials.lean) at `7fe979941` checks the scalar radial inequalities, the contradiction after centering and the simultaneous choice from individual penalty budgets. The graph and Fourier steps above are mathematical proofs. The clean signed archive passed

```sh
python3 -B experiments/check_both_public_readings_of_a_signed_placement.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/CommonSignsOnPlantedActivationTrials.lean)
```
