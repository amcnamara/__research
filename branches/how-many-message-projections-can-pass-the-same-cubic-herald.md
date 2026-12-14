# How many message projections can pass the same cubic herald?

At a cut with $n$ transmissions, preserving the complete **unnormalized** successful vector under every set of at most $k$ insertions has a threshold of order

```math
 \min\{n,\sqrt{n\log b}\}
```

for inverse-polynomial success in the field width $b$. Above the threshold the simultaneous insertion has inverse-polynomial error to any fixed requested power, by increasing the constant. At a sufficiently small constant below the threshold it can erase every success on a genuine cubic tape. This concerns the size of subsets in the hypothesis. There can be exponentially many subsets to test. Equality only of normalized conditional states can miss complete erasure even when $`k=n-1`$.

## Ordered transmissions

Use the [physical continuation and cubic filter](what-the-quantum-messages-actually-carry-before-a-cubic-filter.md#true-incoming-marginals). Fix a cut, a padded chronological list of $`n\ge1`$ sends and one orthogonal projector per send. A projector can depend on the earlier classical crossing record by direct sum. Every subset uses the **same** choices, including a fixed extension to newly reached histories. There is no selection of a new profile based on a later success.

For $`T\subseteq[n]`$, insert those projections in order without normalization. Call the retained vector $`v_T`$. Use a single dilation including all tape bits, private work, environment and classical outcomes, followed by the contraction onto the successful flag. The input here is the true input. Put $`v=v_\varnothing`$, $`w=v_{[n]}`$, $`p=\|v\|^2`$. Suppose $`v_T=v`$ whenever $`|T|\le k`$. In fact equality of the mean **vector** at each such size suffices.

For $`0\le k\lt n`$, set

```math
 r=\prod_{i=0}^k\frac{n-i}{n+i+1}
   =\frac{(n!)^2}{(n-k-1)!(n+k+1)!}.
```

Then

```math
 (1-r)\|w-v\|^2\le r(1-\|w\|^2),\qquad
 r\le\exp\!\left(-\frac{(k+1)^2}{n+1/2}\right).
 \qquad (1)
```

For $`k=n`$ take $`r=0`$. With no sends there is no error.

Replace the action at each slot by $`P+z(1-P)`$, where $P$ is the chosen orthogonal projection. All other maps are fixed. The result is a vector polynomial

```math
 f(z)=\sum_T z^{n-|T|}(1-z)^{|T|}v_T=\sum_{a=0}^n z^a f_a.
```

Every inserted map is contractive for $`|z|\le1`$. This uses orthogonality at each slot and imposes no commutation between slots. By circle orthogonality, $`\sum_a\|f_a\|^2\le1`$. Also $`f_0=w`$ and $`f(z)-v`$ vanishes through order $k$ at one. The last assertion follows by subtracting the expansion with every $`v_T=v`$. Thus for every scalar polynomial $Q$ of degree at most $k$,

```math
 \sum_a Q(a) f_a=Q(0)v,
```

by taking the falling factorials as basis. This converts the ordered quantum tests into a discrete reproduction problem.

**Endpoint calculation.** Take the row $W$ reproducing evaluation at zero for degree at most $k$ on the counting grid $`0,\ldots,n`$. The identities needed are $`W_0=\sum_a W_a^2=1-r`$. Then $`\sum_{a\gt0}W_a f_a=(1-r)(v-w)`$, while $`\sum_{a\gt0}W_a^2=r(1-r)`$. Cauchy–Schwarz gives the first bound in (1), as checked by [CubicRetainedEndpoint.endpoint](../lean/CubicRetainedEndpoint.lean). For the second, write each factor as $`(1-u)/(1+u)`$ with $`u=(2i+1)/(2n+1)`$ and bound its logarithm by $`-2u`$.

Here is the finite normalization of the usual discrete Gram polynomials. For $`d=0,\ldots,k`$, take $`g_d`$ to be the $d$-fold forward difference of $`h_d(a)=\binom{a}{d}\binom{n+d-a}{d}`$, using polynomial binomials. It has degree $d$ and $`g_d(0)=\binom nd`$. In $`\sum_{a=0}^n g_d(a)Q(a)`$, moving the differences onto $Q$ gives its $d$-fold backward difference times $`(-1)^d`$ against $`h_d`$ on $`d,\ldots,n`$. Indeed $`h_d`$ vanishes on both discarded strips. This proves orthogonality to lower degrees. For $`Q=g_d`$ the signed backward difference is $`\binom{2d}{d}`$ by the leading coefficient. Vandermonde summation gives

```math
 \sum_a g_d(a)^2=\binom{2d}d\binom{n+d+1}{2d+1}.
```

The row is $`\sum_{d=0}^k g_d(0)g_d/\|g_d\|^2`$. In its zeroth entry the term at $d$ equals the product defining $r$ up to $`i=d-1`$, minus that product through $`i=d`$. This telescopes to $`1-r`$, also the squared row norm by orthogonality.

For $`k=n-1`$ there is a sharper endpoint. Here $`f(z)=v+(1-z)^n(w-v)`$. Evaluating at $`-1`$ gives $`\|v+2^n(w-v)\|\le1`$. If $`w=0`$ then $`p\le(2^n-1)^{-2}`$, with equality below.

## Retention, ranks and differing phases

Apply the calculation independently at each interior cut $j$ with error bound $`\beta_j=\sqrt{r_j/(1-r_j)}`$. Keep the original common decoder and transcript. In the [communication inequality](what-crosses-a-cut-before-the-cubic-tape-is-read.md#model-and-price), use the selected sums of log dimensions of the inserted projections in place of the log dimensions of all wires. Replace the final error charge there by

```math
 \frac{\left(\sqrt{(m-1)\epsilon}+\sqrt{\Delta}
            +\sqrt{\sum_j\beta_j^2}\right)^2}{2p}.
 \qquad (2)
```

Indeed, compare the successful vector first to the all-inserted one at that cut and then to the same all-inserted protocol run on the input truncated to rank $R$. These cost at most $`\beta_j`$ and $`\sqrt{\tau_j}`$ in vector norm respectively. The second estimate uses contraction of the fixed protocol. Before filtering, the last vector has norm at most one and the [product rank bound](../lean/CoherentTapeCrossing.lean) at each fixed transcript. Its successful mass on doubly missed labels is at most $`\epsilon`$ before normalization by the two-list estimate. The missed event is a classical event on the copied word and transcript, so restricting the compared successful vectors to it cannot increase their distance. Sum squared errors over the cuts by the triangle inequality in the direct sum. This proves (2).

If the whole **unnormalized pure density operator** is preserved, including work, phases may differ. Run two copies, one complex conjugated, using the paired projector $`P\otimes\overline P`$ in each slot. The vector estimate now gives $`\|vv^*-ww^*\|_F\le\beta_j`$. After the best phase alignment the squared vector distance is at most $`(1+\sqrt2)\beta_j`$. Indeed for norms $`a,d`$ and absolute inner product $c$, the squared distance is $`(a-d)^2+2(ad-c)`$, while the squared matrix discrepancy is $`(a^2-d^2)^2+2(a^2d^2-c^2)`$. This changes only the required constant in the subset size. This argument makes no such assertion for a mixed state after tracing out the work.

Suppose the number of sites is polynomial in $b$ and $`p\ge b^{-A}`$ for fixed $`A\gt0`$. Taking $`k=\min\{n,\lceil C\sqrt{n\log b}\rceil\}`$ at each cut gives any prescribed inverse-polynomial vector accuracy after summing over all cuts and paying for retention, by choosing $C$ large enough in (1). Hence the leading tail coefficient from the earlier theorem survives when its other costs are small. The sufficient test is mathematical. Exact vector comparison at all $`\sum_{i=0}^k\binom ni`$ subsets is not offered as an efficient verification procedure.

## All the proper tests can succeed

Use $n$ forward wires at every cut on a chain of $`2b+2`$ sites, a product start and open guards. The first dealer retains a private copy of a uniform $b$-bit $x$. There is a coherent choice of nonempty $`S\subseteq[n]`$ with real signed weights $`a_S`$ summing to one. Put $`M=\sum_S|a_S|`$. The dealer prepares paths with amplitudes $`\mathop{\mathrm{sgn}}(a_S)\sqrt{|a_S|/M}`$, tensoring the uniform letter before encoding. Wire $i$ is idle if $`i\notin S`$, otherwise it carries $`(x,S)`$. This encoding is injective without leaving another copy of $S$. One may uncompute the preparation register locally from the wires before sending.

The wires move one at a time along the chain. On each of the $`2b`$ internal sites add its bit of $`(x,x^3)`$ reversibly exactly when the current wire is active and its index is the least element of the set it carries. The middle decoder columns are identity bits. At the end relabel the orthogonal wire sequences by $`x,S`$ locally and test the path against the unit vector with entries $`\sqrt{|a_S|/M}`$. The last site's decoder column toggles one output-half bit on failure. The first column is zero. Graph membership is exactly the successful outcome. All label and private work factors on success are identical across paths. There is no advance shared randomness and no reverse communication. A wire takes at most $`b+n+1`$ qubits and there are $`n(2b+1)`$ sends.

Insert the fixed rank-one idle projector for a set of wires $T$ at a cut. The **unnormalized** successful amplitude along the same unit vector is

```math
 \frac1M\sum_{S\cap T=\varnothing}a_S.
```

The same rule applies over different cuts using the union of the wire indices. The all-inserted vector vanishes. The original label is uniform on all $`2^b`$ graph points with success $`1/M^2`$. No Schmidt resource or classical record came from outside. Idle is also a leading direction for polynomial $n$ and sufficiently large $b$ in the symmetric examples below with $`k\ge1`$. The other wires and the dealer's copy distinguish different symbols at the wire being sent. Each occupied eigenvalue is at most $`2^{-b}`$. The signed first size moment vanishes, so the absolute weight on the full set is at most $`M/2`$. By symmetry the probability of idle is therefore at least $`1/(2n)`$.

For $`k=n-1`$ use $`a_S=(-1)^{|S|+1}`$. Inclusion-exclusion gives one for the numerator at every proper set of insertions. Thus the sharp erasure probability above is attained. At $`n=3`$ every single and double insertion has success $`1/49`$. Dephasing the seven paths gives original success $`1/7`$. Conversely, choosing all positive equal weights with sum one gives original success one. After $t$ insertions at a cut the amplitude is $`(2^{n-t}-1)/(2^n-1)`$. Every proper test preserves the normalized conditional vector, and the full test erases it.

## The interpolation price

For $`k\lt n`$, distribute weight $`w_s`$ uniformly over the sets of size $s$, $`1\le s\le n`$. The preceding constraints are precisely

```math
 \sum_{s=1}^n w_s Q(s)=Q(0)\quad(\deg Q\le k).
```

For $t$ insertions, the fraction of patterns of size $s$ still present is $`\binom{n-s}{t}/\binom nt`$. These polynomials for $`t=0,\ldots,k`$ form a basis. The minimum $`M=\sum_s|w_s|`$ equals the largest possible $`Q(0)`$ subject to $`|Q(s)|\le1`$ on the positive grid, by finite linear programming duality. For commuting orthogonal tests in a common terminal representation and full erasure, the same minimum bounds the success amplitude by $`1/M`$. Indeed decompose the starting unit vector into the simultaneous sectors of passed and failed tests. Take their amplitudes against the successful unit direction pulled back through the final contraction. Their absolute sum is at most one by Cauchy–Schwarz on these sectors. The empty failure sector has zero such amplitude by full erasure. Divide by $`\sqrt p`$, take real parts and average by size to obtain feasible weights. The routed construction attains the bound. Its wire basis projectors all commute when pulled back to the wires just after encoding, since copying a bit never changes the controlling symbol.

Equivalently $`1/(1+M)`$ is the best uniform degree-$k$ error for the indicator of grid point zero. Scale an extremizer by $`1/(1+M)`$. Conversely any error $e$ gives $`M\ge(1-e)/e`$ by dividing by $e$. This is the complement of OR after symmetrization. By the known small-error approximate degree lower bound, for $`\epsilon=b^{-A/2}\ge2^{-n}`$ and sufficiently large $b$, any $k$ below a small enough constant times $`\sqrt{n\log b}`$ gives $`1/(1+M)\gt\epsilon`$. The resulting success is at least $`b^{-A}`$. If $`\epsilon\lt2^{-n}`$, even the alternating construction for $`n-1`$ tests achieves this mass. This proves the claimed order for simultaneous erasure versus approximation.

The weights come from a signed linear program on $n$ variables with $`k+1`$ equality constraints, using the displayed binomial ratios. Basic optima have rational entries of polynomial bit length. The physical statements use specified finite isometries. One can prepare a size and then a uniform subset by successive rotations according to the remaining inclusion counts. Path signs, least-index controls, copying and field evaluation take polynomial work in $`b,n`$ in a supplied field basis. Reverse the unsigned preparation for the terminal test. Exact real rotations are an assumption of the equality controls. An approximate gate implementation must count the sum of the gate errors in each vector comparison.

## Prior comparisons and checks

[De Wolf, v2, Theorem 1](https://arxiv.org/pdf/0802.1816v2#page=2) and [Bun and Thaler, 2022 survey, Theorems 14 and 51](https://people.cs.georgetown.edu/jthaler/adegFnT.pdf#page=48) give the OR scale used above, including the small-error lower bound. The [multiplicity theorem of Borwein, Erdélyi and Kós, Acta Arithmetica, Theorem 2.2](https://kosgeza.web.elte.hu/publications/387-396.pdf#page=2) already gives the exponent in the ordered comparison. Apply it to a scalar component of $`f(z)-v`$ in the direction of $`w-v`$ using the squared coefficient bound. The displayed finite constants use the ordinary discrete Gram calculation. [The extended box construction, section 1](https://doi.org/10.1073/pnas.2018437120) allows signed path refinements in pre- and postselection. These ingredients are granted. The transfer above supplies actual message routing, retained success and the ordered test on the cubic filter. No general novelty claim is needed.

[The exact subset replay](../experiments/signed_subsets_in_a_cubic_transmission_test.py) checks every routed symbol and every small subset at five bits, using dual polynomials to verify optima. For double insertions at six and seven wires the best commuting successes are $`1/9`$ and $`81/529`$. [Ordered controls](../experiments/discrete_gram_controls_for_ordered_cubic_messages.py) verify 300 exact rows up to 24 wires. A register bouncing between the two sides also tests noncommutation. Use a protected basis direction and a line of sites $`0,\ldots,n`$. Project the two adjacent coordinates at each step onto equality. The input has amplitudes $`\sqrt s,\sqrt{1-s}`$ at the protected coordinate and site zero, and the test ray has $`\sqrt s,-\sqrt{1-s}`$ at the protected coordinate and site $n$. With $`s=1/(2^n+1)`$, any omitted insertion blocks line transfer and gives amplitude $s$. All insertions give zero. This scalar control checks the ordered argument independently of the graph routing.

[Lean 4.19](../lean/CubicRetainedEndpoint.lean) checks `CubicRetainedEndpoint.endpoint` from the two row identities, contraction and reproduction, with `lean --trust=0 -DwarningAsError=true lean/CubicRetainedEndpoint.lean` and pinned Mathlib. The only axioms are propositional extensionality, choice and quotient soundness. The Gram formula, duality and physical reductions remain mathematical arguments. This changes a sampling criterion. It supplies no dispersion condition for finding a single witness.
