# Whole-row queries on a switched loose clause cycle

Take $`n\ge3`$ source clauses $`(x_i,x_{i+1},y_i)`$ with cyclic indices. Their geometry and reference signs are public. An unknown switch on each of the $2n$ source variables changes every incident literal sign. One coherent indexed query adds the three signs of the addressed source clause by XOR. A report must generate every named raw and private bit, including the shared anchor, in the Gibbs law of the bare or decorated five-row printer at $`t=2^{-256}`$. All operations that read the switch, including completion, count toward the hard cap. The source is satisfiable for every switch. [Original query model](quantum-row-queries-for-switched-source-words.md) · [Literal fields and anchor gauge](whole-row-queries-for-the-complete-five-row-output.md)

For the all-positive reference the table gives certified lower endpoints of the **optimal** asymptotic query fraction for vanishing full total variation. Each full upper endpoint is one unit in its last displayed place higher. The raw column gives an achievable fraction rounded *up*.

| Native printer | Full optimal query fraction | Raw-only sufficient fraction |
| --- | ---: | ---: |
| Bare | .38728123829172410347622669441197992 | .208012145372 |
| Decorated | .40952582076886447618550200264392173 | .240378346075 |

At a fixed margin above the optimal full fraction, a polynomial-size circuit has error $`e^{-\Omega(n)}`$ on every switch. At a fixed margin below it, every algorithm has total variation at least $`1-e^{-\Omega(n)}`$ and exponential reverse second moment on all but an exponentially small fraction of switches. The optimal fraction has a convergent characterization by finite semidefinite programs. If $`\alpha_+`$ denotes the query threshold of the projected positive square-root amplitude, then
```math
                    2^{-271}<\alpha_+-\alpha_*\le2^{-127}.
```
Thus a change of amplitudes improves the achievable rate even though the displayed decimal intervals agree. The construction below also gives finite-size comparisons on arbitrary public reference signs.

## Which signed reads realize a Fourier mask?

A mask $`(s_i,a_i)`$ requests the shared bit $`x_i`$ when $`s_i=1`$ and the private source bit $`y_i`$ when $`a_i=1`$. Let $c(s,a)$ be the fewest selected rows satisfying
```math
                 a_i\le r_i,\qquad s_i\le r_{i-1}+r_i,\qquad r_i\in\{0,1\}.
```
An indexed query on a character answer state can supply any subset of a selected row. Assign each requested $`x_i`$ to exactly one selected incident row and each $`y_i`$ to row $i$. A two-state minimum-cost recursion, run once for each seam choice, recovers a schedule. Computing it reversibly, padding to the cap with empty masks, and uncomputing it costs polynomial gates and exactly the budgeted number of calls.

After averaging the switches, any algorithm with cap $T$ gives a mixture of squared amplitudes supported on $`c\le T`$ in the raw Walsh basis. This remains true on each fixed reported private slice, with its arbitrary mixture weight. To see it, purify the computation and fix all output and unused basis indices. Each new query multiplies a summand by a character from one row. Translation from the switch to the residual raw word at fixed reported output preserves frequency support. Conversely any such normalized array on raw masks and private labels has a single-batch query implementation using the schedule above. [Whole-row purification argument](quantum-row-queries-for-switched-source-words.md)

## The hidden-field law and an exact transfer for positive amplitudes

Remove the known reference sign at the first occurrence of each $`x_i`$ and at $`y_i`$. Let $`\sigma_i`$ mark a disagreement with the other reference occurrence of $`x_i`$. Fix the anchor at zero. A physical private filling $`z_i`$ has three fields $`D_i=(u_i,v_i,w_i)\in\{0,1,2\}^3`$, with $`d=b+{\bf1}_{r=h=0}`$ at an individual port. At fixed $`D_i`$ its remaining relative weight is the raw-independent value $`t^{V(111,z_i)}`$. Write $`A_d`$ for the sum of these values over fillings with $`D_i=d`$. Every $`A_d>0`$. Restoring the actual filling from its field and the anchor is a known switch-independent kernel. The one-anchor gauge complements the corresponding path and decoration bits. [Literal port identity](whole-row-queries-for-the-complete-five-row-output.md#the-private-fields-of-one-printed-block)

Conditional on all fields, the raw bits are independent. The weights of zero and one at $`x_i`$ are $`t^{e_i},t^{f_i}`$, with
```math
 (e_i,f_i)=
 \begin{cases}(u_i+v_{i-1},0)&\sigma_i=0,\\(u_i,v_{i-1})&\sigma_i=1.\end{cases}
```
At $`y_i`$ the exponents are $`(w_i,0)`$. In the positive square-root state the conditional squared Fourier weights at a site are proportional to
```math
           g_{e,f}(s)=\tfrac12(t^{e/2}+(-1)^s t^{f/2})^2 .
```
Each mark has probability at most one half. The joint unnormalized mass for the fields and both masks is the product of $`A_{D_i}g_{e_i,f_i}(s_i)g_{w_i,0}(a_i)`$. Summing over masks gives a positive nearest-neighbor law on the 27 possible fields.

To count the cover, scan for a maximum set of omitted rows. The greedy update $`o_i=(1-a_i)(1-s_i o_{i-1})`$ omits the leftmost available row on each path of exclusion edges. This is optimal by replacing the first chosen vertex of a path by its left endpoint when necessary. A forced row or a missing exclusion edge resets the recursion independently of the entering state. With any reset there is exactly one periodic greedy history and its cost is $`\sum_i(1-o_i)`$. In the remaining case $a=0,s=1$ everywhere, the cost is $`\lceil n/2\rceil`$. An even cycle has two alternating histories and an odd cycle has none.

On states $`(v_{i-1},o_{i-1})`$ define the six-state transfer $`M_i(h)`$ by summing the joint local weights above into the prescribed next state $`(v_i,o_i)`$, multiplied by $`h^{1-o_i}`$. On the three field states let $`G_i`$ sum *all* marks and $`E_i`$ sum only $`a_i=0,s_i=1`$. The exact squared cover generating function is
```math
 \frac{\mathop{\mathrm{tr}}\nolimits\prod_i M_i(h)+(-1)^{n+1}h^{\lceil n/2\rceil}
                    \mathop{\mathrm{tr}}\nolimits\prod_iE_i}
      {\mathop{\mathrm{tr}}\nolimits\prod_iG_i}.
```
Field and mask pins simply restrict entries, including the exceptional term. For the positive reference $M(1)$ is strictly positive. Its Perron eigenvalue is that of $G$, by lifting a positive right eigenvector constant in the omission state. The exceptional term has strictly smaller spectral radius since $`0\le E\lt G`$ entrywise. The positive root stays simple near $h=1$, giving exponential tails for $c/n$ away from
```math
                    \alpha_+=\frac{lM'(1)r}{lM(1)r}.
```
This follows by applying the exponential Markov inequality at $`h=e^\theta`$ of either sign for $`\theta`$ sufficiently close to zero. The positive projected state retains squared mass $`\Pr(c\le T)`$. At every reference the independent marks conditional on the fields are dominated by independent fair marks. For fair marks the stationary omission probability solves $p=(1-p/2)/2$, giving $p=2/5$. The two-state version of the same transfer and seam correction gives a uniform achievable rate at every fixed fraction above $3/5$.

Prepare the positive reference state by the ordinary two-state raw transfer with private clause weight $`H(x_i,x_{i+1},y_i)`$. The seam weight and every subsequent bit-pair conditional are available by suffix products of rational matrices. Coherently restore the private filling conditional on these *reference* raw bits from its constant table. Transform the raw registers to the Walsh basis, compute the cover, and test the cap before querying. On success run the reversible signed schedule and reverse the transform. A pre-query failure may output a fixed word. When the retained squared norm is $`1-\delta`$, the resulting variation error is at most $`\sqrt\delta+\delta`$. Rounding each controlled rotation to exponentially small error costs polynomially many gates. [Reference rotations, schedules and exact histogram](../experiments/signed_row_covers_on_a_loose_clause_cycle.py)

## The full optimum from finite segments

Let $C$ be the operator diagonal in the Walsh basis with entries $c(s,a)$. At fixed fields $D$, let $e(D)$ be the least $`\mathop{\mathrm{tr}}\nolimits(C\rho)`$ over positive semidefinite, trace-one raw matrices with computational diagonal equal to the true conditional raw product. This permits arbitrary purifications. A fair shared site has $`e_i=f_i`$. Split the ring between the two incident rows at every such site. A segment of $j$ rows contains $j$ leaves and $j-1$ internal shared sites. Define $`C_j`$ from the analogous open-path minimum cover. For the conditional product probabilities $p$ on those sites, set
```math
 L_j(p)=\min_{\rho\succeq0,\ \mathop{\mathrm{diag}}\nolimits\rho=p}\mathop{\mathrm{tr}}\nolimits(C_j\rho)
       =\max_{\mathop{\mathrm{diag}}\nolimits f\preceq C_j}\sum_y p(y)f(y).
```
The primal has strictly positive definite feasible point $`\mathop{\mathrm{diag}}\nolimits p`$, giving strong duality. Equivalently the minimum as a function of a positive diagonal has a supporting linear functional there, and its positive homogeneity gives the displayed diagonal minorant. Partial trace onto each segment shows $`e(D)\ge\sum L_j`$: covering all masks must pay for each disjoint segment's internal demands. Products of minimizing segment states and uniform positive amplitudes at the fair boundaries attain equality. If there is no cut, use the ring program itself. These are finite, computable optimizations. For a direct approximation enumerate Gram matrices of rational unit vectors scaled by $`\sqrt{p(y)}`$, and rational strictly feasible diagonal minorants. The Gram approximants are dense and arbitrarily small downward shifts give strict dual feasibility.

Write $`\alpha_n^*= {\mathbb E}_D e(D)/n`$. For the homogeneous positive reference these numbers converge to $`\alpha_*`$. One can compute the limit to arbitrary precision. For any $L$, average the exact contributions of segments through length $L$, using their finite field strings and the stationary positive transfer. Charge one per row in longer segments for an upper bound. Uniformly over the two link sign types, all local field interactions are bounded above and below by fixed positive constants. Thus, conditional on any outside fields, two consecutive fields have at least a fixed positive probability of making their common site fair, for example by setting both relevant exponents to zero. On disjoint pairs this bounds the probability of a cut-free interval of length $j$ by $`O(\beta^j)`$, $`\beta<1`$. A row in a segment longer than $L$ has a cut-free interval of length at least $`\lfloor L/2\rfloor-1`$ on one side. The expected discrepancy per row tends to zero exponentially in $L$, uniformly for large $n$. For fixed $L$ the local averages converge by the primitive field transfer.

Here is why the energy optimization determines the query fraction. Fix a margin and then take $L$ large enough that the omitted long-row density is smaller than a quarter of the margin in expectation. For each short segment and field choice take its dual diagonal $f$, to an arbitrarily small fixed tolerance. Define $`F_D`$ as the sum of these diagonals, ignoring longer segments. The finite list is uniformly bounded for fixed $L,t$. In the true law $`F_D/n`$ is exponentially concentrated about its mean, which is within the prescribed margin of $`\alpha_n^*`$. Given the fields, this follows from independence of the short raw segments. Their conditional mean, and the number of long rows, are sums of bounded functions of windows of fixed length in the field sequence. Such sums have exponential fixed-margin concentration here. To see this also for variable reference signs, open one link of the ring, changing the density by a bounded factor. Backward messages $h$ on the open chain give transitions proportional to $`K_i(u,v)h(v)`$. The entries of every $`K_i`$ lie in one fixed interval $`[a,b]`$ with $`a>0`$. Any two transition rows have overlap at least $(a/b)^2$. Coupling the future gives bounded Doob martingale increments for the sum of window functions. Azuma's inequality applies, and the bounded density change moves the mean by at most $`O(\sqrt n)`$ by the variance bound.

For any reported private slice $D$, $`\mathop{\mathrm{diag}}\nolimits F_D\preceq C`$ by summing the segment minorants. Choose $R$ so that $`G_D=Rn+F_D\ge0`$ uniformly. On the subspace $`c\le j`$ its compression has norm at most $Rn+j$. Multiplying a raw amplitude by $`G_D`$ increases its row-cover degree by at most $L$, since one segment's raw coordinates are covered by its own rows. For $`T/n\le\alpha_n^*-\epsilon`$, choose the truncation and dual tolerance so that the target gives $`F_D\ge(\alpha_n^*-\epsilon/2)n`$ probability $`1-e^{-\Omega(n)}`$. Putting the projection through $T+Lh$ on both sides of each multiplication, $`h=\lfloor\epsilon n/(4L)\rfloor`$, gives proposal probability at most
```math
 \left(\frac{Rn+T+Lh}{(R+\alpha_n^*-\epsilon/2)n}\right)^{2h}
 \le e^{-\Omega(n)} .
```
The bound is uniform over slices and hence holds after switch averaging. Markov's inequality gives the asserted event bound on most switches. Cauchy–Schwarz on the same event proves the reverse-moment bound.

Conversely sample the actual fields from the known reference marginal, for example by discarding the raw registers of a classical reference draw. The field law is switch independent. Conditional on these fields, prepare independent nearly optimal finite Gram states on the short segments. Their unmeasured auxiliary vectors implement the chosen positive semidefinite matrices. Assign every row in a long segment to the schedule budget and use the positive conditional raw state there. Set the fair separators to uniform positive amplitudes. For typical fields the total conditional mean of the short cover counts plus the number of long rows is at most $`(\alpha_n^*+\epsilon/2)n`$. The short counts in the unprojected state are independent and bounded by $L$. Thus for $`T/n\ge\alpha_n^*+\epsilon`$ the cap projection succeeds with probability $`1-e^{-\Omega(n)}`$, also after averaging fields. All segment matrices, purifications and numerical certificates have bounded dimension for fixed margin. They can be tabulated to a fixed energy tolerance and realized to exponentially fine gate error with polynomial work in $n$. The computational diagonals can be kept at the exact target in the ideal circuit by preparing the conditional square roots and then the unit Gram vectors. After signed interrogation restore each private filling at its field and the fair anchor. The classical rational choices may use bounded-bit dyadic comparisons with exponentially small total error for worst-case polynomial gate cost. This proves both directions also for nonidentical known signs using the finite-size center $`\alpha_n^*`$. The theorem concerns fixed margins from this center.

## A numerical enclosure that includes every purification

The fixed physical penalty allows a much closer enclosure than truncation alone. At each nonfair raw site the minority probability $`q\le t`$. Dephase that site in the computational basis. With all other masks fixed in the Fourier basis the difference between its marked and unmarked cover costs lies in $`[0,1]`$. The off-diagonal block of $C$ in the computational bit basis therefore has norm at most $1/2$. For any positive matrix of trace one with marginal probabilities $q,1-q$, the trace norm of the corresponding off-diagonal density block is at most $`\sqrt{q(1-q)}`$, by factoring it as the product of the two rows of a purification and using Hilbert–Schmidt Cauchy–Schwarz. Dephasing changes mean cost by at most this quantity. It preserves all other computational marginals.

After all nonfair sites have been dephased, their measured Fourier masks are independent fair bits, jointly independent of the other measured masks. Deleting every mark at the remaining sites only lowers the cover. The resulting mask law dominates the positive product amplitude's law, whose fair sites contribute zero and whose nonfair sites independently mark with probability $`1/2-\sqrt{q(1-q)}`$. Thus, conditional on every field sequence, the minimum energy is at least the positive product energy minus $`2n\sqrt t`$. Averaging gives the stated $`2^{-127}`$ per-row upper bound on the improvement.

For strict improvement consider four consecutive fields
```math
             (0,0,1),\quad (0,1,1),\quad (0,0,1),\quad (0,0,1).
```
The middle two clauses form an entire length-two segment. Both leaves and their common raw bit have field magnitude one. The two outside shared bits are fair. For masks in leaf, shared, leaf order the cost is $c(a,b,d)=a+d+b(1-a)(1-d)$. In truth coordinates oriented toward $111$, use heights $`v(y)=2^{128|y|}`$. Switching only the sign of the amplitude at $010$ preserves the true diagonal. Put $`K(h)=2^{-3}\sum_m c(m)(-1)^{m\cdot h}`$. The gain in mean cover is
```math
             \Delta=\frac{4v(010)}{\sum_y v(y)^2}
                              \sum_{y\ne010}K(y\oplus010)v(y)>2^{-259}.
```
The coefficient between $010$ and $111$ is $1/8$. The inequality uses the full signed sum in the checker. Each occurrence identifies a distinct segment. Its limiting probability, obtained by inserting the product of the four field-restricted $G$ transfers, exceeds .000463535676 on the bare and .000287468613 on the decorated printer. Multiplying by $`\Delta`$ gives more than $`2^{-271}`$ per clause in both cases. A known reference disagreement merely changes the modal raw value in this calculation. On the isolated segment the signed state is also optimal against arbitrary purifications. [Exact two-row certificates](optimal-purifications-for-two-overlapping-row-queries.md) · [Integer phase and insertion tests](../experiments/check_signed_row_covers_on_a_loose_clause_cycle.py)

For the raw-only control assign both $`x_i,y_i`$ masks to row $i$. Summing helper names gives the local clause weights $`H_{a,b,y}`$, and $`T_{ab}=\sum_yH_{a,b,y}`$ is the raw transfer. Define
```math
 U_{ab}=\tfrac14\sum_{d=0}^1\left(\sum_{x,y}\sqrt{H_{a,x,d}H_{x,b,y}}\right)^2 .
```
In the positive raw amplitude the probability of zero masks on $`x_i,y_i`$ is $`\mathop{\mathrm{tr}}\nolimits(T^{n-2}U)/\mathop{\mathrm{tr}}\nolimits(T^n)`$. Its complement therefore has limiting mean $`1-lUr/(\lambda^2lr)`$. The counted rows concentrate exponentially at fixed margins: the generating matrix on paired boundary spins sums the two copies' local square-root weights with the Fourier marker $`h^{\mathbf1_{(s,a)\ne0}}`$. At $h=1$ mask orthogonality makes its unequal-spin rows zero and its equal-spin diagonal block is $T$. Its simple dominant root persists near one, as in the full positive transfer. A raw reference preparation followed by the cap test achieves the displayed raw upper rates without private output.

All displayed enclosures use rational arithmetic. For a positive base $M$ and a nonnegative insertion $B$ replacing $j$ edges, the Perron ratio lies between the smallest and largest entrywise ratios of $M^kBM^k$ to $`M^{2k+j}`$. Rational outward rounding preserves these bounds and integer square roots enclose the radicals in $U$. At depth 82 the resulting full energy intervals, widened by $`2^{-127}`$ on the lower side, fit within the displayed $`10^{-35}`$ bins. The checker also compares both roots and switched named rows, all projected readouts on short rings, the exception at both seam parities and the minimum covering schedules. [Reproducer](../experiments/check_signed_row_covers_on_a_loose_clause_cycle.py)

The sharp fraction here concerns the complete law on a bounded-width source with public geometry. A generator passing the general signed verifier remains open.
