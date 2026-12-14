# The original clause optimum calibrates the unpinned physical row mean

On either original side-thirteen native parity reprint at $`t=2^{-256}`$, let $p$ be the mean fraction of wrong raw parity rows with every site free. Write $m$ for the original proper ternary clause count, $v$ for its minimum possible loss, $G$ for the gate count and $s$ for the number of signed parity rows. The rational estimator
```math
 M(v)=\frac{4G+2v}{s}+\frac{m+4v/3}{497s}+2^{-124}
```
has $`|M(v)-p|<2^{-22}`$ **on every input**. Replacing $v$ by any number within $`2^{-18}m`$ of it retains this accuracy. Thus $M(0)$ is calibrated on every satisfiable input, independently of whether a satisfying word is supplied. Producing the needed loss estimate on unrestricted inputs remains open.

From the numbered signed print alone, a supplied original elimination order of width $w$ gives a deterministic estimator and an original minimizing word in $`2^{O(w)}\mathop{\mathrm{poly}}\nolimits(s)`$ time. The number of occurrences per old variable and the widths of the synchronization graphs are unrestricted. This works on both growing matched controls where uniform and absolute-weight signed dual estimators cost exponentially. It also works on growing connected YES and NO families with an increasing number of original variables at width two. [Literal positive contraction and estimator](../experiments/positive_wire_contraction_for_the_robust_row_mean.py) · [Signed ratio lower bound on the same inputs](signed-dual-samples-after-summing-the-four-row-checks.md)

## Positive sums through a gate

Summing the private variables of the bare or decorated printer gives the raw weight $`\rho^{H(x)}`$, where $H$ is the number of wrong parity rows and $`2^{-253}<\rho<2^{-252}`$. The common absolute native factor is $`2^{4s+1}A^s`$ for one four-sign orbit per parity row. Use $z$ for a variable positive wrong-row activity and return to $`z=\rho`$ for the physical query. Let $`Z(z)=\sum_x z^{H(x)}`$ and $`Z_0(z)`$ be the same raw partition restricted to assignments satisfying every clean row. The subscript refers to the syndrome of the clean rows, leaving all crossing quartets in the sum. [Exact original factors and normalized positive law](a-single-native-reprint-of-robust-matching-loss.md)

In the kernel of the clean rows every module has one common twin difference and three constant first-site values on its shores, of even sum. Differences agree at all seams of a logical wire. All wire differences and all six active first-site bits per gate are jointly free. Set the first-site bits of every hub and every passive gate attachment to zero. Set the other passive gate shore equal to its active bit. This realizes all choices with the actual identified names. The projection is linear and has constant fiber size. The six modules form the edges of a $`K_4`$ on the four crossing quartets. In each crossing its four discrepancy bits have odd weight. The sum of its three incident active bits selects between one and three errors. The map from six active bits to the four orientation bits has the even four-bit words as its image, with eight preimages per word. [Clean equations and numbered wires](exact-matching-repair-loss-on-synchronized-four-row-lifts.md) · [Gate truth table](boolean-gates-in-the-matching-errors-of-four-row-lifts.md)

Put $r=z^2$ and
```math
          E=1+6r^2+r^4,\qquad B=4r(1+r^2),\qquad q=B/E .
```
At fixed logical wire bits a gate contributes $8z^4 E$ or $8z^4 B$ after summing its six active bits, according as the preferred orientations have even or odd sum. In the clean sector these alternatives mean that the Boolean gate equation is satisfied or failed. In **every** nonempty clean syndrome coset they are still the only two alternatives. Take any representative raw word and add the clean kernel, so each crossing first acquires another even four-bit truth table. Its discrepancy table remains odd, with exactly one preferred orientation giving one error. The same even orientation sum applies. The preferred choice can change with the representative.

For example let $`d_C`$ be the dimension of the clean raw kernel and $W$ the number of distinct wire labels including the reference. Summing out the free common difference and the remaining clean coordinates gives the exact restricted partition
```math
 Z_0(z)=2^{d_C-(W-1)-3G}z^{4G} E^G
                \sum_{x\text{ old}}\prod_c A_c(x;q),\qquad
 A_c(x;q)=\sum_{\text{private bits of }c}q^{U_c}.
```
Here $`U_c`$ counts failed Boolean gates of clause $c$. Changing every difference together has no effect at an even crossing address, so logical bits can be taken relative to the reference. The power of two follows by fixing those $W-1$ bits and the $6G$ active bits, then including eight preimages per orientation word at each gate. All $`A_c`$ are positive tables on three original variables. Binary elimination on the numbered clean equations computes $`d_C`$ when the absolute scale is wanted.

## Price of all nonzero clean syndromes

Fix a representative with $k$ failed clean rows. Round each wire difference by the majority among its uniform-difference hubs as in the robust decoder. Translate the clean kernel's wire values by these rounded differences. Mark a gate if any of its side-five modules fails a clean row or any of its occurrences touches a mixed or minority hub.

A side-five module with an inhomogeneous difference has at least four mixed clean groups with two errors each. Uniform differences and a failed clean group give four errors in that group. On one wire, if $F$ is the number of mixed hubs, at most $`(1+4/(8-5\sqrt2))F\le(16/3)F`$ hubs are mixed or in the uniform minority. This is the published degree-eight multigraph majority inequality and uses the stated Margulis–Gabber–Galil spectral bound. The side-thirteen clean-module cut estimate gives at least 24 failed rows per mixed hub. Already 22 suffice since $`(16/3)/22<1/4`$. Each hub touches at most one gate occurrence. Gate-module and hub rows are disjoint. Consequently the number $b$ of marked gates satisfies $`4b\le k`$. Signed 69b88283 and c7fcb0a9 check the numbered gate and mixed hub estimates in Lean. Signed 31c7e171 checks the majority calculation under its explicit Poincaré premise. The positive coset sum in (1) has since been kernel-checked on both numbered printers, using a bijection between the full raw fibers. The thermal mean estimate below uses a further mathematical derivation. [Expander and local charges](exact-matching-repair-loss-on-synchronized-four-row-lifts.md) · [Numbered gate](../lean/RobustGate.lean) · [Mixed hub](../lean/RobustHub.lean) · [Wire majority](../lean/RobustWire.lean) · [Positive partition proof](lean-positive-partition-comparison-on-the-numbered-robust-lift.md)

On an unmarked gate the representative has consistent differences equal to its rounded wire values. Its six active first-site shifts add a vector of even total orientation, so they preserve the choice between $E$ and $B$. After the common wire translation its gate table agrees with the zero-syndrome table at **every** logical valuation. On a marked gate the ratio is at most $`E/B\le z^{-2}`$ for $`0\lt z<1`$. Indeed $E-B=(1-r)^4$, and $`4(1+r^2)-E=(1-r^2)(3+r^2)\ge0`$. The kernel multiplicity is common to all cosets. Thus the complete contribution of this syndrome to $Z(z)$ is at most $`z^{k-2b}Z_0(z)\le z^{k/2}Z_0(z)`$. Summing over all clean binary syndromes, even allowing unrealizable ones in the upper bound, proves
```math
                Z_0(z)\le Z(z)\le Z_0(z)(1+\sqrt z)^{s_C}, \qquad (1)
```
where $`s_C`$ counts the clean rows. This comparison permits an extensive number of defects. It does not require the probability of a completely clean word to approach one.

The same counting gives a pointwise refinement. In the representative itself the unmarked gates lose at least four rows plus two per failed rounded gate, and every marked gate loses at least four. The total number of failed rounded gates is at least the original loss $`V(\mathrm{dec}\,x)`$, since all gates of each clause are private apart from their input wires and the reference. Therefore
```math
                 H(x)\ge4G+2V(\mathrm{dec}\,x)+k/2. \qquad (2)
```
The original clean encoder attains $4G+2V(x)$ at every old assignment.

## Controlling the derivative without a phase assumption

Write $`f(b)=s^{-1}\log_2 Z(2^b)`$, $`f_0(b)=s^{-1}\log_2 Z_0(2^b)`$ and $`b=\log_2\rho`$ at the requested point. The true mean is $f'(b)$. By convexity and (1),
```math
 p\le f(b+1)-f(b)\le f_0(b+1)-f_0(b)+\log_2(1+\sqrt{2\rho}).
```
The last term is smaller than $`2^{-124}`$. It suffices to bound the *whole interval* of clean derivatives at $`z\in[\rho,2\rho]`$. Each such $r=z^2$ is below $`2^{-502}`$ and $`q\le4r<2^{-500}`$.

At fixed logical bits a satisfied gate has numbers $j=0,2,4$ of disfavored orientations, weighted by $1,6r^2,r^4$. Its mean $j$ is at most $16r^2$. A failed gate has mean at most $1+2r^2$. Across gates the conditional mean of $H$ is at most $4G+2U+32Gr^2$, where $U$ is the number of failed Boolean gates.

Fix an old assignment $x$ and a clause with $`g\le5`$ gates and ordinary loss $`a\in\{0,1\}`$. The first $g-1$ gate-failure flags determine every private wire, and the final gate output is fixed at the reference. The smallest possible number of flags is $a$. Propagating the designated gates attains it. When $a=0$ its multiplicity is one. When $a=1$ the single failed gate can occupy at most $g$ positions, with at most one private assignment per position. Every other term has at least one further power of $q$. Therefore
```math
 q^a\le A_c(x;q)\le q^a5^a(1+32q),\qquad
          \mathbb E[U_c\mid x]\le a+32gq .
```
For the mean bound, divide by a minimum term and count at most $2^g$ flag words with excess at most $g$. The old assignment has marginal proportional to $`\prod_c A_c(x;q)`$.

Write $n$ for the count of old variables and $`N_v`$ for the count of minimizing old assignments. Freezing one true literal from each of the $m-v$ satisfied clauses of a minimizer leaves only minimizers among the completions. Hence $`n-\log_2 N_v\le m-v`$. The old normalization is at least $`N_v q^v`$. Upper bound its binary logarithm by the entropy of the old marginal, at most $n$, plus the expected logarithm of its weight. With $`\lambda=-\log_2 q`$ this gives
```math
 (\lambda-\log_2 5)(\mathbb E V-v)
 \le n-\log_2 N_v+v\log_2 5 +m\log_2(1+32q)
 \le m+4v/3+64mq .
```
Here $`\log_25<7/3`$ and $`\lambda-\log_25>497`$. Combining the last two mean bounds, all terms proportional to $q$ or $r^2$ in the normalized row derivative total less than $`2^{-490}`$, using $`m\le G`$ and $`s\ge G`$. Equations (1), (2) and the secant now give the uniform interval
```math
 0\le p-\frac{4G+2v}{s}
 \le \frac{2(m+4v/3)}{497s}+2^{-123}. \qquad (3)
```

The actual row count matters at this precision. Each of the $6G$ gate-module occurrences has its own occupied side-thirteen hub with $`4\cdot13\cdot12=624`$ clean rows. Adding the $496G$ gate rows gives $`s\ge4240G`$. The compiler uses $G=2m+$ the number of positive literal occurrences. The all-zero old assignment fails only all-positive clauses, so $`G\ge2m+3v`$. It follows that $`(m+4v/3)/s\le1/8480`$. Taking the midpoint of (3) costs at most $`1/(497\cdot8480)+2^{-124}<2^{-22}`$. The estimator changes by $`(2+4/(3\cdot497))|\Delta v|/s`$ when its loss input changes. In particular
```math
 \frac{1}{497\cdot8480}+2^{-124}
 +\frac{2+4/(3\cdot497)}{2^{18}\,8480}<2^{-22}.
```
This proves the approximate-optimum version as well. The absolute sign and the scarcity of clean configurations play no role in the computation of $M$.

## Reading and solving the original clauses

The algorithm can start with the old source, or recover it up to renaming from the registered numbered print. Read the ordinary literal in the private-helper row of each five- or seven-row occurrence. The ensuing four ordinary forbidden corners give one signed parity row. Four even twin addresses then give a quartet. Union the three fiber names of each clean quartet. Each resulting class is one wire because every clean module and each wire's hub graph are connected and distinct wires share no clean fiber. In gate order the four crossings read $(R,R,z),(R,y,z),(x,R,z),(x,y,z)$. The first signing distinguishes AND from NAND. Each clause ends when the output becomes $R$. Its first conjunction supplies the first two false signals and its final conjunction the third. The preceding private negations identify which old literals are positive. These operations require no old solution, old variable names, or private pins. The parser uses the registered twin numbering and packet order. [Printed gates and hub construction](../experiments/robust_matching_repairs_on_four_row_lifts.py) · [Decoder and arithmetic](../experiments/positive_wire_contraction_for_the_robust_row_mean.py)

Eliminating old bits by minimum-sum table contraction along the supplied order returns $v$ and a minimizing word. Applied to the positive clause tables, ordinary sum-product elimination also gives the exact restricted pressure appearing in (1). Both procedures take $`2^{O(w)}\mathop{\mathrm{poly}}\nolimits(s)`$ bit operations at the fixed rational strengths, where $w$ is the largest residual neighborhood in the given old order. Reprinting a recovered clause sequence relabels old logical variables and preserves the numbered raw scopes: the occurrences acquire their first-use order from the same gate sequence, and hub sizes and links depend only on the occurrences. The previous encoder therefore lifts the recovered optimum to the actual raw names with $H=4G+2v$. The original two-sided decision threshold applies to the computed $M(v)$.

In computational terms, a uniform bounded-error quantum estimator at $`2^{-22}`$ on all registered inputs exists if and only if SAT is in BQP. For one direction use the earlier complete gap reduction. For the other, with a bounded-error SAT solver use binary search on the existence of an old word with at most $k$ failed clauses. Each query has a polynomial Boolean verifier and a polynomial SAT encoding. Amplifying the $`O(\log(m+1))`$ decisions gives the exact minimum with bounded total error and (3) supplies the estimator. The same two directions hold classically with bounded error, and with deterministic polynomial time. An unrestricted estimator or old-loss algorithm has yet to be constructed, so the project's implication under the external premise $`P=\mathrm{BQP}`$ remains open. [Gap reduction to the random row](the-precision-of-a-random-row-on-the-robust-parity-reprint.md)

## A deterministic estimator at unbounded original width

Collect all old clauses on the same three names into their eight-entry loss table. Its value at a corner is precisely the multiplicity of that forbidden corner. Subtract the minimum into a constant. Drop any coordinate across which all entries agree and collect equal remaining scopes. Processing arities three, two, one in decreasing order preserves the loss at **every** old word, also when lower-arity contributions from different scopes cancel into a constant. Build the incidence graph of the nonconstant tables and their essential variables. If this graph is planar there is a deterministic polynomial-time estimator to the original $`2^{-22}`$ tolerance, without a supplied order, optimum, or embedding. The bound is uniform at fixed tolerance and its worst-case constant is large. [Literal planar estimator](../experiments/planar_old_scopes_for_the_robust_row_mean.py)

In each connected component take breadth-first layers from a variable. Every table lies at an odd depth. Color its table level modulo $L$. The sum of table oscillations (maximum minus minimum) is at most $m$ because each original clause oscillates by one, and merging functions can only decrease the sum of their oscillations. Delete one least-weight color per component. Minimizing the rest and then rescoring the returned word yields a lower bound $l$ and attained upper bound $u$ with $`u-l\le m/L`$. The retained strips have a tree decomposition of width $O(L)$. In the planar decomposition with at most three vertices of each layer per bag, retain one strip and replace each table vertex in its bags by its at most three variables. The prior planar-band routine constructs this decomposition and backtracks the minimizing assignment. The layered-width result is due to Dujmović, Morin and Wood, published in 2017. [Planar-band proof and implementation](minimizing-native-fano-loss-on-planar-bands.md) · [Primary paper, Theorem 12](https://doi.org/10.1016/j.jctb.2017.05.006)

Use $(4G+2l)/s$ for the lower row bound and the right endpoint of (3) evaluated at $u$ for the upper. Refine by doubling $L$ until the interval has half-width less than $`2^{-22}`$. This occurs by $`L=2^{17}`$. In fact its half-width is
```math
 \frac{u-l}{s}+\frac{m+4u/3}{497s}+2^{-124}
 \le \frac{1}{497\cdot8480}+2^{-124}
      +\frac{1+4/(3\cdot497)}{2^{17}\,8480}<2^{-22}.
```
The last bound uses $`u-v\le u-l\le m/2^{17}`$ at the final period. The cost through an attained period $L$ is $`2^{O(L)}\mathop{\mathrm{poly}}\nolimits(s)`$. On a satisfiable input the resulting old word also has small true loss. Indeed the stopping test gives $`u-l<2^{-22}s`$, and $l=0$ on YES. Since $`s\le39920m`$, the encoded row word then has $`H-4G=2u<3m/16`$ and passes the sharper original reprint verifier. Every reported upper bound comes from scoring all clauses, including every deleted table.

For an explicit growing-width control take a square grid and a private third variable on each edge. Use four old clauses to charge exactly one for a wrong endpoint parity at either private value. Gauge-consistent signs give optimum zero. Adding two complete eight-corner packets per edge gives optimum two per edge on twenty old clauses per edge, hence a far-NO. The grouped essential incidence contains a subdivided square grid of unbounded treewidth. An original four-cycle with one inconsistent edge also gave optimum one. On these three numbered four-cycle prints the algorithm recovered old words attaining losses zero, one and eight, with the largest using 1,342,576 signed parity rows. Both grid promises were tested through side ten. A second family puts a nonconstant ternary table on every edge of a clique with a shared third name. Its cost depends only on the first endpoint. After collecting the unary costs the optimum is exact, even though the original incidence contains a subdivision of the clique. The alternating preferences at size twenty cost 90 of 760 old clauses. [Planar and nonplanar-input tests](../experiments/check_planar_old_scopes_for_the_robust_row_mean.py)

## Reproduction

~~~sh
python3 -B experiments/check_positive_wire_contraction_for_the_robust_row_mean.py
python3 -B experiments/check_signed_dual_samples_for_the_robust_parity_reprint.py
python3 -B experiments/check_planar_old_scopes_for_the_robust_row_mean.py
~~~

The planar suite uses NetworkX 3.6.1.

All 262,144 high-bit assignments across 4,096 possible crossing frames gave the two positive factors. The checker compared 64 local clause loss tables, 16 logical partitions and 223 physical syndrome slices on the actual numbered hubs, including 180 that changed a gate's truth table. Direct elimination produced 3,072 crossing words across three literal syndrome cosets, giving nine exact absolute partition checks including both native strengths. It verified 120 minimizer multiplicity bounds, 1,593,120 literal row comparisons between the matched prints and their decoded reprints, and recovered a complete original clause through 1,931,776 microscopic clauses across the two native printers. Growing width-two YES and NO inputs reached 955,840 signed rows. The large-input row intervals follow from the proof for the unpinned thermal law. [Exact numerical and literal checks](../experiments/check_positive_wire_contraction_for_the_robust_row_mean.py)
