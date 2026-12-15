# Converting joint report work to a phase on growing signed inputs

**Result.** In the [signed preparation comparison](preparing-a-signed-witness-from-the-failure-pattern-alone.md#which-operation-sees-the-controls), take any number of targets, with a unique accepted word. Measure raw success before amplifying or conditioning. Given a vector-work preparation of success $P$, the following comparisons hold.

* With unrestricted tables one sign per report achieves at least $`P/K_G^2`$, where $`K_G`$ is the real Grothendieck constant.
* For a product of supplied one-qubit tables, a single shared qubit preserves every sector weight. Three classical fair bits choose a scalar preparation with mean success at least $P/4$ in the ideal gates. This works in polynomial time in the local tables and requested bit precision, including the mixer, once the word has been found. On products of the [strict nine-row example](testing-retained-work-on-the-full-failure-report-for-two-targets.md) it competes with **optimal joint** work. Restricting to a separate scalar phase in each group can instead incur an exponential relative loss.
* For both sides of the amplitude supplied by efficiently contractible tensor trains, a phase and mixer preserve inverse-polynomial raw success even if the work has exponentially many coordinates. This comparison charges access to the normalized sector rows. It does not grant their availability from an arbitrary circuit.

All three use a known satisfying word for the output operation. Its cost is separate. The concrete signed lists here already have a cheap direct solver. None of the results gives a producer on general SAT inputs.

## The rectangular comparison

There are $T$ target strings $x$ and $C$ strings $u$ on the remaining controls. The circuit starts uniformly, computes the full failure vector $`Y(u,x)`$ of the original signed clauses and writes a unit work vector $`f(Y)`$ including phase, with scratch erased. Equal reports must give identical vectors. A scalar rule can write just a phase. The mixer commutes with the individual target flips. Thus after Hadamards on the targets it has a block for each label $s$. The final test checks every signed clause on the measured word.

Write $H$ for the normalized Walsh operator on the targets, leaving all other registers unchanged. Put

```math
 X_{ux}=\frac{f(Y(u,x))}{\sqrt{TC}},
 \qquad p_s=\sum_u\lVert (HX)_{us}\rVert^2,
 \qquad (HX)_{us}=\sqrt{p_s}\,\mu_{us} h_{us}.
```

Each vector $`h_{us}`$ has unit length. The numbers $`\mu_{us}`$ are nonnegative with $`\sum_u\mu_{us}^2=1`$. Fill unused directions arbitrarily. Set $`Z_{us}=\mu_{us}h_{us}/\sqrt{T}`$. Use real inner products after separating the real and imaginary parts. The [sector argument](testing-retained-work-on-the-full-failure-report-for-two-targets.md#which-probability-is-optimized) gives a sharp amplitude for this first operation,

```math
 a=\langle Z,HX\rangle
  =\frac1{\sqrt{T}}\sum_s\sqrt{p_s}\ge\sqrt P.
```

For a scalar table $`\alpha(Y)`$ and phases $`\beta_{us}`$, replace $f,h$ by these two tables in $X,Z$. The resulting complex pairing, conjugate on the $Z$ side, is exactly a verified amplitude. In block $s$, first apply the conjugate of $`\beta_{us}`$ on each $u$. Then map the column of $`\mu_{us}`$ to the control portion of the satisfying word and include the sign of the character $s$ on its target portion. The final Hadamards give the stated pairing. In particular, for arbitrary scalar choices there is no need to recompute the sector lengths of their resulting state.

To see the unrestricted bound, aggregate a real matrix with columns indexed by reports and rows by $`(u,s)`$. For each $`(u,s,x)`$ add

```math
 \frac{(-1)^{s\cdot x}\mu_{us}}{T\sqrt{TC}}
```

to the column $`Y(u,x)`$ in that row. Its bilinear value with unit vectors $h,f$ is $a$. Apply [Braverman, Makarychev, Makarychev and Naor, version 3, equation 1 and Theorem 1.1](https://arxiv.org/pdf/1103.6161v3#page=1) to get two sign families of value at least $`a/K_G`$. The amplitude calculation converts these signs to the first claim. This is an existence comparison. Even constructing that matrix may take exponential time. The [signed source fit](signed-source-fit.md) also uses a real rectangular comparison, for spin energies rather than verified amplitudes.

## Exact compression for products of qubits

In disjoint groups let the first operations be local unit vectors in $`\mathbb C^2`$. They need only access their own reports. The natural product uses one qubit per group. Interpret the two complex entries $`(z_1,z_2)`$ of each local vector as a quaternion $`z_1+z_2{\bf j}`$. Multiply the quaternions in group order instead of tensoring the states. Use this unit product as the joint first operation.

Individual tensor overlaps need not be preserved. On two copies of the signed nine-row print, the pairs of local addresses $`(0,0)`$ and $`(8,9)`$ give real tensor inner product $-1/3$ and quaternion inner product $1/3$. Averaging sixteen common coordinate signs on the second argument restored the overlap. The actual Walsh calculation avoids random signs altogether.

Indeed the first state has product normalization, and each local Walsh matrix is real. Multiplication distributes over the local sums **in their original order**. Its norm multiplies, by the four-square identity, also reviewed in [Baez, section 2 on normed division algebras](https://arxiv.org/pdf/math/0105155v4). For every fixed string of controls and sectors, the new Walsh vector is the quaternion product of the local Walsh vectors. Its norm equals the tensor norm exactly. The sector probabilities, the conditional control columns and the normalized directions therefore combine as

```math
 p_s=\prod_i p^{(i)}_{s_i},\qquad
 \mu_{us}=\prod_i\mu^{(i)}_{u_i s_i},\qquad
 h_{us}=\prod_i h^{(i)}_{u_i s_i}.
```

The last product is ordered, with the other two giving an admissible choice even in sectors of zero mass. Right multiplication by the conjugate of the normalized quaternion is complex linear under this convention. It sends that direction to one. Preparing the first vector from one also uses right multiplication. Both operations are controlled single-qubit unitaries. Applying the inverse of each local conditional column preparation finishes the control erasure.

For a scalar replacement, choose a single coordinate of the quaternion viewed in $`\mathbb C^2`$, the same on both sides. Every entry $z$ of the chosen coordinate is in the unit disk. Write it as an average of two phases

```math
 \frac{z}{|z|}\left(|z|\pm i\sqrt{1-|z|^2}\right),
```

using $`\pm i`$ at zero. Choose one sign on the first side, shared across its reports, and an independent sign on the second side, shared across its rows. Conditional on the coordinate, the mean verified amplitude is the pairing for that coordinate since the two signs are independent. Averaging uniformly over the two coordinates gives $`a/2`$. The average squared modulus is at least $`a^2/4`$. No choice depends on which measured word will be observed. Each seed gives a genuine scalar phase with a fixed mixer, even when the seed is revealed before the attempt.

### Why the benchmark is joint

For one nine-clause cell the coherent optimum has probabilities $`p^*=(45,17,17,17)/96`$. Set $`t_s=1/\sqrt{p_s^*}`$. The constant label has the smallest weight and all others the same weight. The proved minimum constant mass therefore maximizes $`\sum_s t_s p_s`$ at the displayed optimum. For a cell where all four labels can be made uniform use the same rule with the uniform optimum.

In each case the linear objective on the real Gram matrix of report vectors has positive semidefinite coefficient matrix. It is a positively weighted sum of outer products of rows of the Walsh transformation grouped by report. Tensoring independent groups tensors these coefficient matrices exactly, including repeated report labels. Use [the positive semidefinite product rule](testing-when-scalar-phases-suffice-for-independent-signed-reports.md#joint-retained-work) with the identity as strictly feasible correlation matrix. Equivalently tensor the optimal diagonal majorants, which are positive semidefinite. Thus the product weights bound every joint preparation by the product of local weighted optima. Cauchy gives

```math
 \left(\sum_s\sqrt{p_s}\right)^2
 \le\left(\sum_s t_s p_s\right)\left(\sum_s1/t_s\right)
```

for these product weights, with equality on the product probabilities. This proves joint optimality. On $m$ nine-row groups a product of scalar phases is bounded by $`0.94742^m`$, even with a joint mixer, since the sector probabilities factor. The joint optimum is $`((66+2\sqrt{765})/128)^m`$. Its own exponential decrease is important. The fourfold comparison is relative.

## Arbitrary work dimension with supplied tensor trains

Here is a different transfer when a product of qubits is unavailable. Use the same real pairing, with both vector families in the same real coordinate system. The sufficient input is as follows.

1. A known accepted word and an integer $`\ell\ge0`$ with $`a^2\ge 2^{-\ell}`$.
2. Given a report, a reversible evaluator for a tensor train representing its unit vector $f$. Given $`(u,s)`$, an evaluator for the train for $`h_{us}`$. The train has $d$ modes, of sizes $`n_i`$, and its entry at an index string is the product of the corresponding slices of $d$ matrices with outer dimensions one. Mode order and coordinate indexing agree on both sides. Charge the description, contraction, precision and any preprocessing for these evaluators.
3. A reversible conditional preparation, given $s$, of the normalized column $`\mu_{\cdot s}`$ from the prescribed control word. It must fix the phase coherently across sectors. Its inverse is needed for the mixer.

This also works with another supplied unit row in each sector in place of the aligned row, if the resulting **real** pairing obeys the same positive lower bound. One source is the inverse of a supplied mixer applied to a specified successful output, including the target sign and a specified final work state. In this case one must bound the amplitude on that output. A large total over many unknown work states alone gives no such guarantee.

A useful sufficient representation supplies for each $s$ a train for the full unit row on controls and work, already realified with real and imaginary parts as one extra mode. Fixing controls and normalizing yields the needed direction. A prefix norm obtained by contracting two copies gives the sum of squared amplitudes under that prefix. Its two child ratios prepare each successive control bit by a nonnegative rotation. Zero prefixes require no ratio. If cores are polynomial-length rational entries, use a common denominator per core. Denominators then multiply, and numerator bit length grows by the sum of local bit lengths plus the logarithm of the number of summands. Squared norms, tests for zero and the ratios have polynomial bit length. Signed local products can instead use fixed algebraic constants with a polynomial precision algorithm.

### The same random projection on both sides

Use

```math
 k=\ell+12,\qquad B=\sqrt{24k},\qquad r=\max(1,(d-1)k).
```

Draw a tensor train $W$ with independent fair signs in every core, all internal ranks $r$, and total scale $`r^{-(d-1)/2}`$. Write $`L(v)=\langle W,v\rangle`$. Orthogonality of distinct index paths under independent signs gives $`\mathbb E L(v)L(w)=\langle v,w\rangle`$. In the squared expansion two paths survive exactly when all the mode and rank indices agree. The number of paths cancels the scale squared.

Grant [Bujanović, Kressner and Olić, preprint version 1, Theorem 5](https://arxiv.org/pdf/2606.15679v1#page=7) for Gaussian tensor trains. Unequal mode sizes can be padded for the theorem, with unused slices omitted. For the same normalization replacing one Gaussian entry by a sign cannot increase any even moment. Conditional on all other entries the linear statistic is affine in the changed entry. In its even power only even terms survive averaging, every coefficient is nonnegative and every Gaussian even moment is at least the corresponding sign moment. Replace entries one at a time. Thus for any real unit vector $v$,

```math
 \mathbb E L(v)^{2k}
 \le (2k-1)!!\,\exp(k^2(d-1)/r)
 \le (2e k)^k.
```

This source changes the cost comparison. Clifford matrices could give exact multiplication in a larger dimension, but their matrix size can be exponential in the local real dimension. The moment bound applies directly to a vector with an efficient tensor contraction, including a nonproduct one.

Clip $`L(v)`$ at magnitude $B$ to get $`D(v)`$. For every unit input the mean squared change is bounded by

```math
 \frac{\mathbb E L(v)^{2k}}{B^{2k-2}}
 \le 24k\,4^{-k}\le a^2/1024.
```

The last inequality uses $`24(\ell+12)\le4\cdot 2^{\ell+12}`$. Replace the vectors in $X,Z$ by $L$ of the respective vectors, and call the resulting scalar arrays $`X_L,Z_L`$. Use the analogous notation with $D$. Before clipping each array has expected squared norm one. Clipping cannot increase either norm, and the expected squared norm of each change is at most $`a^2/1024`$ because the squared row weights on each side sum to one. Therefore

```math
 \mathbb E\langle Z_D,HX_D\rangle
 \ge a-2a/32.
```

Indeed start from the exact expected pairing by isotropy. Change one side and then the other using Cauchy in the random seed and the array entries together. Orthogonality of $H$ is essential. Summing absolute entrywise errors instead can pay for exponentially many labels.

Split $`D/B`$ into two phases on each side with the same rule as before. Independently choosing the two signs realizes the clipped pairing divided by $`B^2`$ in expectation. Allow total synthesis and arithmetic loss in the amplitude of at most $`2^{-\ell/2}/(4B^2)`$. The expected real amplitude is still at least $`a/(2B^2)`$. A whole attempt including all random choices and actual verification therefore succeeds with probability at least

```math
 \frac{a^2}{4(24k)^2}.
```

The [Lean calculation](../lean/RoundingSharedReports.lean) checks the quaternion norm after a pair of Walsh sums, the identity for averaging two choices on each side, the even-term comparison, the clipping budget and the final error arithmetic. The isotropy argument, use of the external moment theorem, Cauchy estimates and quantum implementation are outside the formalization.

### Cost of the maps

The sign train uses $`\sum_i n_i r_{i-1}r_i`$ random bits with $`r_0=r_d=1`$ and all internal sizes $r$, plus the two phase choices. They are chosen once for the entire attempt. If a supplied train has bond at most $b$, the paired contraction uses at most $`O(\sum_i n_i r^2 b^2)`$ scalar operations by contracting one slice pair at a time. No ambient vector is expanded. The procedure uses one clean evaluation of the reported failures by scanning the signed clauses, the train evaluator on that report, the phase and the inverse computations. The mixer uses Hadamards on the targets, one clean evaluation of the other phase from the label and controls, the inverse conditional column preparation and the signed Hadamards for the desired target word. All scratch is returned. Reversing uses the same seed, reversed operations and conjugate phases. A verification scan charges all original clauses and pins, including all failures.

For rational train cores, exact contractions before square roots use the common-denominator argument above. Approximating the clipped real value to error $`O(\delta^2)`$ suffices for phase error $`O(\delta)`$ because square root is half-Hölder. In the qubit product variant compute the complex value to error $`O(\delta^2)`$, project back to the unit disk and use its own argument when nonzero. At a numerical zero choose the two opposite phases. Only the mean needs to approximate the desired complex number, so no continuity of the chosen argument at zero is required. The product of unit quaternions accumulates local norm errors additively when rounded back to unit length. Angle evaluation, dyadic phase gates and their inverses require polynomial cost in the input bit length and $`\log(1/\delta)`$ with these representations. Use exact Boolean controls, retain the first phase as a function of the report alone, and allocate total error by the sum of individual operator norm errors as in the [earlier synthesis](preparing-a-signed-witness-from-the-failure-pattern-alone.md#cost-and-checks). One may take an additional linear number of precision bits in the number of targets to protect even a success floor $`1/T`$ in the aligned case. Finite gate approximations to a diagonal phase can equivalently be charged as perturbations of the ideal scalar circuit.

An explicit list of local qubit tables, controls and target assignments suffices for the product variant. Each local normalized control vector costs polynomial time in the local table by summing its Walsh rows and using the same prefix construction. The product mixer needs one such preparation per group. For arbitrary succinct formulas neither the accepted word nor these evaluations and normalized rows come for free. Postponing work to an unpriced mixer would leave the computation unresolved.

## Original signed controls

The [checker](../experiments/rounding_joint_report_work_to_one_phase_on_growing_signed_inputs.py) uses actual groups of five consecutive sites, the first two targets in each. The nine-row groups use the earlier shuffled signed templates. The thirteen-row group uses the six monitors on the remaining three sites as before and seven clauses on both targets and the last control. The latter exclude each of the seven undesired triples separately. Every site is forced. Their full ordered failure report determines the target bits $x,y$ on **all** inputs. Use the two-component vector $`i^y|x\rangle`$ as its first table. For every label the local squared norm in the quarter-scaled Walsh transform is $1/4$. A single bent scalar phase already attains certainty on such a group alone. The tensor work in the comparator nevertheless has an actual orthogonal component for each value of the first target in each such group.

The checker finds the word by scanning all $32$ assignments per group against its signed clauses. It independently marks the original product words on small inputs. For four target orientations it tests the normalized quaternion erasure, all eight scalar maps and their inverses, and rejection on conflicting target pins. The following are unconditioned verified probabilities. The order of the groups matters for the eight scalar choices.

| Clauses per group, in order | Joint optimum | Scalar mean | Best of eight |
|---|---:|---:|---:|
| 9, 9 | 0.898308057262 | 0.418745326232 | 0.642524121944 |
| 9, 13 | 0.947791146436 | 0.947791146436 | 0.947791146436 |
| 13, 13 | 1 | 0.5 | 0.5 |
| 13, 13, 9 | 0.947791146436 | 0.947791146436 | 0.947791146436 |

For a growing control put $m$ thirteen-row groups before one nine-row group. Its optimal probability stays constant although the product work has $`2^{m+1}`$ coordinates. The checker also computes each scalar amplitude by a signed sum. In a thirteen-row group the first vector is a signed quaternion coordinate. The normalized direction after the Walsh transform has all four entries of magnitude $1/2$. Both products stay in the group of eight signed coordinates and sixteen half-integral unit quaternions. This closure follows directly by multiplication, or by checking the finite table. The first vector stays a signed coordinate. Store one signed path count for each of at most $`8\cdot24`$ pairs. Sum over four target strings and four labels, multiplying by their Walsh sign. Summing out the eight controls and their uniform column leaves normalization $1/8$ per such group. The last group uses the explicit nine-row table. This contracts the actual output amplitude on the unique verified word.

The signed recurrence matches all eight complex amplitudes of the full 15-site test. At $m=128$, on 645 sites and 1,673 clauses, 64 nonzero pairs give mean success $0.947791146436$. At $m=129$, on 650 sites and 1,686 clauses, 16 nonzero pairs give $0.774608221505$. Counts are exact, the final phase sums numerical. These are contracted returns. The direct classical reader remains linear in the number of groups.

All $256$ fair-sign assignments of two rank-two cores gave identity covariance. A product unit vector and a correlated unit vector gave fourth moments $3.5$ and $2.5$ against upper bound six. For two nine-row groups the checker also runs four rank-thirteen sign trains with both the proved clipping level and a smaller level that actually clips. It checks the four phase choices against their amplitude average and reverses every circuit. These finite seeds check the implementation. The success bound uses the full seed distribution.

Run `python3 experiments/rounding_joint_report_work_to_one_phase_on_growing_signed_inputs.py` with NumPy and NetworkX. The signed archive passed, including the six named Lean 4.19 calculations at trust zero with standard axioms.
