# Three pairs for the worst rank loss on orthogonal quantum questions

December 15, 2026. Family 885. I tested the [uniform two-question bound](the-worst-shared-rank-cost-for-two-maximally-entangled-questions.md) at `9115af1ba` with joint labels, unused slots and an independent radial calculation. Its unrestricted coefficient survives. Under the orthogonality restriction the worst coefficient is itself a maximum over at most **three pairs of planar vectors**. It lies between 1.3102 and 2.4191. The explicit maximizer remains open here.

## What is being priced

Two equiprobable maximally entangled questions in dimension $N$ require opposite answer parities. Local binary measurements have no communication. The resource bound $D$ counts the Schmidt rank of the shared pure prior, with arbitrary private workspace. Assume $N$ is a power of two. Let $A$ be the unrestricted supremum of bias, $`\beta_D`$ the optimum under the bound and $`H=\ln D`$. Use natural logarithms. The relative unitary has phases $`z_i`$ and half-chords $`c_{ij}=|z_i-z_j|/2`$. Orthogonality means $`\sum_i z_i=0`$.

Grant [the matched-coordinate bias](the-exact-price-of-a-quantum-xor-game-on-matched-coordinates.md#what-the-spectrum-tells-us) and [the joint-label comparison](when-the-three-copy-bound-is-attained-on-eight-names.md). I checked dimension bounds for quantum XOR games, coherent exchange, embezzlement, contact decompositions and conjugate diameters in normed planes. [Regev and Vidick, version 1, Claim 5.6](https://arxiv.org/pdf/1207.4939v1#page=27) already force growth of dimension for their family. Its parameter controls question size. That left the supremum over **all** power-of-two dimensions at each fixed rank as the test here. I use the [sine profile](the-worst-shared-rank-cost-for-two-maximally-entangled-questions.md#one-prior-for-all-the-rows) and the [logarithmic test of replicated spectra](the-sharp-error-of-returning-a-shared-entangled-pair.md#lower-bound-for-every-returned-pair). The [planar comparison](https://arxiv.org/pdf/0708.2900#page=31) concerns supporting directions. The additional requirements here are the weighted identity, a bias penalty and an exactly vanishing phase sum at dyadic frequencies. Priority remains open.

## Independent finite test

[The allocation check](../experiments/counting_all_matches_in_the_two_question_rank_bound.py) acts on the actual coefficient matrix by the two local observables, including their transpose convention. Fair signs on unused slots give zero there. With 14 names at one and 9 at each of the two conjugate phases in the parent, take prior amplitudes proportional to $`(8,5,4,3,2,1,1,1)`$. The cross swap gives 0.911641801. Adding 14 internal matches gives 0.916187023 with four unused labels. The internal contribution 0.004545223 is within the allowed 0.005194540. With one additional nonpaying match in the first group and three cross matches removed the same refund remains. For the opposite signs on one and 63 names, padding $`(4,1)`$ by a zero changes the squared mismatch and unmatched mass from $`(0.733436,0.970121)`$ to $`(0.748375,0.955182)`$. Their sum and the bias $`5/136`$ are unchanged.

For one opposite $b$ with $`D=b^k`$, grant the sorted replication reduction. The symmetrized index map $`j\mapsto\lceil j/b\rceil`$ has the following strictly positive eigenvector. At distance $l$ from its root use amplitude $`b^{-l/2}\sin((k+1-l)\theta)`$, with

```math
 (2\cos\theta-2/\sqrt b)\sin((k+1)\theta)\space
 =(1-1/b)\sin(k\theta),\qquad 0\lt\theta\lt\pi/(k+1).
```

The root equation follows from its self-loop and $`b-1`$ children. At every other node the sine addition formula works, with zero beyond the leaves. A root exists since the residual has positive derivative at zero and is negative at the right endpoint for $`b\gt1`$. Positivity gives the top score $`A\cos\theta`$ and uniqueness. For fixed $b$, rearranging gives

```math
 \cot((k+1)\theta)=\space
 -\frac{(b+1)\cos\theta-2\sqrt b}{(b-1)\sin\theta}.
```

Consequently $`\pi-(k+1)\theta=((\sqrt b+1)/(\sqrt b-1))\theta+O(\theta^3)`$. The scaled loss is

```math
 H^2(A-\beta_D)=\frac{A\pi^2}{2}\ln^2 b\space
 \left(1-\frac{4\sqrt b}{(\sqrt b-1)k}+O(k^{-2})\right).
```

At $`b=63`$ and $`k=10000`$ high-precision bisection gives 21.00145664121, compared with 21.00145663 from the parent floating-point eigensolver. At $`k=10^7`$ it gives 21.0110598181. This checks the scale and its approach independently of the eigenvalue routine.

## The charge on any number of strict pairs

Group repeated names into types of frequencies $`q_i`$. Choose positive prices $`t_i`$ with $`t_it_j\ge c_{ij}^2`$. Suppose that the types pair off and equality holds on each designated pair $`e=(i,j)`$ with $`q_it_i=q_jt_j=\lambda_e/2`$. Then $`A=\sum_e\lambda_e`$ by allocating every name uniformly to the opposite type in its pair. Assume strict inequality across all other pairs, with fixed maximum relative chord $`\rho\lt1`$. For this fixed game,

```math
 \lim_{D\to\infty} H^2(A-\beta_D)\space
 =2\pi^2\sum_e\lambda_e x_e^2,\qquad\space
 x_e=\tfrac12\ln(q_i/q_j). \qquad (1)
```

Here is the simultaneous converse. With prior probabilities $`p_r`$ put $`w_k^2=t_i p_r/N`$ for the joint label $k$ consisting of an actual name of type $i$ and prior index $r$. Pad by zeros if needed. Compress both Hermitian contractions to the question and prior supports. Their squared entry moduli have symmetric substochastic average $W$, since every compressed row has squared norm at most one. Write $`\gamma_{kl}=c_{ij}/\sqrt{t_i t_j}`$ for the types of the two names. The bias is at most $`\sum_{kl} W_{kl}\gamma_{kl}w_kw_l`$. Subtraction from $`\sum w_k^2=A`$ charges all unused slots and internal edges through

```math
 \sum_k(1-\sum_lW_{kl})w_k^2+\space
 \tfrac12\sum_{kl}W_{kl}\space
 \left((1-\gamma_{kl})(w_k^2+w_l^2)+\gamma_{kl}(w_k-w_l)^2\right).
```

For each designated pair take its cross block $M$ oriented once. On its two sides let $`P,Q`$ be the prior probabilities replicated uniformly $`a=Nq_i,b=Nq_j`$ times respectively. Order the types so $`a\le b`$. Define

```math
 S_e=\sum_{kl} M_{kl}(\sqrt{P_k}-\sqrt{Q_l})^2,\qquad\space
 Z_e=\sum_k P_k(1-\sum_lM_{kl})+\sum_l Q_l(1-\sum_k M_{kl}).
```

The preceding charge bounds the loss below by $`\sum_e(\lambda_e/2)(S_e+(1-\rho)Z_e)`$. An edge between different pairs has one endpoint charged to each. Each square is paid once. The corresponding upper construction swaps the replicated lists separately with the **same** prior, indexing occurrences by prior first. This gives loss $`O(H^{-2})`$ and the upper side of (1) by the sine estimate.

On any optimizing sequence we therefore have $`S_e,Z_e=O(H^{-2})`$ for each fixed positive pair mass. The [test in the parent converse](the-worst-shared-rank-cost-for-two-maximally-entangled-questions.md#two-groups-and-a-strict-price-difference) uses only these two estimates, the two marginal inequalities of $M$, and replication of one common probability law. In particular the cost to insert the missing comparison weights is $`O(HZ_e)`$, even when all of them came from matches to other pairs. It yields $`\liminf H^2S_e\ge\pi^2\ln^2(b/a)`$ for each pair. Summing proves (1). No rate uniform in $`1-\rho`$ is needed here.

For opposite signs alone $`x=|\ln(b/a)|/2`$ and $`A=1/\cosh x`$. The unrestricted coefficient from the parent is $`2\pi^2x^2/\cosh x`$ maximized at $`x\tanh x=2`$. I get $`x=2.0653381389747`$, ratio 62.2199867148 and coefficient 21.01128546647. The dyadic approximations are fixed before the rank limit.

## The orthogonal maximum

Take one, two or three real two-column matrices $`Y_e=[u_e,v_e]`$ of determinant one with weights $`\lambda_e\ge0`$. Require

```math
 \sum_e\lambda_e Y_eY_e^\top=I_2,\qquad\space
 |(Y_e^{-1}Y_f)_{ij}|\le1\quad\text{for every entry and pair}. \qquad (2)
```

Equivalently all cross determinants between columns have modulus at most one. Put $`s_e=\|u_e\|^2`$, $`r_e=\|v_e\|^2`$ and $`x_e=\frac12\ln(s_e/r_e)`$. Then

```math
 C_\perp:=\lim_{D\to\infty} H^2\sup_{N,U:\ \mathrm{Tr}\,U=0}(A-\beta_D)\space
 =\max_{(2)} 2\pi^2\sum_e\lambda_e x_e^2 . \qquad (3)
```

The feasible set is compact. Traces give $`L=\sum_e\lambda_e\le1`$. Testing the identity in a direction perpendicular to any column $u$, using its rotation of the same length, gives $`\|u\|^2\le2L`$. Unit determinant also gives $`\|u\|^2\ge1/2`$. The one-pair case has zero objective.

### Uniform upper bound before taking a limit

Here is an independent reduction for the value bound, allowing exact spectral data. Round phases to $`B=O(H^8)`$ bins at error $`O(H^{-8})`$. Round their cumulative counts to multiples of $`N/m`$, with $m$ the smaller of $N$ and a power of two of order $`H^{16}`$. When $`m=N`$ use the exact counts. Otherwise the changed fraction is at most $`B/m`$. Use a common permutation of the Schmidt names. The input vector errors are $`O(H^{-4})`$ by orthogonality of the names. This controls every bias in either direction by twice that order, including the best one with a prior. The new average phase is $`O(H^{-8})`$. On the new game the Bell factor of dimension $`N/m`$ can be ignored for a lower bound on achieved bias and supplied from the unrestricted prior to compare the suprema. Thus we need only approximate the reduced optimum from below. This argument imposes no circuit claim.

Choose an exact optimal row allocation $P$ and exact prices $t$ on the reduced list as in [the allocation formula](the-worst-shared-rank-cost-for-two-maximally-entangled-questions.md#reducing-the-question-size-before-spending-rank). Denote this list's optimum by $`A_0`$. Round the row probabilities to multiples of $`1/K`$ with coordinate errors at most $`1/K`$, using the parent's $K$ of order $`H^{32}`$. The normalized total absolute error is $`\delta\le m/K=O(H^{-16})`$. By Cauchy on the square roots the unweighted bias changes by at most $`2\sqrt\delta`$. With prior rank $K$ times the largest power of two at most $`D/K`$, the parent sine estimate charges, after scaling by $`H^2`$,

```math
 \frac{\pi^2}{2m}\sum_{ij}c_{ij}F(P_{ij},P_{ji})+o(1),\qquad\space
 F(p,q)=\sqrt{pq}\ln^2(p/q),
```

where $`F=0`$ at a zero coordinate. Indeed all nonzero rounded log ratios are $`O(\ln H)`$, so the $`O((H-O(\ln H))^{-3/2})`$ cell error and replacing the profile length by $H$ in the squared estimate cost $`o(1)`$ uniformly. To replace the rounded entries by the exact ones, note that $F$ on the unit square is Hölder of exponent $`1/3`$. Its first partial derivative is bounded by $`Cp^{-2/3}`$ in the interior since powers dominate squared logarithms, and likewise in the other variable. Integrate to the endpoints. By homogeneity each difference is bounded by a constant times the sum of all four arguments to power $`2/3`$ times the sum of the absolute changes to power $`1/3`$. Hölder across entries gives total normalized error $`O(\delta^{1/3})`$. This avoids a lower cutoff on the true probabilities.

Write $`z_i=\exp(\mathrm i\theta_i)`$ and $`y_i=(\cos(\theta_i/2),\sin(\theta_i/2))^\top/\sqrt{t_i}`$. All prices are positive. Indeed $`t_i A_0\ge m^{-1}\sum_j c_{ij}^2\ge1/2-o(1)`$ and $`A_0\le1`$. Equality of allocation and price implies, on each active edge,

```math
 t_iP_{ij}=t_jP_{ji},\qquad\space
 t_it_j=c_{ij}^2.
```

This follows termwise by the arithmetic-geometric mean inequality and also excludes a one-sided active edge. Put $`Y_e=[y_i,y_j]`$ with a harmless column sign chosen for determinant one, and $`\lambda_e=2t_iP_{ij}/m`$ for each unordered active edge. All relative entries obey (2) by feasibility of the other prices. Also

```math
 \sum_e\lambda_e Y_eY_e^\top\space
 =\frac2m\sum_i t_i y_i y_i^\top=I_2+O(H^{-8}).
```

The scaled leading term is exactly $`2\pi^2\sum_e\lambda_e x_e^2`$. Maximize this linear expression over nonnegative weights keeping the displayed matrix **fixed**, without keeping the original marginal equations. The feasible weights are bounded by the trace. A maximizing point needs at most three positive weights because real symmetric two-by-two matrices have dimension three. A dependence preserving the sum matrix can be followed in a nondecreasing direction to the first vanishing weight. This relaxation can only increase the objective. The column lengths stay bounded above and away from zero as before. Along any sequence for the upper limit, select a subsequence with fixed support size and converging matrices and weights. The limit satisfies (2). This proves the upper side of (3) uniformly, including dimensions much larger than the prior rank.

### Attaining the relaxation with exact orthogonality

Drop zero weights. Equalities across different pairs in (2) could let a finite strategy avoid the cost in (1). The following perturbation makes all such inequalities strict while retaining a limit of the same objective.

First apply a common determinant-one map taking the first matrix to the identity. Reorder the two columns and change their signs, preserving determinant one, so that each matrix becomes $`[s,Jn]`$ with $J$ the positive quarter turn and $`s,n`$ in the closed first quadrant. Indeed, writing its columns as $`(a,b),(-c,d)`$ gives $`ad+bc=1`$. Both terms are nonnegative by the entry bound. A joint sign choice makes $`a,d`$ nonnegative and a quarter turn on the column indices if needed makes all four nonnegative. This also handles zero products. Merge identical pairs by adding their weights. Reversing or negating columns as above leaves the squared log ratio unchanged after the common map is undone.

The records obey $`s_i\cdot n_i=1`$ and $`0\le s_i\cdot n_j\le1`$. The first pair consists of two copies of the first coordinate vector in this notation. Include two copies of the second coordinate vector as an auxiliary record for bounding coordinates. A real pair equal to it merely repeats the first frame up to signed interchange, so merge that weight into the first beforehand.

For $`\epsilon\gt0`$ replace the two vectors of each record by

```math
 \frac{s_i+\epsilon n_i}{\sqrt{1+\epsilon X_i+\epsilon^2}},\qquad\space
 \frac{n_i+\epsilon s_i}{\sqrt{1+\epsilon X_i+\epsilon^2}},\qquad\space
 X_i=\|s_i\|^2+\|n_i\|^2.
```

The self-dot stays one. For distinct records put $`Z=s_i\cdot s_j+n_i\cdot n_j`$. The squared denominator of a cross dot minus its squared numerator is at least

```math
 \epsilon(1+\epsilon^2)(X_i+X_j-2Z)+\epsilon^2(X_iX_j-Z^2)\gt0.
```

The first term uses distinctness and the second Cauchy. Both axis records stay fixed, so both coordinates of every other perturbed vector are strictly below one. Determinants of two vectors of the same kind then have modulus below one as well. Remove the auxiliary record and undo the original common map. For $`M=\sum_e\lambda_e Y_eY_e^\top`$ on these perturbed matrices, apply the common map $`(\det M)^{1/4} M^{-1/2}`$ and divide the masses by $`\sqrt{\det M}`$. This restores (2), preserves strictness between different frames, and tends to the original data up to the stated identifications.

Give each column $y$ in pair $e$ the phase $`(y_1+\mathrm i y_2)^2/\|y\|^2`$, frequency $`q=\lambda_e\|y\|^2/2`$ and price $`1/\|y\|^2`$. Equation (2) makes the frequencies sum to one with phase mean zero. The half-chord divided by the geometric mean price is the absolute determinant of the two columns. Thus the designated prices bind exactly and all other edges have strict slack.

With at least two distinct frames, no two columns have the same line. Indeed two parallel columns in different frames would force one of the cross determinants to have modulus at least one by comparison of their lengths. Choose two phases linearly independent over the reals. Round the positive frequencies to a common dyadic denominator preserving total mass. Adjust just the chosen two angles to restore mean zero. The derivative in those angles has independent columns $`\mathrm i q_jz_j`$, so the inverse function theorem supplies corrections tending to zero. Recompute the price on each paired type $i$ as $`c_{ij}\sqrt{q_j/q_i}`$. This keeps **every** designated equality, with strict slack elsewhere by continuity for this fixed perturbation. Repetition according to the new counts gives actual power-of-two games. Apply (1) first to each fixed game. Then send the frequency errors and finally the perturbation to zero. The resulting lower limit is at least every objective in (3). One pair alone gives zero and needs no perturbation. This completes the converse.

## Numerical bracket with analytic bounds

For a lower bound put $a$ names at one, $b$ at minus one and $c$ each at two conjugate phases of real part $`u=(b-a)/(2c)`$. This gives zero sum. Write $`r=b/a`$ and take $`1\lt r\lt4`$. Pair the opposite signs and pair the conjugates. The prices are $`\sqrt r,1/\sqrt r`$ and $`\sqrt{1-u^2}`$ twice. The strongest cross test is

```math
 (1+u)/2\lt\sqrt{1-u^2}/\sqrt r,\qquad\space
 0\lt u\lt(4-r)/(4+r).
```

The second interval ensures the first inequality. Equation (1) gives $`\pi^2\sqrt{ab}\ln^2(r)/(a+b+2c)`$. For example $`a=25,b=63,c=84`$ gives 1.307035378. For fixed interior parameters approximate the frequencies with dyadic ones, keeping the two conjugate counts equal and updating $u$. Approach the upper endpoint of its interval only after taking the fixed-game lower bounds. This gives

```math
 C_\perp\ge\max_{1\lt r\lt4}\frac{\pi^2(4-r)\ln^2r}{6\sqrt r}\space
 =1.310220875\ldots .
```

The maximum solves $`4(4-r)=(4+r)\ln r`$.

For the upper bound put $`D_{ef}`$ equal to half the difference of the squared row lengths of $`Y_e^{-1}Y_f`$. The inverse has entries of the same absolute sizes in another order. Writing the matrix as $`\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)`$ and $`p=ad,q=-bc`$, we have $`p,q\ge0`$ and $`p+q=1`$. Thus

```math
 D_{ef}^2+D_{fe}^2\space
 =\tfrac12((a^2-d^2)^2+(b^2-c^2)^2)\space
 \le\tfrac12((1-p^2)^2+(1-q^2)^2)\space
 =\tfrac12+p^2q^2\le9/16.
```

For example $`(1-p^2)^2-(a^2-d^2)^2=(1-a^4)(1-d^4)`$. Conjugating (2) by $`Y_e^{-1}`$ gives $`\sum_f\lambda_f D_{ef}=(r_e-s_e)/2`$. Since $`s_e r_e\ge1`$, we have $`|x_e|\le|\sinh x_e|\le|r_e-s_e|/2`$. Apply Cauchy without the zero diagonal. This gives

```math
 \begin{aligned}\space
 \sum_e\lambda_e x_e^2\space
 &\le\sum_e\lambda_e(L-\lambda_e)\sum_{f\ne e}\lambda_f D_{ef}^2\\[0pt]
 &\le\frac9{16}\sum_{e\lt f}\lambda_e\lambda_f(L-\min(\lambda_e,\lambda_f))\space
 \le\frac4{27}L^3 .\space
 \end{aligned}
```

For the last estimate sort the masses divided by $L$ as $`a\ge b\ge c`$, padding by zeros. The sum after division by $`L^3`$ is $`ab(1-b)+c(1-c)^2\le(1-c)^2(1+3c)/4\le64/243`$. Also $`1+x_e^2/2\le\cosh x_e\le(s_e+r_e)/2`$. Taking the trace in (2) therefore gives $`\sum_e\lambda_e x_e^2\le2(1-L)`$. The increasing and decreasing bounds meet at $`4L^3/27=2(1-L)`$, giving $`C_\perp\le 2.419031021`$ after multiplying by $`2\pi^2`$ and rounding upward.

For rational checks of the bracket take $`3.14159265358\lt\pi\lt3.14159265360`$, obtainable from $`16\arctan(1/5)-4\arctan(1/239)`$ with ten terms and the alternating error. At $`r=2.50587`$ bound $`\sqrt r`$ above by 1.582993998726 and $`\ln r`$ below by the first 25 terms of $`2\sum_{k\ge0}((r-1)/(r+1))^{2k+1}/(2k+1)`$. Substitution gives a lower bound above 1.310220875. The meeting point has $`L\gt0.93872522843`$ by substitution into the cubic. Thus $`4(1-L)\pi^2\lt2.419031021`$.

## Controls and scope

[The second check](../experiments/restoring_the_zero_phase_mean_on_three_active_pairs.py) starts with contacts sharing a vector or a normal. Across 192 perturbed lists it restores mean zero by the triangle rule after rounding to 44 bits, checks both price equalities on each pair and finds largest relative cross value 0.999879601. These are floating-point controls. A compressed count check uses $`N=D^2`$ with prior budgets of 1,024, 4,096 and 65,536 bits. At the last size the reduced dimension has exponent 261 and the allocation denominator exponent 521, leaving 65,015 prior bits for the sine profile. It counts both directions of each frequency stratum. Counting only one in my draft halved the log moment and failed the control.

[The two frame inequalities](../lean/TwoActiveFramesOfHalfChords.lean) `TwoActiveFrames.twoFrames` and `TwoActiveFrames.supportThree` and [strict separation](../lean/StrictnessBetweenActivePhasePairs.lean) `ActivePhasePairs.strict` passed Lean 4.19.0 with `--trust=0 -DwarningAsError=true` and only `propext`, `Classical.choice` and `Quot.sound`. The limit and realizability arguments are mathematical. The estimate concerns two equiprobable maximally entangled questions and a finite prior. It neither needs a compiler for the variational converse nor gives a complexity class conclusion.
