# A second score can restore hot overlap in a signed SAT walk

**Repeating the public score still gives negligible passage. Reversing it can return half the mass to the hot state.** The return concerns an intermediate spectral test. A word read directly from the hot state has negligible chance of passing the original SAT comparison on this family.

## The two calls

Grant the [typical noisy lift and hot preparation](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#scope-and-input-costs) at `f0b54f490`. For $N$ exterior bits and $`P=59522N`$ full pivots, the public signed cost is $`E(x)=|Ax+h|`$ on the $m$ retained 60-site checks. Use the same thinning, pruning and target noise. Put
```math
 a=3124503/134217728,\qquad b=780069/33554432,\qquad
 \psi_a(x)\propto a^{E(x)/2},\qquad V=\exp(i\pi E/4).
```
Begin with $`V\psi_a`$. At either weight $`w\in\{a,b\}`$ use the lazy uniform one-site heat bath, its square-root row load $`T_w`$, arc swap $S$ and
```math
 U_w=S(2T_wT_w^\dagger-I),\qquad
 T_w^\dagger ST_w=I-H_w/(2N),\qquad H_w=\sum_i (I-B_{w,i}),
```
where the $`B_{w,i}`$ are the symmetric conditional redraw projectors. Apply $`U_w^{t_1}T_w`$. Use either [direction coordinates or the specified public reflection](a-second-long-walk-after-releasing-the-signed-sat-arc.md#releasing-one-direction) to unload the row. Release that work, keeping every outcome. On the site register compute $E$ again, apply $`V^p`$, erase the computation, then with fresh work apply $`U_v^{t_2}T_v`$ at either weight $v$. Read the site including every last arc. The omitted call $`p=0`$ is covered by `a6a12c5bb`.

Let both integer powers have magnitude $`o(N\log N)`$. The joint chance of native passage is $`N^{-\omega(1)}`$ for ideal operations in the following cases.

- Repeat the phase, $`p=1`$, at either destination.
- Reverse it, $`p=-1`$, at the cold destination $`v=b`$.
- Reverse it at the hot destination $`v=a`$, with $`|t_1|=\Theta(N)`$. More generally take $`t_1\ne0`$, $`R=\max(1,|t_1|/N,N/|t_1|)=O(\log N)`$ and $`R|t_2|=o(N\log N)`$.
- At either sign of the second phase, dephase the start in the word basis or completely dephase the site register at release. These cases need only the original two length bounds.

The result holds on the joint typical event described below. It includes stops before verification, complete clean and failure costs, and classical choices of the second operation from measured first work among polynomially many admitted settings. For each setting drop the work-only selection in positive order and sum the bounds. A flagged successful run counts at its joint mass. Stopping at the hot state, the first output or just after the second mark is covered by the [single scan](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md). The unload and both diagonal marks leave site probabilities unchanged when all work is counted.

Charge receipt of the print, both cost calls and their inverses, generation and erasure of the hot auxiliary data, each load and walk operation, both releases and original verification. All have polynomial caps on both promises. Add the hot preparation and gate synthesis errors, negligible at suitable polynomial bit precision on this event. Polynomial repetitions preserve the bound. We give the output the benefit of the earlier repair test regardless of its search cost. No cold state or solution is provided.

## Two finite components

In addition to linearly many [isolated retained rows](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#isolated-rows-at-the-two-true-weights), use linearly many components of two rows meeting in one site. Indeed the full intersection graph has degree $`d_0=60(3571320-1)`$ by linearity. Each edge survives as an isolated pair if just its endpoints are sampled in their combined closed neighborhoods. At sample fraction tending to $`\alpha=1.04/59522`$ this has limiting lower bound $`\alpha^2(1-\alpha)^{2d_0}`$. Both survive pruning. Exchanging two choices changes the count by $`O(d_0^2)`$. The same without-replacement concentration gives the assertion except for probability $`\exp[-\Omega_{d_0}(N)]`$. This asymptotic density can be extremely small. Neither prescribed sign is needed.

On an isolated check use the uniform correct and incorrect parity directions. Write
```math
 g_x=(1,\sqrt x)/\sqrt{1+x},\qquad e_x=(\sqrt x,-1)/\sqrt{1+x},
 \qquad \zeta=(1+i)/\sqrt2,\qquad J=\mathrm{diag}(1,\zeta).
```
The initial vector is $`Jg_a`$ and the energy on this plane is $`60e_we_w^\top`$. In the first Fourier reduction we need the physical evolution $`e^{isH_w}`$ at real times $s$. The norm of its excited coordinate stays fixed at $`q(w,a)`$, where
```math
 q(w,x)=\sqrt{\frac{w+x-\sqrt{2wx}}{(1+w)(1+x)}}.
```
Reaching the cold ground line after either second mark would require a preimage $`J^{-p}g_b`$, with excited norm $`q(w,b)`$. Decomposing the evolved vector along this line and its perpendicular shows the latter norm is at least $`q(w,a)-q(w,b)\gt 0.000036`$ at both first weights. This bound is uniform in time.

### Two rows distinguish a repeated phase

Now let the destination be hot. In the two-row component the initial amplitudes are constant within each of the four sectors, and the symmetric sector amplitudes remain symmetric. The two private groups of 59 updates act on single parities as above. The common site redraws between opposite corners of each diagonal, with the conditional squared weights. On the symmetric subspace its excited projector is along $`(w|00\rangle-|11\rangle)/\sqrt{1+w^2}`$. The other excited direction on that site is antisymmetric. In the orthogonal complement of $`g_w\otimes g_w`$ in the symmetric subspace use the basis
```math
 (g_w\otimes e_w+e_w\otimes g_w)/\sqrt2,\qquad e_w\otimes e_w.
```
The resulting two-dimensional energy and its eigenvalues are
```math
 M=\mathrm{diag}(59,118)+jj^\top,\qquad
 j=(\sqrt{2w},w-1)^\top/\sqrt{1+w^2},\qquad
 \lambda_\pm=89\pm\sqrt{900-118w/(1+w^2)}.
```
Put $`f=\sqrt{a/w}`$ and divide all amplitudes by the nonzero ground coordinate in the first bath. For the single check the excited ratio is $`\sqrt w\,d`$. On two checks the excited coordinates are $z$, where
```math
 d=\frac{1-f\zeta}{1+wf\zeta},\qquad z=(\sqrt{2w}\,d,wd^2)^\top .
```
Both amplitudes $`c_+,c_-`$ of $z$ in a real orthonormal eigenbasis are nonzero since the ratio of its coordinates is nonreal.

For $`p=1`$ the required preimages have the conjugate ratios. Thus a simultaneous return requires the phases $`x=e^{60is}`$ and $`y_\pm=e^{is\lambda_\pm}`$ to satisfy
```math
 x d=\bar d,\qquad y_\pm c_\pm=\bar c_\pm,\qquad x^{89}=(y_+ y_-)^{30}.
```
The last equality follows from $`60\cdot89=178\cdot30`$. The determinant of $`z,Mz`$ is a nonzero real multiple of $`c_+c_-`$. Direct expansion gives
```math
 \det[z,Mz]=\frac{\sqrt2\,w^{3/2}}{1+w^2}D,\qquad
 D=(w-1)(2d^2-wd^4)+(60(1+w^2)-4w)d^3.
```
Consequently $`\bar d^{89}D^{30}-d^{89}\bar D^{30}`$ would vanish.

Reduce modulo 89. Send $`i,\sqrt2,\sqrt{a/b}`$ to $`55,64,62`$, respectively. Conjugation changes the sign of $i$ **before** this substitution. It is legitimate to reduce a cleared identity in these generators. The positive rationals $`a/b`$ and $`2a/b`$ have nonsquare numerators in lowest terms, so $`\sqrt{a/b}`$ is outside $`\mathbb Q(\sqrt2)`$, and $i$ is outside their real field. Hence reduction to degree at most one in each root is unique. Only the displayed rational denominators and the invertible denominators for $`d,\bar d`$ are needed.

| First cell | $w$ | $d$ | $D$ | $`\bar d`$ | $`\bar D`$ | Difference |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 2777 | 55 | 77 | 51 | 44 | 58 | 45 |
| 2778 | 87 | 57 | 7 | 37 | 27 | 69 |

Neither residue vanishes. On the compact set of unit phases satisfying just the clock relation, the larger of the two component distances from the respective required lines therefore has a strictly positive minimum. This argument also rules out arbitrarily close simultaneous returns.

### Reversing the score

For $`p=-1`$ both desired ratios are the original ratios. On the pair, write $`\pi_0,\pi_+,\pi_-`$ for the three strictly positive probabilities on the energies and $`\lambda_0=0`$. The squared distance from the required line before marking equals
```math
 \sum_{j\lt k}\pi_j\pi_k|e^{is\lambda_j}-e^{is\lambda_k}|^2 .
```
It vanishes at zero. Elsewhere the distance is at least $`c\min(|s|,1/(1+|s|))`$ for a fixed $`c\gt0`$. Both radicals in the eigenvalue formula, one for each choice of $w$, are irrational by their reduced numerators. In particular the ratio of the two positive eigenvalues is irrational. For large $`|s|`$, round $`s\lambda_\pm/(2\pi)`$ to integers $`n_\pm`$. The nonzero number $`n_+\lambda_{-}-n_-\lambda_{+}`$ has magnitude at most a constant times the larger phase deviation from one. Its product with the quadratic conjugate is a nonzero rational of bounded denominator. The conjugate is $`O(1+|s|)`$, proving the bound for large times. Use linear growth at zero and compactness on the remaining interval.

## The two powers and the verifier

Apply the [first spectral cutoff](a-spectral-cutoff-for-the-public-walk-without-isolated-rows.md#one-cutoff-for-all-arc-outputs) to the phased input at $w$. Recall the two arc coefficients $`b_{1-t},b_t`$, respectively multiplying $`T_w,ST_w`$, with
```math
 b_t(u)=\frac{\sin(t\theta(u))}{\sin\theta(u)},\qquad
 \theta(u)=\arccos(1-u/2),\qquad u=H_w/N.
```
Use a smooth common cutoff supported away from zero and equal to one on the surviving spectrum through one. The [release expansion](a-second-long-walk-after-releasing-the-signed-sat-arc.md#releasing-one-direction) gives a sum of second inputs
```math
 V^p L e^{isH_w}V\psi_a,\qquad |s|=o(\log N).
```
Here $L$ is a contraction on $`O(\log^2 N)`$ sites. The sum of absolute coefficients over all work labels is polynomial, with negligible discarded norm. On untouched isolated components, the state before $L$ is a product across components. The second mark preserves that product. If the component distance is at least $`\epsilon`$ for one of the two types, linearly many independent components have positive second energy with probability at least $`\epsilon^2`$ each, with a constant positive energy gap. The untouched complement carries mass at most one and its positive energy commutes with theirs. By the binomial lower tail, mass below $`c_1\epsilon^2 N`$ is at most $`\exp[-\Omega(\epsilon^2 N)]`$ for sufficiently small fixed $`c_1`$. This does not divide by the probability of a return flag.

For the fixed positive separations above, the second Fourier cutoff now applies directly. A dephased start instead has a full-rank density of fixed minimum eigenvalue on each isolated check, preserved under both phase calls and the first local evolution. Complete word dephasing in the middle removes the second phase, and the [measured comparison](a-second-long-walk-after-releasing-the-signed-sat-arc.md#the-original-partner-permits-a-measured-comparison) applies. Indeed summing a site-controlled change of work basis leaves that diagonal unchanged.

For the hot reversal under the stated bound on $R$, narrow the first Fourier expansion to frequencies $k$ with $`c_2|t_1|\le |k|\le C_2|t_1|`$. On a fixed period the physical time is a constant multiple of $`k/N`$. Off this range the phases of the two sine expansions have derivatives bounded away from zero after normalization by $`|t_1|+|k|`$, since $`1/2\le\theta'\le C`$ on the cutoff and $`|t_1|\ge N/R`$. Repeated integration by parts gives negligible total omitted norm. Thus the pair distance is at least $`c_3/R`$ for every retained term. Cut off the second energy below $`\delta_N N`$, with $`\delta_N=c_4/R^2`$ small enough for the preceding tail.

For clarity, use a fixed smooth transition rescaled to $`[\delta_N/2,\delta_N]`$ and a fixed upper cutoff between 1 and $`3/2`$. On this support $`\theta'=O(R)`$, and the amplitude and every fixed derivative of the amplitude and angle have at most polylogarithmic growth. Retain
```math
 |k|\le C_3 R (|t_2|+\sqrt N).
```
Outside, the Fourier phase divided by $`|k|`$ has derivative bounded away from zero and all fixed higher derivatives bounded by powers of $`\log N`$. Each fixed number $j$ of integrations gives a bound $`C_j(\log N)^{C'_j}|k|^{-j}`$. Hence the tail is negligible and the retained coefficients have polynomial total absolute value. Physical times stay $`o(\log N)`$ by the clock hypothesis. The common cutoff on both arcs charges the excluded edge once by isometry. This does not bound a sublinear first power followed by an arbitrary long second one.

Use the [original packed verifier test](a-second-long-walk-after-releasing-the-signed-sat-arc.md#the-final-event) on each resulting short-time term. The last swap costs at most one bit. On either numbered layout allow optimizing every pivot and private bit, changing $`10^{-8}m`$ syndrome positions, taking any preimage and making $`N/200000`$ further edits. Strict loss below $`45P/16`$ requires a translate of cost at most $`2.8135P`$. A constant fraction of the packings of $`\lfloor N^{1/3}\rfloor`$ separated omitted stars detect some such translate at mean at most 2.815. Exclude the neighborhoods of $L$ when choosing each term's packing. These remove $`o(N)`$ stars.

Pull back the union of those passing tests through the second evolution truncated to radius $`c_5\log N`$. The second mark enlarges support by just one incident layer, since it is a commuting product on retained rows. Its conjugation preserves positivity. Thus the resulting contraction $O$ still commutes with the distant $L$, giving $`L^\dagger O L\preceq O`$. Discard $L$ in the bound. Truncate the first evolution similarly, taking $`c_5`$ small enough that the total patch including incident stars has size at most $`N^{1/2}`$. The [local even flips](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#extending-the-flips-used-by-the-verifier) preserve all visible retained parities. They therefore commute with the new mark as well as the truncated evolutions. The same averaging gives independent uniform strings within packed parities, up to negligible error for the entire test. The mean optimized loss for each parity exceeds 2.8171. The exponential tail pays for all $`2^{O(N^{1/5})}`$ translations before the locality error is added. Summing the projected norms with polynomial absolute coefficients proves the passage bounds.

## A genuine return when the first scan is short

Take $`p=-1`$, destination $a$, and $`|t_1|=o(N)`$. After either coherent release and the inverse mark, **all but negligible joint mass lies below** $`C(|t_1|+\log^2N)`$ in $`H_a`$, for a sufficiently large constant $C$. Thus a fixed positive spectral cutoff would discard almost the entire input.

Indeed, use the exact two-arc recurrence without a spectral cutoff. Each polynomial $`b_j`$ in the discriminant obeys the Chebyshev recurrence, and the discriminant is a sum of bounded local contractions of total absolute weight at most $`3/2`$. Expand the two coefficients, then use the previous polylogarithmic release truncation. Every term has the form $`V^{-1}OV\psi_a`$ with $O$ supported on $`O(J_0)`$ sites and $`\|O\|\le1`$, where $`J_0=|t_1|+\lceil\log^2N\rceil`$. The coefficient sum is at most $`\exp(O(J_0))`$. Conjugating $O$ by the marks increases its support by a constant factor.

This uses the local high-energy estimate of [Arad, Kuwahara and Landau, Theorem 2.1](https://arxiv.org/pdf/1406.3898). Directly, write $`Y=V^{-1}OV`$. Since $`H_a\psi_a=0`$, the vector $`H_a^{J_0}Y\psi_a`$ equals the $`J_0`$-fold nested commutator applied to $`\psi_a`$. Each new term must touch the support so far, giving at most $`C_6J_0`$ choices per step and a factor two in norm. The high-energy projection above $`CJ_0`$ then has norm at most $`(2C_6/C)^{J_0}`$. Choosing $C$ after the coefficient bound pays for every outcome.

For a concrete ground return use the clean flag and take $`t_1`$ uniformly from $`\lfloor N^{1/3}\rfloor`$ through twice that integer. The unconditioned clean ground mass just after the second mark is
```math
 \left|\langle V\psi_a,\cos(t_1\theta(H_w/N))V\psi_a\rangle\right|^2 .
```
Its average tends to $`1/2`$. Here are details justifying the concentration used in this conclusion.

For any bounded list of retained parity coordinates, their hot joint law differs from independent errors of probability $`a/(1+a)`$ by $`\exp[-\Omega(L_0)]`$, where $`L_0=\Omega(N^{4/5})`$ denotes replication. To see this, use the [thicker hard set comparison](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#the-hot-law-on-a-small-patch). For a sublist, its parity character averages to zero on the affine solution unless its row sum lies in the hard span. If all sublist rows are hard, the error character equals one. Otherwise such a representation would yield a nonempty dependence after adjoining the bounded list. Short expansion forbids a short dependence. The thicker set plus these rows has nullity at most $`\eta L_0+O(1)`$ except on the same bad event. Thinning independently kills all these possible long dependences except for exponentially small probability, by the same union bound with $`\eta`$ sufficiently small. Hence the character mean is the probability of keeping the whole sublist, up to that error. Fourier inversion proves the claim.

Under $`V\psi_a`$, the ratio of a flipped amplitude to the original is a bounded function of the incident errors. The same is true of each local redraw term applied to the vector and divided pointwise by it. Two terms with disjoint incident row lists thus have exponentially small covariance by the character calculation. There are only $`O(N)`$ remaining ordered pairs. Consequently the variance of $`H_w`$ is $`O(N)`$. Its mean divided by $N$ lies in $`[c_7,1]`$ by the isolated components. The secant slope of $`\theta`$ from any such mean to any point in $`[0,1]`$ is uniformly bounded. Replacing the spectral argument by that mean costs $`O(t_1/\sqrt N)=o(1)`$. The average squared cosine at the mean tends to $`1/2`$ by the geometric sum since its angle stays away from zero and $`\pi`$.

The ground part remains stationary after loading the hot bath. Its own verified norm is negligible. The complementary amplitude and interference still matter. If $`|t_1|+|t_2|=o(N)`$, both powers together can change only $`o(N)`$ sites, within the slack of the original edit estimate. Projecting onto a hit therefore needs initial mass within that enlarged edit ball, which is negligible. For a long second hot walk outside the proved clock range the final probability is unresolved.

## Two finite comparisons

[The computation](../experiments/reversing_the_score_before_a_second_sat_walk.py) at `f4fb9739b` checks the rational gaps, radicals, residues and both generators. Full word amplitudes through five sites agree with the character calculation on 144 release records within $`10^{-11}`$. On a three-site path, use nine steps then fourteen steps at hot weight. The last two columns test zero errors and include the actual joint branch probabilities.

| Second operation | Ground with clean flag | Direction hit | Clean hit | Failed hit |
| --- | ---: | ---: | ---: | ---: |
| Reverse | .977578 | .929896 | .931241 | .009182 |
| Omit | .974123 | .933155 | .928372 | .008564 |
| Repeat | .927240 | .900658 | .886379 | .009192 |
| Dephase | .451385 | .585175 | .577133 | .008042 |

The [two numbered restrictions](what-a-fixed-site-walk-can-read-on-a-signed-sat-restriction.md) use 38,760 and 51,000 clauses. With 31 reversals, 61 hot steps and 122 cold steps, the direction readout has first-sector probabilities .874105, .916237 and .887295 under reversal, omission and repetition. All give .473188 native passage to six places, as do dephasing, direct measurement, stopping after the first scan and ordinary classical propagation of the heat bath. The clean and failed contributions are .461298 and .011890. The public signed propagation reader returns zero loss on both prints. The four sector prices on these finite repeated scopes differ by less than $`2\cdot10^{-13}`$, so the control can reveal a large spectral difference without a useful change in passage. It is outside the growing theorem.

[TwoScoreRevivals](../lean/TwoScoreRevivals.lean) at `2ea658a8d` checks the clock identity, eigenframe determinant identity, root substitutions and both modular differences. Lean 4.19 with Mathlib and `lean --trust=0 lean/TwoScoreRevivals.lean` reports only `propext` and `Quot.sound`. The specialization from algebraic numbers and the walk estimates remain mathematical arguments outside Lean.
