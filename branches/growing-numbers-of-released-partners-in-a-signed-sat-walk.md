# Growing numbers of released partners in a signed SAT walk

[Releasing just the direction](what-direction-only-work-retains-across-many-signed-sat-walks.md) defeats the diagonal comparison. A separate spectral proof still suppresses passage for growing schedules with bounded changes of weight.

**On the typical noisy lift, even a growing number of fresh raw-partner releases leaves exponentially small native success in a positive power of the input size.** Fix $`1/5<\alpha<4/5`$, let $`\ell=\lfloor N^\alpha\rfloor`$ for $N$ exterior sites and take $k$ stages with
```math
 k\log N=o(\ell),\qquad \sum_{j=1}^k |t_j|=o(N\log N).
```
The ideal probability of a hit is at most $`\exp[-\Omega(\ell)]`$. In particular one may use $`N^\eta`$ releases for any fixed $`0<\eta<4/5`$ by choosing $`\alpha`$ above $`\eta`$. This is a rejection bound for the specified procedure. The general quantum witness question remains open.

Use the [same signed input and initialization](a-second-long-walk-after-releasing-the-signed-sat-arc.md#procedure-and-scope) as `a6a12c5bb`. Start with the available positive hot amplitudes at 2777 and the single phase $`\exp(i\pi E/4)`$ of the number $E$ of retained errors. A dephased start is included. Each stage freshly loads the lazy uniform redraw walk at 2777 or 2778, uses integer power $`t_j`$, and releases the **actual neighbor word**. Keep it in work, trace it or measure it. There is no return projection, direction recoding, row uncomputation or new marking phase. Classical schedules may use outcomes of work-only measurements, under the stated caps on every branch. Stop at the last site word or test a selected prefix. Include all paid outcomes, optimizing the original pivot and private bits on both numbered layouts.

The [original preparation and cost](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#scope-and-input-costs) applies. Reading and parsing the signs, obtaining the hot state, computing and erasing the phase test, each row load and controlled walk step, the work processing and the verifier all count. Impose polynomial clocks on both promises. The upper bound even grants the earlier syndrome repair, including the choice of any preimage. Add initialization and gate errors, exponentially small in $`\ell`$ at suitable polynomial precision on the joint typical event. Polynomially many attempts still have negligible success. No uniform claim is made for atypical inputs.

## Paying for the records

For one fixed schedule the [partner inequality](a-second-long-walk-after-releasing-the-signed-sat-arc.md#the-original-partner-permits-a-measured-comparison) gives
```math
 \rho_{\rm out}\preceq(N+1)\Delta\rho_{\rm out}
```
on the released site density, with $`\Delta`$ the site dephasing. This is uniform over input densities. A positive continuation therefore permits inserting dephasing after every power at total cost at most $`(N+1)^k`$. A final site read already includes it. The orthogonality here is of actual partner words. Merely storing the flipped index has no such guarantee.

Fixing an adaptive schedule first is legitimate. With the clock and temperature list fixed, dropping the corresponding work-only selections can only increase the joint hit mass. The selected operations act on already released work and commute past all remaining fixed site operations. The resulting effect on old work is bounded by identity even if it processes earlier records jointly. Sum over at most $`\exp[O(k\log N)]`$ schedules, including possible stop times. This handles all histories realizing one schedule together. With $`k=\lceil\log N\rceil`$ even the simple measured comparison alone can cost $`\exp[O(\log^2N)]`$, beyond the guarantee of a superpolynomial additive error.

After this comparison, each stage beyond the first starts on a mixture of computational words. Use the [banded spectral estimate](a-spectral-cutoff-for-the-public-walk-without-isolated-rows.md#moving-the-bound-to-the-full-energy) of `cc1214e8` on both cells. The first stage has the stated phased input. For every later word, conditioning on all sites outside the packed centers makes their excitation counts independent with probabilities at least $`w^{128}/(1+w^{128})`$ at weight $w$, as in [the diagonal case](a-second-long-walk-after-releasing-the-signed-sat-arc.md#the-original-partner-permits-a-measured-comparison). Thus for a fixed $`\delta>0`$ the incoming mass below $`\delta N`$ for $`H_w=2N(I-T_w^\dagger S T_w)`$ is exponentially small in $N$ at every step. No claim about a normalized low-probability selected trajectory is needed.

## A common frequency bound for all stages

Write $`u=H_w/N`$. Grant the [two-arc recursion and common cutoff principle](a-spectral-cutoff-for-the-public-walk-without-isolated-rows.md#one-cutoff-for-all-arc-outputs). For $`U^tT`$ the terms are $`T b_{1-t}(u)`$ and $`ST b_t(u)`$, where
```math
 b_t(u)=\frac{\sin(t\arccos(1-u/2))}{\sin(\arccos(1-u/2))}.
```
Use the same smooth cutoff $W$ in both coefficients, bounded between zero and one, supported in $`[\delta/2,3/2]`$ and equal to one on $`[\delta,1]`$. This replaces $`U^tT`$ by the contraction $`U^tT W(u)`$. The trace norm error is $`\exp[-\Omega(N)]`$ per step using the preceding incoming bound, by purifying the input. Telescope on the exact incoming states with contractive continuations. Truncating each stage separately at frequencies of order $`N+|t|`$ could cost order $k$ in physical time, so we need a different estimate.

Here is an explicit smooth cutoff argument. Convolve the indicator of $`[3\delta/4,5/4]`$ with centered uniform intervals of widths $`c j^{-6/5}`$, $`j\ge1`$, with sum less than $`\delta/4`$. Use $`0<\delta\le1/2`$. The convolution is defined by a convergent sum of independent translations. Put one derivative on each of the first $r$ boxes, each costing total variation two over its width. Convolution with the remaining boxes yields continuous derivatives with
```math
 \|W^{(r)}\|_\infty\le (2/c)^r(r!)^{6/5}.
```
On a fixed complex neighborhood of the support the angle is analytic with bounded derivative and denominator bounded away from zero. At real arguments and radius $h$ small the complex sine numerator on the circle has modulus at most $`\exp(C|t|h)`$. Cauchy's estimate with radius a small constant times $`\min(1,r/(1+|t|))`$ gives derivative bound $`(C'(r+1+|t|))^r`$ up to a constant for $`r\ge1`$. Order zero is uniformly bounded.

Extend both products periodically with period two. By Leibniz and $r$ integrations by parts, their Fourier coefficients at nonzero $n$ have modulus at most
```math
 C\left(\frac{C'(1+|t|+r^{6/5})}{|n|}\right)^r .
```
Choose $`r=\lfloor c' |n|^{5/6}\rfloor`$ with sufficiently small $`c'`$. The bound is $`C\exp(-c''|n|^{5/6})`$ past $`A(1+|t|)`$ for fixed large $A$. Inside this interval use the uniform bound. Consequently for some $`\sigma>0`$ the sum of absolute weights of both arc expansions, **including** the factor
```math
 \exp\!\left(\sigma (|n|-A(1+|t|))_+^{5/6}\right)
```
for each term, is $`O(1+|t|)`$.

To see how these weights enter probabilities, for a sum of maps $`\sum_d c_d L_d`$ bound its output density on a positive input $`\rho`$ by
```math
 \left(\sum_d|c_d|\right)\sum_d |c_d|L_d\rho L_d^\dagger .
```
Test a single vector and apply Cauchy–Schwarz. The bound passes through the measured stages by positivity. Thus we can pay $`\exp[O(k\log N)]`$ for all choices, with the weighted sum available in one copy. By subadditivity of the power $`5/6`$, terms with total excess frequency above $`N^{24/25}`$ contribute at most
```math
 \exp[O(k\log N)-\sigma N^{4/5}] .
```
For every remaining sequence the total absolute continuous evolution time is bounded by
```math
 \frac{\pi}{N}\left(A\sum_j(1+|t_j|)+N^{24/25}\right)=o(\log N).
```

## Which operations can reach a packed star

A term with a load $T$ followed by measurement dephases after its continuous evolution. A term with $`ST`$ also applies the ordinary lazy one-site update. Realize dephasing as a mixture of products of single-site sign characters. For the classical update fix its independent random choice of hold or updated site. A conditional redraw at that site is a channel on its bounded neighborhood. Use a unitary dilation with fresh work that stores the old local data as needed. This channel only has to implement the transition on the diagonal state in the mixture. After fixing all the choices we have continuous evolutions interleaved with on-site signs and at most $k$ selected local interventions. The choices of update locations are independent of the site values. We average over them with their probabilities.

Choose $`\ell`$ omitted pivots successively, with disjoint balls around their sixty-site sets. Work in the full incidence graph of bounded degree. For a small fixed $`\xi>0`$ with $`\alpha+\xi<4/5`$, use radius $`r=\lfloor c_0\log N\rfloor`$ with $`c_0`$ so small that each radius $`3r+20`$ ball has at most $`N^\xi`$ vertices. Forbid distance $`2r+10`$ from earlier centers and the intervention sites. At most $`O((k+\ell)N^\xi)=o(N)`$ stars are lost in addition to the retained ones. This choice is made for the analysis of each fixed comparison term. A single generator term meets at most one ball. All selected interventions are outside them.

Let $`F_p`$ be the integer loss at the packed star $p$ for a fixed translation and orientation, after best pivot and private completion. It takes values in $`\{0,\ldots,15\}`$. Write $`F=\sum_p F_p`$. Let $`U_0`$ be the evolution obtained by dropping all terms crossing a ball boundary, retaining the outside dynamics. It factors between each ball and the exterior. For the actual starting state the cut experiment obeys
```math
 \mathbb E_0 e^{-\lambda F}
 \le\exp\left[\ell(-2.8171\lambda+225\lambda^2/8)\right]+\exp[-\Omega_D(L)]
 \qquad (0<\lambda\le .01).
```

Indeed the [local parity extension](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#extending-the-flips-used-by-the-verifier) applies on the union of the balls enlarged by incident rows. Its proof needs only patch size $`o(L)`$, which holds here since $`L=\Omega(N^{4/5})`$. In detail the short expansion bound $`55j`$ for $j$ checks up to $`b=\Theta_D(L)`$ limits every short representation on the patch to its size divided by 55. Two such representations still add within the short range. The thicker hard-set proof costs $`2^{\varepsilon L+o(L)}(p_h/p_1)^b`$, exponentially small for sufficiently small fixed $`\varepsilon`$, with the same hot and thicker rates as in the parent. The integration of the boundary mixture therefore still has exponentially small error for **the entire patch**. Every even flip per packed star extends as before. The retained terms inside commute with it, while each sign pulse commutes up to a scalar. Conditional on the packed parities the averaged output is a product of uniform parity classes. Each has mean above 2.8171. Hoeffding's lemma gives the displayed moment for that product. Averaging the classes and charging the trace error proves the claim since the observable has norm at most one.

## A boundary term changes only one score

We need a multiplicative transfer of this moment. Write $`U_0(s)`$ for the cut evolution up to time $s$ and $`U(s)`$ for the complete one, parametrizing each segment by positive duration with the sign in the generator. Use the same instantaneous operations for both. For total duration $S$ write
```math
 A_p=U_0(S)^\dagger F_p U_0(S),\qquad A=\sum_p A_p,\qquad
 y(s)=U_0(s)^\dagger U(s)y(0).
```
Purify if necessary. The vector $y$ does not jump at the pulses. Its continuous derivative is a sum of skew operators $`B(s)`$ acting on $y$, one per dropped term, conjugated by $`U_0(s)`$. Each $`B(s)`$ commutes with $`A_q`$ at every ball except its own $p$. Moreover
```math
 \|[B(s),A_p]\|\le\epsilon_N=N^{-\omega(1)} .
```

For the last bound conjugate back to time $s$. The original boundary term faces the score propagated for the remaining interval by the internal ball evolution only. Remove the on-site pulses by a rotating frame. Supports and norms of time-dependent terms are unchanged. Use the time-dependent commutator iteration in [Nachtergaele, Sims and Young, proof of Theorem 3.1, equation 3.37](https://arxiv.org/pdf/1810.02428#page=22), continuing it before summing the distance dependence. Equivalently, on each segment commute the disjoint terms past the initial observable, absorb its homogeneous commutator by norm-preserving conjugation and integrate the remaining touching terms. Iteration follows a path of intersecting supports until reaching the boundary. The ordered time integrals are at most $`S^j/j!`$, also for piecewise constant controls. There are at most $`C_1C_2^j`$ such paths of length $j$, and reaching the boundary requires $`j\ge c_1 r-O(1)`$. The factorial tail is superpolynomially small since $`S=o(\log N)`$. No count of pulse times multiplies this estimate.

For a single $B$, absorb all other weights into $`v=e^{-\lambda(A-A_p)/2}y`$. Split $v$ into the sixteen eigenspaces of $`A_p`$, writing $`x_i=\|v_i\|`$, $`w_i=e^{-\lambda i}`$ and $`c_{ij}=\mathrm{Re}\langle v_i,B v_j\rangle`$. Skew symmetry gives $`c_{ij}=-c_{ji}`$. Off the diagonal the integral spacing between score values gives $`|c_{ij}|\le\epsilon_N x_i x_j`$ by the commutator bound. The contribution to the derivative of the whole moment is at most
```math
 2\sum_i w_i\sum_j c_{ij}
 =\sum_{i,j}(w_i-w_j)c_{ij}
 \le32\epsilon_N\sum_i w_i x_i^2
 =32\epsilon_N\langle y,e^{-\lambda A}y\rangle .
```
Here $`1/2\le w_i\le1`$. This is the important distinction from adding a small error to the probability of the entire event. Summing at most $N$ terms and integrating over $S$ gives a multiplicative factor $`\exp(o(1))`$. The moment at the end is the full expected exponential of the measured score.

## Price on the complete word

Take $`\lambda=10^{-5}`$. The probability of $`F\le2.815\ell`$ is at most $`\exp[-\Omega(\ell)]`$ by Markov and the moment comparison, since $`.0021\lambda>225\lambda^2/8`$ and $`\ell=o(L)`$. The $`2^{O(n_0)}`$ translations cost $`\exp[o(\ell)]`$ for $`n_0=O(N^{1/5})`$. This time the argument can pay separately for each translation.

Use the [actual recovery criterion](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#the-native-cutoff-including-repair) of strict loss below $`45P/16`$ at $`P=59522N`$ pivots. Permit $`10^{-8}m`$ changes of the retained syndrome, any preimage and $`N/200000`$ more edits. Some translate including the allowed orientation must already have full cost at most $`2.8135P`$. The mean on the available sampling population stays below 2.814, so a constant fraction of packings detect such a word. Divide by this constant. Sum with the frequency tail, clock and record factors, all absorbed by the exponential rate.

The proof uses a single initial phase and raw partner releases. It makes no claim for a growing number of coherent row uncomputations, where the diagonal domination is unavailable.

## Two replays

[The raw record computation](../experiments/growing_raw_partner_records_on_the_signed_sat_walk.py) at `bd8436fe3` iterates the [character calculation](a-second-long-walk-after-releasing-the-signed-sat-arc.md#measured-controls) on densities. For each outgoing character mean $g$, a sum of four matrices with coefficients $`1,g,g^2,1-g^2`$ keeps the incoming conditional variance. Forty-eight comparisons checked the entire density and diagonal domination against actual partner coordinates through eight releases. The 38,760- and 51,000-clause prints both give .4731877868 to displayed precision throughout 32 alternating stages of nine hot and fourteen cold steps. With 31 reversals and the coherent start the first sector falls from .94857322 at stage one to .27917617 at stage 32. The dephased control ends at .27618427 and ordinary classical scans at .95505415. The original propagation routine returns a zero-loss word on each print. These repeated-scope controls test probabilities outside the asymptotic geometry.

[The boundary computation](../experiments/the_first_boundary_term_in_a_signed_sat_patch.py) at `29d1ea332` has retained stars sharing site $u$ and an omitted tester meeting the first at $x$. In the parity basis of the 58 and 59 private retained sites the continuous generators have dimension 16. Put the first retained star inside the ball. Only the update at $u$ crosses. Conditional on one tester spectator configuration the exact loss is $`2+x`$. At cold time .91 the commutator norm is .03998557 and the operator norm change in this pulled-back score is .01731015. The complete data laws differ by .00168325 in total variation. The tester bit remains fair. Full and cut native passage, integrating over all spectator values, both give .516633368603 to the displayed accuracy. Forward and pulled-back probabilities were compared for all 46 total loss values, and 64 actual words were checked on the 1,710- and 2,250-clause layouts. This is a local calibration with two prescribed retained checks.

[OnePivotInAnExponentialMoment.speed](../lean/OnePivotInAnExponentialMoment.lean) at `ca8fd390a` verifies the summed skew rate under the scalar hypotheses, for any finite number of levels. Lean 4.19 with Mathlib and `lean --trust=0 lean/OnePivotInAnExponentialMoment.lean` reports only `propext`, `Classical.choice` and `Quot.sound`. The interaction picture, the spectral cutoff and the local parity comparisons are mathematical arguments outside that file.
