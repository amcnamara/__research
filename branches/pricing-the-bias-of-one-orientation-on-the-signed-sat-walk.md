# Pricing the bias of one orientation on the signed SAT walk

**A phase for the optimized loss in just one orientation does produce local bias. Its verified passage after a single cold power of length $`o(N\log N)`$ is still smaller than every inverse polynomial** on the typical noisy signed lift. The proof uses the law of the actual thinning and noise. A sign chosen independently at each retained check by an adversary would need a different argument.

## Experiment

Use the [positive hot start and original verifier](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#scope-and-input-costs) at `f0b54f490`. Recover $`P=59522N`$ pivots on $N$ sites with $`D=3571320`$ occurrences per site, half in each polarity. At a pivot, each of the two banks consists of fifteen pairs. In literal false bits $w$, let $`F(w)`$ be the smaller number of pairs with both bits one in a bank, after optimizing the pivot. This is the exact original loss with private bits completed. Start with the positive amplitudes proportional to $`a^{E(x)/2}`$ for received error count $E$, with hot and cold weights
```math
 a=3124503/134217728,\qquad b=780069/33554432 .
```
Before the cold load apply the product of $`f(w)=\exp(i\theta F(w))`$ over **all** pivots. One may even choose a common unit-modulus table invariant under bank exchange, permutations of pairs inside either bank and exchange of their ends. Retained pivots can have their own common table for each of the two intrinsic target values. The tables may depend on the whole print. There is no additional independent site phase.

Use the uniform lazy redraw with row load $T$, arc reversal $S$, walk $`S(2TT^\dagger-I)`$ and first-register output. Count every work outcome. Charge parsing, the [hot preparation with work erased](surviving-signed-sockets-at-the-last-noisy-sat-cell.md), reversible evaluation and uncomputation of the full score, phase synthesis, every load and reflection, and completion and scoring on the original numbered clauses. These costs have polynomial caps on both promises with efficiently produced tables. The upper bound grants arbitrary tables in the stated class and adds total initialization and implementation error, negligible at the registered precision on the joint typical event. No cold sample or successful word is supplied.

Choose $`M=\lceil1.04N\rceil`$ pivots uniformly without replacement and prune all selected rows touching any selected degree above 128. Write $m$ for the remaining number. In the [actual signed equations](near-square-noisy-parity-subsystems-on-the-complete-signed-sat-lift.md), the clean target is one plus half the signed sum modulo two, hence one plus the number of negations modulo two. The error of a retained row tests
```math
 \sum_i w_i\not\equiv 1+e\pmod 2,\qquad \Pr(e=1)=1/1025
```
with independent reversals. All sixty literal bits may simultaneously be complemented without changing that row's error.

Grant the [spectral reduction at unequal weights](a-spectral-cutoff-for-the-public-walk-without-isolated-rows.md) and the [two-arc comparison](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#why-a-long-discrete-power-is-covered). They allow arbitrary diagonal start phases. It suffices to bound the repaired hit uniformly after continuous evolution $`e^{isH}`$ for $`|s|=o(\log N)`$, where $`H=2N(I-T^\dagger S T)`$ sums the complements of the symmetric one-site conditional projectors. Allow one extra site change for arc reversal.

## Bias on a fixed retained neighborhood

The [previous argument](entropy-after-one-quantum-phase-per-signed-sat-pivot.md) applies to a complement-even retained phase with real omitted coherences. The new phase has one-contact coherence
```math
 \lambda=\mathbb E_z f(0,z)\overline{f(1,z)}
 =1-r+r e^{-i\theta},\qquad
 r=16450166124840233/2^{56}.
```
Here $z$ is uniform. The increment $`\Delta=F(1,z)-F(0,z)`$ is one exactly when the mate is false and the other fourteen pairs in this bank have fewer failures than the fifteen in the opposite bank. Thus $`r=\Pr(\Delta=1)`$. For the signed count, the three nonfailure patterns of a pair have parity sum minus one. Consequently
```math
 2^{59}\mathbb E_z(-1)^{|z|}\Delta
 =-\sum_{0\le i\lt j\le15}\binom{14}{i}\binom{15}{j}(-1)^{29-i-j}
 =-40116600.
```
Site balance makes the product of all linear centering rotations a scalar for a single common table. It does not make the centered retained table complement-even.

Take an isolated retained row in the free tree, with no other retained neighbors at any of its sixty sites. Such a local pattern has positive limiting probability, though very small. Use that row's literal coordinates, $`Z_i=(-1)^{w_i}`$, and put $`l=|\lambda|`$. At one contact $i$ the outside product is $`l^{D-2}\bar\lambda`$, with one fewer same-sign occurrence than opposite. Writing $`X_i`$ for bit flip, the row generator is
```math
 H=30I-\kappa\sum_j X_j+(-1)^e\beta\prod_j Z_j,\qquad
 \kappa=\frac{\sqrt b}{1+b},\quad \beta=30\frac{1-b}{1+b}.
```
The initial root mean and first derivative vanish since the bit is fair and its reduced coherence is real. The double commutator gives second derivative
```math
 -4(-1)^e\kappa\beta\left\langle X_i\prod_{j\ne i}Z_j\right\rangle,\quad
 \left\langle X_i\prod_{j\ne i}Z_j\right\rangle
 =\frac{2\sqrt a}{1+a}l^{D-2}(1-2r)(\cos\theta-1)\mathbb E_z(-1)^{|z|}\Delta .
```
Indeed the two hot amplitudes across a flip have constant product, and taking the real part of $`\bar\lambda e^{-i\theta\Delta}`$ leaves only its increment against parity. At angle .001 the clean derivative of order two is about $`-7.0266751\cdot10^{-17}`$. Noise multiplies it on average by $`1023/1025`$. The sum of both orientations gives zero by complement symmetry.

## Average over the design before fixing the print

Fix the high-girth, regularly balanced full geometry with its socket signs. First mark pivots independently with probability $`\rho=M/P`$, then prune, and generate independent noise. Conditioning the mark total to equal $M$ will restore the true design. Fix the tables and time for now.

Use the [free forest comparison](one-quantum-phase-on-each-signed-sat-pair.md#the-free-forest-comparison) at `bf7f851f9`. Around each output keep terms out to the same retained intersection radius $`\lfloor c\log N\rfloor`$, taking $c$ sufficiently small. Include every incident full phase and retained boundary equation, with room to determine pruning by raw marks. Use the free positive hot law there. This defines an auxiliary experiment for every local pattern. On the parent typical event the comparison costs $`N^{-\omega(1)}`$ once for the whole packed test. No conditioning on global success is made in computing the following averages.

For a single root without a distinguished incoming occurrence, the auxiliary spin averaged over the design is zero. Use the [rooted signed isomorphism](local-words-on-the-exactly-sign-balanced-sat-reduction.md#what-a-site-sees) flipping the root. Pair its two equal polarity classes. At a pivot match the incoming slots by exchanging banks, pairs and ends, and at every new site choose the gauge matching its incoming occurrence. The remaining counts of same and opposite signs relative to this occurrence are always $`D/2-1,D/2`$. There are no revisits. The relabeling preserves the joint mark and noise law, pruning, literal coordinates, phases and conditional dynamics, and reverses the output spin.

Now condition one adjacent pivot $p$ to have **no raw mark**. The conditional spin bias $`\gamma`$ satisfies
```math
 |\gamma|\le\frac{\rho}{1-\rho}\lt\eta=.00001748
```
for sufficiently large $N$, since the other conditional mean has modulus at most one. This holds for each translated sign separately. It is also the marginal of the experiment reading all sixty sites of $p$. Removal of $p$ separates all retained supports, and tracing the other branches leaves their initial independent fair contact probabilities in the diagonal gate at $p$. For a single root, those other contacts occur just as free leaves in that same gate. Pruning cannot couple branches through an unmarked pivot.

## Entropy with imperfectly centered measurements

In the joint experiment use the [sixty-qubit representation](entropy-after-one-quantum-phase-per-signed-sat-pivot.md#the-measured-state-on-the-center) with amplitudes $`2^{-30}f(w)`$ at $p$. Each branch appends its conditional positive Gibbs state isometrically with the root bit unchanged. Each other omitted pivot touching that branch's support meets it once, and its other sites are distinct fair leaves. Tracing them multiplies the contact coherence by $`\lambda`$ or its conjugate, now for the general common omitted table. All slots have the same modulus by symmetry. There are at least $`D-129`$ such pivots at each contact. Commute the root attenuation back through the isometry. Factor off
```math
 u=l^{D-129}.
```
Absorb any residual attenuation and complex rotation into the branch measurement. Given the raw absence at $p$, the random data of the sixty branches are independent. Averaging therefore gives a product of binary measurements, each a Hermitian spin contraction after this common attenuation.

For the analysis overwrite each output independently with probability $`|\gamma|/(1+|\gamma|)`$, using the fixed sign opposite the bias. The new spin observable is the old one minus $`\gamma I`$, divided by $`1+|\gamma|`$. This still comes from a contraction before attenuation. All corrected outputs are marginally fair. Rotate each input about its computational axis to put its mean Bloch vector at $`(l,0,0)`$. The conditional bias on vector $`(x,y,z)`$ then has form
```math
 v_*=A z+u B(x-l)+u C y,\qquad
 \sqrt{A^2+B^2+C^2}+u|B|l\le1 .
```
The norm budget includes the absolute intercept. Write $`v=|v_*|`$ and $`R=1+l^2-2lx`$. For every integer $`k\ge1`$,
```math
 v^{2k}-z^{2k}\le u^2R. \qquad (1)
```
For $`R\le1`$, Cauchy gives $`v^2\le z^2+u^2(R-z^2)`$, then convexity gives (1). Otherwise we may take $`v\ge|z|`$, $`x\le l`$. Subtract $`u|B|lv`$ from both sides of the triangle bound for $v$. With $`q=\max(0,l-x-lv)`$ this gives
```math
 (1-u|B|l)v\le |Az|+u|B|q+u|Cy| .
```
The left coefficient is positive by the norm budget. Hence $`v^2\le z^2+u^2(q^2+y^2)`$. If $`q\gt0`$,
```math
 q^2-x^2=(1-v)(l^2(1-v)-2lx)\le (1-z^2)(R-1).
```
The inequality also holds at zero. Thus $`v^2\le z^2+u^2R(1-z^2)`$, proving (1) by convexity toward one when $`u^2R\le1`$, and trivially otherwise.

Replace computational measurements one at a time, conditioning on every other output. Their law is unchanged and the mean of $x$ is $l$. Sum (1) against $`1/[2k(2k-1)]`$, the coefficients of binary relative entropy in even powers of bias, summing to $`\log2`$. By the chain rule the corrected law $Q$ against uniform $U$ obeys
```math
 D(Q\Vert U)\le60\log(2)u^2(1-l^2)\le\frac{60\log 2}{\exp(1)(D-129)}
 \lt 4.2843\cdot10^{-6}.
```
The second bound uses $`t(1-t)^j\le t e^{-jt}`$. Both entropy and fairness survive any fixed bit translation.

## Cost on the original clauses

Use the [native tilt](fair-seed-neighborhoods-on-the-full-signed-sat-pivot-incidence.md#native-tilt-and-the-degree-boundary) with $`z=.994972537353826466283963`$, $`y=1.001150902242120987965758`$, $J$ the number of false literals and $`L=\mathbb E_U z^F y^{J-30}`$. Since $`\mathbb E_Q J=30`$, comparison with this tilted distribution gives
```math
 (\log z)\mathbb E_Q F-\log L\le D(Q\Vert U),\qquad
 (45/16)\log z-\log L\gt1.16452318\cdot10^{-5}.
```
The rational calculation below gives $`\mathbb E_Q F\gt2.81396048`$. Return to the actual measurement. Pinsker bounds the probability under $Q$ of any specified pattern on a pair by $`1/4+.001464`$. Apply the correction coins one at a time in the forward direction. Just before each coin the relevant pair differs from its fully corrected version with probability at most $`2\eta`$, by the coupling using the same coins. Its specified pattern thus costs less than .252. Changing the score requires the current bit opposite the inserted constant and its mate false. The current coin is independent of those two bits. Hence even for translated literals,
```math
 \mathbb E F\gt 2.81396048-60\cdot.252\eta\gt2.81369 .
```

Sample $`\ell=\lfloor N^{1/3}\rfloor`$ centers successively from outside the **raw** sample, imposing the full separation of the free forest proof. Each forbidden ball removes at most $`N^{1/12}`$ candidates. On the [near-kernel event](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#the-native-cutoff-including-repair), grant $`10^{-8}m`$ syndrome changes, any preimage, another $`N/200000`$ edits, either orientation, the swapped-arc allowance and optimal private completions. A hit below $`45P/16`$ implies an unedited cost at most $`2.8135P`$ for some typewise translation. For this particular translated word the conditional expected sampled mean is at most
```math
 \frac{2.8135 P}{(59522-1.041)N}\lt 2.81355.
```
Thus Markov detects mean at most 2.81362 with probability at least $`.00007/2.81362`$.

To bound the detection event first take any fixed separated packing under independent marks conditioned on its centers unmarked. The sixty-branch experiments at different centers use disjoint marks and reversals. Each fixed translated loss lies in $`[0,15]`$ with mean above 2.81369, so the lower tail is at most $`\exp(-2\ell(.00007)^2/225)`$. Union over all $`2^{O(N^{1/5})}`$ type translations and orientations of the fixed full geometry. Restore fixed sample size and the actual packing as follows.

* Compare its ordered packing probabilities to sequential uniform packing on the full geometry without excluding marked pivots. On tuples avoiding the marks the ratio is at most $`(1-\rho-O(\ell N^{1/12}/P))^{-\ell}`$, from the remaining choice counts at each step.
* Under independent marks, avoidance costs $`(1-\rho)^\ell`$, canceling that factor up to $`1+o(1)`$. Restricting to total $M$ costs at most $`P+1`$ since $M$ is a binomial mode. The bound on the auxiliary experiment now averages over exactly the required sampling law.

Take a mesh of spacing $`\exp(-N^{1/4})`$ on the fixed number of table phases and $`|s|\le\log N`$. It has $`\exp(o(\ell))`$ points. Markov and a union bound leave exponentially small detection in $`\ell`$ at all mesh points on a typical fixed design, averaging over packings. The local auxiliary probabilities are Lipschitz with constant $`O(P+N)`$ by the product of phases and the generator norm, so interpolation leaves superpolynomially small detection. Intersect with the parent typical event only now. For the required shorter times pay the uniform forest and locality error once for the entire union test, then apply the two-arc reduction. Heralding, polynomially many attempts and polynomial controlled sums of allowed powers still have negligible joint success.

Stopping before the walk is covered at zero time. Dephasing removes the diagonal phase and is covered by the [previous linear-sign mixture](entropy-after-one-quantum-phase-per-signed-sat-pivot.md). For the ordinary lazy chain for $`t=o(N\log N)`$ steps one can use independent clocks of mean $`t/N`$ per site, conditioning their total to be $t$ at polynomial cost. Backward dependence beyond the retained radius requires an ordered update path of length $`j=\lfloor c\log N\rfloor`$, with probability at most $`60\ell(Ct/N)^j/j!`$ for bounded neighborhood size $C$. On the free omitted trees the sixty initial branches are independent and invariant under complement, and the redraws respect this symmetry. Thus the packed test has independent fair bits before the negligible errors. The same lower-tail proof applies.

## Signed checks

[The scalar checks](../experiments/one_orientation_on_retained_and_omitted_sat_banks.py) at `503b4b18b` use rational log bounds and the actual 376-class tilt. They verify the two increment counts directly through four pairs per bank, then by counting at fifteen. They also check 720 successive replacements with complex coherences and nonzero intercepts. [BiasedPivotEntropy.replacement](../lean/BiasedPivotEntropy.lean) at the same commit proves (1) for all positive integer exponents. Lean 4.19 with Mathlib and `lean --trust=0` reports `propext`, `Classical.choice` and `Quot.sound`. The other arguments here are mathematical proofs outside Lean.

[The physical control](../experiments/passing_and_failing_orbits_of_a_single_native_sat_phase.py) at `c65610791` takes 68 signed pivots on sixty sites, all with the same thirty underlying pairs. The first bank has fifteen pairs. Split the second into fourteen and one. Print each of the four even polarity patterns on these three groups seventeen times. Recover the classes from both renamed and switched prints. Each site has 34 occurrences of each sign. All 63 sampled rows survive. Grouping by the counts of all-false and all-true pairs in each part yields 48,960 classes. The walk computes both arc coefficients, adds their amplitudes at every hold and directed flip, then sums squared moduli. The dephased calculation averages every even-translation sector. Direct six-bit arc simulations check the aggregation for three powers and both error counts.

The original strict threshold is 191.25. Complete words scored in both orientations give respective losses $`(34,17),(17,34),(493,493),(0,0),(204,204)`$ on both the 38,760 and 51,000 printed clauses. Opposite pair ends give the elementary zero-cost word. For sixty steps use angle $`\pi/68`$ per original failure, comparing also the average cost of the two orientations. At zero reversals all tested passage probabilities round to .5379461. With 31 of the 63 targets reversed the results are

| Procedure | Total pass | Pass with clean unload | Pass in remaining work |
| --- | ---: | ---: | ---: |
| Stop | .53795997 | | |
| Ordinary redraws | .53795995 | | |
| Dephase then walk | .53801434 | | |
| No phase | .53795997 | .53795997 | .00000000 |
| One orientation | .51105013 | .25475569 | .25629443 |
| Average of both | .51145747 | .25569841 | .25575906 |

These are numerical tests of repeated masks and a rare noise pattern. They check the score, the omitted work and the availability of a much simpler word. The typical-lift obstruction uses high girth and genuine thinning. Inhomogeneous phases that exploit the numbered neighborhood, longer coherent searches and a general quantum constructor remain open.
