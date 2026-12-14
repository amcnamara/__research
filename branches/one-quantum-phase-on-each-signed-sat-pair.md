# One quantum phase on each signed SAT pair

[The full-pivot extension](entropy-after-one-quantum-phase-per-signed-sat-pivot.md) replaces pair independence by an entropy estimate for arbitrary complement-even phases on each whole pivot.

A single power of length $`o(N\log N)`$ still has **negligible native passage** on the typical noisy lift. Give every exterior pair in the original clauses its own angle, chosen after reading the signs and the retained equations. The [whole-parity argument](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md) loses its symmetry. Instead, every other omitted partner of an endpoint attenuates its response. The sum of squared pair correlations in the local comparison law is at most the number of sites.

This permits a measurable coherent signal. In the [repeated cycle](a-long-walk-on-overlapping-signed-pairs-with-no-perfect-phase-label.md) many row occurrences in fact have the same partner. There they add coherently, and the proof below fails.

## Input, measurement and cost

Use the [joint typical event and preparation](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#scope-and-input-costs) at `f0b54f490`. Write $N$ for the number of exterior bits, $`P=59522N`$ for the number of original pivots and $`D=3571320`$ for exterior degree. For the $m$ pruned retained rows $A$ and received signs $h$, start with the positive hot vector $`\psi(x)`$ proportional to $`w_h^{|Ax+h|/2}`$ at cell 2777. Use the same uniform lazy redraw walk at cell 2778. Before loading, apply
```math
 V=\prod_{e=uv}\exp(-i\theta_e Z_u Z_v/2).
```
Here $`Z_u`$ is the spin with values $`+1,-1`$. The product includes all thirty exterior pairs of each original star. Signed literals and a cost for failure of opposition give these gates up to constants. Linear sign characters on the data are allowed. At **retained** stars we may even replace the product there by an arbitrary diagonal phase invariant under simultaneous complement of its sixty sites.

Each pair costs a reversible parity, a rotation and an uncompute. The other gates have constant arity and can use a public table. Charge reading the whole print, obtaining the tables, the [available hot initialization](surviving-signed-sockets-at-the-last-noisy-sat-cell.md), row computations and swaps, all pivot and private completions, and the [original numbered checks](sat-loss-at-five-row-private-junctions.md). With efficient choices the circuit has a polynomial cap on both promises. No accepted word is supplied. The probability bound is uniform even over unpriced choices of angles. Add the total initialization and synthesis errors, which can be negligible with polynomial precision on the stated event.

The [spectral and full-arc reduction](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#why-a-long-discrete-power-is-covered) uses arbitrary diagonal phases at these **different** weights. Grant it. For the discriminant $`I-H/(2N)`$, $H$ is the sum of the complements of the symmetric one-site conditional projectors. It suffices to bound the repaired hit for
```math
 e^{isH}V\psi,\qquad |s|\le o(\log N),
```
uniformly over this range. Include one extra edit for the swapped arc. The reduction charges the absolute coefficients of both loaded terms and the spectral and Fourier errors. Failed unloads, measured work and heralds are thus counted in joint probability. No successful intermediate projection is assumed.

## The free forest comparison

Choose $`\ell=\lfloor N^{1/3}\rfloor`$ omitted pivots sequentially and uniformly subject to separation in the **full** pivot–site incidence. Put $`r=\lfloor c\log N\rfloor`$, $`R=10(r+2)`$ and forbid distances at most $`2R+4`$ from earlier choices. The [full girth](a-regular-exterior-shore-in-the-randomized-balanced-gap-reduction.md) is logarithmic in the replication $`L=\Omega(N^{4/5})`$. Choose $`c>0`$ so small that balls of radius $`R+1`$ are trees and even the forbidden balls have at most $`N^{1/12}`$ vertices for large $N$. Any history leaves at least
```math
 Q=(59522-1.041)N
```
eligible pivots, since $`m\le\lceil1.04N\rceil`$.

Apply the [short-time truncation](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#evolution-for-a-short-physical-time) once to any diagonal test on the packed sites. Keep terms within $r$ intersections from the sites. The norm error is $`N^{-\omega(1)}`$. Let $W$ consist of the sites of those terms and the packed sites. Every intersecting term advances at most four incidence edges. Include in $B$ all sites of all full rows touching $W$. These vertices stay inside the tree balls with room for one further row and $`|B|\le N^{1/2}`$. Each packed star is omitted, so the retained dynamics separates into sixty distinct branches per tree. All other omitted stars touching $W$ meet it in just one site.

Let $I$ be the retained rows touching $W$. The classical hot marginal on $B$ is within $`\exp[-\Omega_D(L)]`$ in total variation of the free Gibbs law on $B$ with just rows $I$. To see this, use the [hard subset and thicker thinning argument](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#the-hot-law-on-a-small-patch). Except for this error the sampled hard equations have no long combination supported on $B$. From any short combination supported there remove its members of $I$. Each remaining row meets $B$ at most once, by the tree and separation conditions. If $`j>0`$ rows remained their boundary would have at most $j$ sites, contradicting the full short boundary bound $`>55j`$. Thus precisely the sampled equations in $I$ describe the projection. They have independent normals by the same short bound. Their inclusion law can be replaced by independent coins of bias $`(1-w_h)/(1+w_h)`$ with the stated error. Averaging the uniform solutions gives the claimed free law, since each included satisfied equation contributes a factor two and each included violated equation contributes zero.

This also gives a comparison in trace distance on $W$. Given the values outside $W$, the conditional phased vector on $W$ uses only rows touching $W$, with all outside-only phases canceling from its projector. Only the mixing law on $`B\setminus W`$ needs replacement. Thus we may use the free positive square roots with all incident phases and trace the boundary. The trace error is independent of the dimension. The argument is for each fixed packing with a uniform error bound.

## One pair with retained neighbors

Inside this comparison every packed pair is independent of all other packed pairs. The only connection between its two active branches is its own gate. At any site of a branch, each other incident omitted star contributes a distinct free partner with a fair bit. Tracing it multiplies the site's off-diagonal blocks by the cosine of the corresponding angle. It commutes with the other diagonal gates. In particular the attenuation at endpoint $u$ of the central pair $e$ is
```math
 \lambda_{e,u}=\prod_{f\ne e:\,f\ni u,\ f\ {\rm omitted}}\cos\theta_f .
```
This formula uses the actual unobserved external spins. It does not assume a fresh state at a retained neighbor.

On the branch at $u$, write $`\sigma_u`$ for the initial density with this endpoint attenuation and central gate deferred. Absorb all other branch phases and dephasings. Write $`M_u`$ for $`Z_u`$ pulled back through the truncated branch evolution. Simultaneous flip of a whole branch preserves $`\sigma_u`$ and negates $`M_u`$, since every retained equation has even size, the phases are complement-even up to a constant sign, and the outside dephasings respect the flip. Include the retained boundary in that flip before tracing. Flipping both branches preserves the central gate too, so each readout is fair.

Set
```math
 a_u+i b_u=\mathrm{tr}(\sigma_u Z_u M_u),\qquad a_u^2+b_u^2\le1.
```
In the decomposition of $`M_u`$ into commuting and anticommuting parts with respect to $`Z_u`$, the two contributions to this trace are $`a_u`$ and $`i b_u`$. Both parts have zero mean by the flip. The attenuation multiplies the anticommuting part by $`\lambda_{e,u}`$. In the two-site observable, terms with zero or two anticommuting parts commute with the pair gate and have zero expectation. The others acquire a sine term from conjugation, giving exactly
```math
 \rho_e=-\sin\theta_e\,(\lambda_{e,u}b_u a_v+\lambda_{e,v}a_u b_v).
```
For a free transverse rotation this specializes to the triangle-free one-layer calculation of [Wang, Hadfield, Jiang and Rieffel, Theorem 1 and Corollary 1](https://arxiv.org/pdf/1706.02998v2#page=4). The branch formula permits entangled retained neighbors and arbitrary responses satisfying the disk bound.

Cauchy–Schwarz gives
```math
 \rho_e^2\le\sin^2\theta_e\,(\lambda_{e,u}^2+\lambda_{e,v}^2).
```
At site $u$, sum its terms over incident omitted pairs. The answer is the probability of exactly one success for independent coins with probabilities $`\sin^2\theta_f`$. Thus for any set of eligible centers the sum of squared correlations over its pairs is at most $N$. This bound uses only the attenuations, so the responses need not be the same across different packings.

By comparison, in a model of [independent entangled sources](independent-entangled-pivot-sources-at-the-registered-sat-degree.md) alone, the sum of absolute fair pair correlations is at most $`N/2`$. Project each centered site observable onto the mutually orthogonal single-source spaces at that site. For a pair only the common source contributes, at most half the sum of the two squared projected norms. A transverse measurement with $`a=b=1/\sqrt 2`$ and $`\sin\theta=1/\sqrt D`$ on a regular triangle-free graph gives $`D|\rho|>1146`$ at the registered degree. This comparison is for free rotations without retained interactions. Treating the phase gates as independent sources would give a false stronger bound there.

## From the disk to a verified word

For every fixed translation and orientation each signed pair is vulnerable with probability $`1/4\pm\rho_e/4`$. Use the [multilinear bank estimate](fair-local-words-on-growing-exterior-balls-of-the-signed-sat-lift.md) for independent pairs. At the fair point the expected smaller bank is $`\mu>2.8171`$, the common derivative is $`0<\gamma<.457`$, and every mixed second difference has modulus at most one. Thus a star has expected loss at least
```math
 \mu-\frac{\gamma}{4}\sum_e|\rho_e|-\frac{29}{32}\sum_e\rho_e^2 .
```
For the conditional uniform choice of the next star, the mean is therefore above
```math
 2.8171-\frac{30\cdot.457}{4}\sqrt{\frac{N}{30Q}}-\frac{29N}{32Q}
 >2.8145.
```
Indeed the disk upper bounds can be used throughout this averaging. Generate each new comparison outcome on its own free tree. Its distribution does not depend on future choices, and conditional on a completed packing these draws have the product comparison law. Bounded differences for this sequential experiment with losses in $`[0,15]`$ gives probability at most $`\exp[-2\ell(.0005)^2/225]`$ of a packed mean at most 2.814 for any one translation.

Use the [same repair allowance](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#the-native-cutoff-including-repair) of $`10^{-8}m`$ syndrome changes, any preimage, and $`N/200000`$ more edits. If an original numbering passes at strict cutoff $`45P/16`$, some one of $`2^{O(n_0)}`$ translations including orientations already costs at most $`2.8135P`$ before edits, including the swapped-arc allowance. For that fixed word the conditional expected packed mean at each draw is at most $`2.8135P/Q<2.81355`$. By Markov the packing detects it at 2.814 with probability at least $`.00045/2.814`$.

Take the union over translations **inside** the packed event. The comparison law still pays $`\exp[-\Omega(\ell)]`$ because $`n_0=O(N^{1/5})`$. Charge the trace and truncation errors once for that whole event, then divide by the constant detection probability. This proves $`N^{-\omega(1)}`$ passage for the continuous evolution and hence the actual walk. Polynomially many priced attempts remain negligible. Stopping at the phased hot state gives the same claim at time zero. Complete site dephasing there removes the angles and is covered by averaging the unphased bound over linear sign characters.

## Checks and limits

[The response computation](../experiments/receiving_a_pair_phase_next_to_a_retained_sat_equation.py) at `2c3ed29b8` uses one actual 60-site retained equation at each end. In the uniform basis on the root bit and the parity of the other 59 bits, the Hamiltonian is $`60I-B_{\rm root}-59B_{\rm other}`$. Nonroot redraws have identical action there. The test retains two free external partners in the state and sums their measurement probabilities. All 3,840 clock, sign and angle trials match the formula within $`10^{-13}`$. One correlation changes from .33210799 to .25617066 to zero. The check includes 673 mixed differences and 160 inhomogeneous bank vectors.

[OneIncidentPair](../lean/OneIncidentPair.lean) at `c8b2686ee` checks the disk inequality, one-success induction and arithmetic at the two thresholds under the stated scalar premises. Lean 4.19 with Mathlib and `lean --trust=0 lean/OneIncidentPair.lean` reported only `propext`, `Classical.choice` and `Quot.sound`. The quantum and asymptotic arguments above are mathematical proofs outside that file.

The [cycle replay](../experiments/verified_outputs_of_a_long_scan_on_overlapping_prism_pairs.py) still gives costs 260 and 187 below 753.75, and 1089 and 1219 above it on the two complete prints. Classical propagation gives zero on both. The cycle has 64 calls to the same partner if the effective angle $`\pi/4`$ is spread over the repeated occurrences. A free transverse response sees absolute correlation $`1/2`$. Treating the occurrences as distinct partners would give $`\sin(\pi/256)\cos^{127}(\pi/256)<.013`$. The differing geometry is essential even before comparing the two temperatures.

The result is asymptotic on the successful typical signed lift. It gives no bound on a general quantum preparation, a phase acting jointly across all thirty omitted pairs, or a longer evolution.
