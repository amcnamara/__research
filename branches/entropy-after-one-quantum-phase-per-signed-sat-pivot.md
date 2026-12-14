# Entropy after one quantum phase per signed SAT pivot

[Scoring one orientation](pricing-the-bias-of-one-orientation-on-the-signed-sat-walk.md) allows biased retained responses. Under genuine thinning a fitted fair measurement still leaves too little entropy to pass with a common phase.

**Even an arbitrary complement-even phase at each original pivot leaves negligible verified passage** after a single power of length $`o(N\log N)`$ on the typical noisy signed lift. This includes the sum of both optimized orientation costs and permits different functions at every star. The thirty pairs within a pivot can be correlated. The entropy needed to lower the native score exceeds what the other incident pivots leave available.

Use the [same setup](one-quantum-phase-on-each-signed-sat-pair.md#input-measurement-and-cost) as `bf7f851f9`, with $`P=59522N`$ stars and degree $`D=3571320`$. Start from the positive hot amplitudes at cell 2777 and use the 2778 uniform lazy redraw kernel with the actual noisy retained equations. Apply one diagonal unitary per original star to its sixty sites before loading the kernel. All gates commute. Linear sign characters are also allowed. Parsing, initialization, evaluation of the phases and uncomputation, the two-register walk, pivot and private completions and checking both original layouts have a polynomial clock on both promises for polynomially produced tables. Arity sixty is fixed. The upper bound allows even unpriced table choices.

Grant the [two-arc spectral reduction](a-long-uniform-scan-with-phases-on-every-full-sat-parity.md#why-a-long-discrete-power-is-covered) and [free forest comparison](one-quantum-phase-on-each-signed-sat-pair.md#the-free-forest-comparison). The latter includes every full row touching the truncated support. Its proof uses the diagonal form for the boundary reduction and works unchanged for functions of sixty bits. At continuous times of magnitude $`o(\log N)`$, sample $`\ell=\lfloor N^{1/3}\rfloor`$ omitted stars with the same growing separation, subject to the further exclusions below. Pay $`N^{-\omega(1)}`$ error once for the whole packed event. In the comparison law each chosen star has its own free tree with sixty separate retained branches.

## The measured state on the center

At omitted star $p$ write $`f_p`$ for the unit-modulus table, with signs already incorporated. For contact $i$ write
```math
 \lambda_{pi}=2^{-59}\sum_z f_p(0,z)\overline{f_p(1,z)},\qquad
 s_{pi}=\prod_{q\ne p:\,q\ni i,\ q\ {\rm omitted}}\lambda_{qi}.
```
Here $z$ assigns the other sites. Complementing them conjugates the summand when $`f_p`$ is complement-even. In fact at omitted stars we only need each $`\lambda_{pi}`$ to be real.

Consider the abstract sixty-qubit state
```math
 |\phi_p\rangle=2^{-30}\sum_w f_p(w)|w\rangle .
```
Its computational probabilities are uniform. Each exterior omitted star in the tree meets the evolving branch support in one site. Its other fifty-nine fair sites are distinct from all the other branches and outside leaves. Tracing those sites multiplies the off-diagonal blocks at that site by its real coherence. In particular at $i$ the external product is $`s_{pi}`$.

Each retained branch can be regarded as a channel out of its central qubit. First map $`|b\rangle`$ to $`|b\rangle|\eta_b\rangle`$, appending the normalized conditional positive Gibbs amplitudes of the branch and its retained boundary. This is an isometry with the right weights because the root bit is fair by complement symmetry. Apply the retained phases, the other real dephasings and site signs, evolve by the truncated branch terms, and read the root. Before the $`s_{pi}`$ attenuation the pulled-back spin is a Hermitian contraction odd under the input bit flip. Indeed the two conditional vectors are interchanged by complementing the remaining branch, and the retained operations respect that flip in density matrices. The attenuation can be moved to the input since the isometry preserves the root bit. Thus the experiment is exactly a product of binary measurements on $`|\phi_p\rangle`$, with spin observables
```math
 a_i Z_i+s_{pi} b_i Y_i,\qquad a_i^2+b_i^2\le1.
```
These are Pauli matrices. The initial marginal has Bloch vector $`(\lambda_{pi},0,0)`$, so each output is fair. Any translation or reversal of a literal preserves fairness and joint entropy.

For example, any omitted table can be **centered** by multiplying it by $`\exp(i\sum_i w_i\arg\lambda_{pi})`$, taking argument zero for zero coherence. These rotations make each coherence real and positive or zero. This covers the centered single-orientation cost. It leaves the retained phase condition in force. Without the centering hypothesis a free site phase could prepare $`(1,i)/\sqrt2`$ and give a deterministic Pauli outcome despite unit coherence modulus.

## Replacing one measurement

Start with computational readout and change sites one by one to the displayed measurements. Condition on all the other outcomes, including the previously changed sites. Their probabilities are identical before and after this replacement. Let $`(x,y,z)`$ be the conditional Bloch vector of the remaining qubit. It lies in the unit ball and its mean first coordinate is $`\lambda_{pi}`$. For $`s=s_{pi}`$, $`a=a_i`$, $`b=b_i`$ the old and new biases are $z$ and $`az+sby`$.

Write $`K(t)`$ for the relative entropy of a spin of bias $t$ against a fair spin, in nats. Integrating the series of its derivative $`\mathrm{arctanh}(t)`$ and using continuity at the endpoints gives
```math
 K(t)=\sum_{k\ge1}\frac{t^{2k}}{2k(2k-1)},\qquad K(1)=\log 2 .
```
For every $`k\ge1`$, Cauchy–Schwarz followed by convexity gives
```math
 (az+sby)^{2k}-z^{2k}
 \le (z^2+s^2y^2)^k-z^{2k}
 \le s^2(z^2+y^2)^k\le s^2(1-x^2).
```
Average the entropy difference and use the lower bound on the second moment by the squared mean. The chain rule for the changed conditional entropy, summed over all replacements, bounds the final joint law $`Q_p`$ by
```math
 D_{\rm KL}(Q_p\Vert U_{60})
 \le (\log2)\sum_{i\in p}s_{pi}^2(1-\lambda_{pi}^2).
```
This uses no independence within the final bank. The classical finite-source entropy theorem in the [earlier incidence estimate](fair-seed-neighborhoods-on-the-full-signed-sat-pivot-incidence.md) requires independent classical seeds. We use its verified native tilt only.

## Exclude one star per site

Put $`d_{pi}=1-\lambda_{pi}^2`$. For each site $i$ exclude one incident omitted star with maximum $`d_{pi}`$ from **testing**, keeping its phase. There are at most $N$ exclusions. For this site write $`m_*`$ for the maximum and $`d_j`$ for the remaining entries, $`x=\sum_j d_j`$. Its remaining total charge is at most
```math
 (1-m_*)\sum_j d_j\prod_{k\ne j}(1-d_k)
 \le x\prod_k(1-d_k)\le x e^{-x}\le 1/e .
```
The first inequality after the sum uses $`1-m_*\le1-d_j`$, including when a factor is zero. With a single unit entry and all others zero, keeping all stars could cost one. In the remaining eligible set of size $`Q\ge(59522-2.041)N`$ at every sampling step, mean relative entropy is at most $`N\log2/(eQ)`$.

Write $F$ for the smaller count of doubly false pairs across the two banks, $J$ for total false sites and $`M=\mathbb E_{U_{60}}z^Fu^{J-30}`$ at the [registered rational tilts](fair-seed-neighborhoods-on-the-full-signed-sat-pivot-incidence.md#native-tilt-and-the-degree-boundary). The univariate name $z$ here denotes the cost tilt. Fairness gives $`\mathbb E J=30`$ separately in every law. Thus with $`t=45/16`$ the conditional mean at the next uniform eligible star satisfies
```math
 \mathbb E F\ge t+\frac{t\log z-\log M-N\log2/(eQ)}{-\log z}
 >2.81394 .
```
By the [original near-kernel comparison](one-quantum-phase-on-each-signed-sat-pair.md#from-the-disk-to-a-verified-word), a hit with $`10^{-8}m`$ syndrome changes among $m$ retained equations, any preimage and $`N/200000`$ further edits implies a translate with total cost at most $`2.8135P`$, including one swapped-arc edit. Its conditional expected packed mean is at most $`2.8135P/Q<2.81360`$. Markov detects this translate below 2.81375 with probability at least $`.00015/2.81375`$.

In contrast, for each fixed translation generate each comparison tree and its output at the moment of selection. Conditional on the packing this gives exactly the product of the trees. The losses lie in $`[0,15]`$, so the conditional mean bound gives lower-tail probability at most $`\exp[-2\ell(.00019)^2/225]`$ at 2.81375. Take the union over the $`\exp[O(N^{1/5})]`$ translations and orientations, then charge the single forest error. The spectral reduction transfers negligible verified mass to the discrete walk with **all** work outputs. A herald, polynomially many attempts or a polynomial controlled sum of allowed powers cannot restore inverse-polynomial joint success. Add the total circuit error, negligible with the registered initialization and polynomial precision on the joint typical event.

Stopping before the walk reads the hot classical distribution, covered at time zero. Dephasing then running the scan is an average of linear sign starts and has the same obstruction. The native loss at one free center for the direct hot draw is $`2.81712026694`$ to the displayed accuracy.

## Numerical and formal checks

[The calculation](../experiments/one_full_phase_for_both_native_sat_banks.py) at `355f2b309` uses the exact 376-class tilt and the phase of $`G(w)=F(w)+F(\bar w)`$. Flipping a site changes $G$ by one in absolute value with probability
```math
 \eta=\Pr[\mathrm{Bin}(14,1/4)<\mathrm{Bin}(15,1/4)]
 =16450166124840233/2^{55}
```
for independent banks. Indeed the partner selects which orientation may change, and its bank must be smaller before the pair is counted. Thus the coherence is $`1-\eta(1-\cos\theta)`$, compared to $`\cos\theta`$ for a parity phase. At angle $`1/\sqrt D`$, with all other incident stars omitted and similarly phased, changing the first site to a Pauli $Y$ read costs $`0.14461013/D`$ nats for the native phase and $`0.18393975/D`$ for parity.

For the full read, group each bank by counts of both-false and both-true pairs. The 136 classes give a basis for the initial symmetric state in each bank. Sum the effect for a vulnerable pair or its complement over the four input patterns on **each** side of the density matrix. Convolution over fifteen pairs gives the effect of each hit count in the normalized class basis. Contract corresponding upper tails in both banks to obtain the expected minimum. Forty-eight smaller instances agree with direct measurements. Another 288 individual replacements check general complex phases with real coherences.

At angles $`\pm1/\sqrt{\eta D}`$ on the center and other omitted contacts at its sites, with all other angles zero, the native means are as follows. Each active endpoint uses one retained equation, leaving $`D-2`$ outside contacts, and the [actual continuous branch](../experiments/receiving_a_pair_phase_next_to_a_retained_sat_equation.py) at time 2.843. The free control uses $`D-1`$ outside contacts. The two rows are separate comparisons.

| Local response before attenuation | Negative angle | Positive angle |
| --- | ---: | ---: |
| Free, equal absolute coefficients with negative transverse coefficient | 2.8159313036 | 2.8183089320 |
| Active, coefficients about .96924 and .24611 | 2.8178079255 | 2.8164325778 |

The parity control at angles $`\pm1/\sqrt D`$ gives 2.8171202669 in all four cases. The numerics test the local continuous laws. The passage bound itself uses all times and every outcome on the typical signed lift.

[EntropyOfOnePivotPhase](../lean/EntropyOfOnePivotPhase.lean) at `9764a2929` proves the power comparison for every positive integer exponent and the deletion bound for every finite list. In a Mathlib environment with the build directory on `LEAN_PATH`, first build `OneIncidentPair.lean` with `-o OneIncidentPair.olean` and run `lean --trust=0 EntropyOfOnePivotPhase.lean` from `lean/`. Lean 4.19 reported only `propext`, `Classical.choice` and `Quot.sound` for the three new results. The conditional measurement, entropy series, forest and spectral steps remain mathematical arguments outside Lean.

Multiple coherent stages, unrestricted site biases and general quantum witness synthesis remain open here.
