# Normalized SAT thermometry after a private quantum message

A sender may see the random sign translation and send a quantum state to a fixed receiver measurement before heating. If the message dimension is $d$, $`d\log(d+1)=o(m)`$, and the mean visible hot entropy deficit is $o(m)$, the integrated included-row decision retains its gap on the genuine signed SAT experiment. This includes fully noncommuting measurements. The bound uses the distribution obtained by applying the thermal weights to the **mixture** of hot outcomes for the frame. It does not require resolving small eigenvalues of a cold partition operator. The cost of actually obtaining the normalized read is separate. [Private classical channel and the shared-randomness control](shared-and-private-coins-in-translated-sat-thermometry.md) · [Included-row decision and temperature grid](temperature-averaged-included-row-loss-on-the-full-signed-sat-restriction.md)

Fix the received signed matrix $A,h$ with $`m>0`$ sixty-site rows, true site occurrence at most 128, and $`B=\log 256`$. Let $U$ be uniform on the true named site cube, $`G\sim U`$ the sender's private independent frame and $`L(x)=|Ax+h|`$. A fixed POVM $`(E_x)_x`$ outputs a named site word on a $d$-dimensional message. Private receiver ancillas and a private classical postprocessing may be included in its effects. Given $g$, the sender prepares $`\rho_g`$, including any sender-side private mixture. There is no prior shared randomness or entanglement. Write $`\mu_g(x)=\mathop{\mathrm{Tr}}\nolimits(\rho_g E_x)`$, $`H=\mathbb E_g D(A_*\mu_g\Vert A_*U)`$ in nats, and
```math
 Z_{\mu,g}=\mathbb E_\mu e^{-B L(X+g)},\qquad F_{\mu,g}=-\log Z_{\mu,g}/(Bm),\qquad F=F_{U,0}.
```
The hot measurement kernel is fixed before the independent row and temperature queries and reused as a law during normalization. One may first sum effects having the same $Ax$. The visible POVM thereby obtained suffices for all the bounds below.

### Quantitative dimension bound

For $`0<\delta\le1/2`$, put $`K=(1+4d/\delta)^{2d}`$ and use binary entropy $`h_2`$ in nats. Then
```math
 -\frac{\log d}{Bm}\ \le\ \mathbb E_g F_{\mu_g,g}-F
 \ \le\ \frac{-\log(1-\delta)}{Bm}
 +\sqrt{\frac{3840}{m}}\left[
 \sqrt{\frac{H+\log d+h_2(\delta)}{1-\delta}}+\sqrt{\log K}\right]. \qquad (1)
```
Both sides hold conditionally on the fixed received input. To prove the first bound take $`\tau(x)=\mathop{\mathrm{Tr}}\nolimits(E_x)/d`$. For every state $`\mu_g\le d\tau`$. Uniform translation gives $`\mathbb E_g Z_{\tau,g}=Z_{U,0}`$, and Jensen on the logarithm gives the result. The same argument works after coarse graining the effects to the row image.

For the other direction use a Euclidean $`\delta/(2d)`$-net of the complex unit sphere. It has at most $K$ points by placing disjoint real balls of half that radius in a ball of radius one plus half the radius. A maximal separated subset covers the sphere. For unit vectors $`\psi,v`$,
$`\||\psi\rangle\langle\psi|-|v\rangle\langle v|\|_{\rm op}\le2\|\psi-v\|_2`$, by expanding the difference into two rank-one terms. For a net point $v$ let $`\nu_v(x)=\langle v,E_xv\rangle`$ and form the fixed subprobability mass
```math
             \ell_v(x)=(\nu_v(x)-\delta\tau(x))_+,\qquad
             \omega_v=\ell_v/\sum_x\ell_v(x).
```
If $`\psi`$ is in its net ball, $`|\langle\psi,E_x\psi\rangle-\nu_v(x)|\le(\delta/d)\mathop{\mathrm{Tr}}\nolimits E_x`$. Thus $`\mu_\psi\ge\ell_v\ge(1-\delta)\omega_v`$ pointwise. This lower comparison holds at every positive temperature after multiplying weights and summing. It only required absolute errors in hot effects. The operation remains well-defined if individual outcomes have zero mass.

Given $g$, select a pure eigenstate $`\psi`$ using its spectral probability in $`\rho_g`$ and let $V$ be its nearest net point with fixed ties. The entropy of this spectral label conditional on $g$ is at most $`\log d`$. The classical entropy chain rule for the resulting visible output gives $`\mathbb E D(A_*\mu_\psi\Vert A_*U)\le H+\log d`$. In the mixture $`\mu_\psi=(1-\delta)\omega_V+\delta r`$ record one latent branch bit. The same chain rule after projection gives
```math
          (1-\delta)\mathbb E D(A_*\omega_V\Vert A_*U)
             \le H+\log d+h_2(\delta).
```
Convexity of minus log first bounds the endpoint of the mixed state by the mean endpoint of its pure eigenstate. The pointwise comparison then costs at most $`-\log(1-\delta)/(Bm)`$ to use the fixed family $`\omega_V`$. No pure eigenstate need be identified in the experiment.

For completeness the fixed-law translation estimate is $`\mathbb E_{g\sim U} F_{\omega_v,g}\le F+\sqrt{3840D(A_*\omega_v\Vert A_*U)/m}`$. A change of frame bit $i$ changes this function by at most $`d_i/m`$, where $`d_i`$ is its actual retained occurrence. The entropy bounded-differences estimate for $`G\mid V`$, averaged over $V$, adds at most $`\sqrt{3840 I(G;V)/m}`$ to the independently paired frame mean. We used $`\sum_i d_i^2\le7680m`$. Apply concavity of square root and $`I(G;V)\le\log K`$. This proves (1). [Frozen-prior and entropy comparison](reading-the-included-row-free-energy-under-translations-of-one-frozen-site-prior.md#the-entropy-estimate-from-actual-site-degrees)

One finite sufficient budget is $`m\ge10^6`$, $`\delta=1/2`$,
```math
 (H+\log d+\log2)/m\le10^{-13},\qquad
 2d\log(1+8d)/m\le10^{-13}.
```
The upper error is at most $`1/(8m)+\sqrt{3840\cdot10^{-13}}(\sqrt2+1)<0.00005`$, and the magnitude of the lower bound is also below 0.00005. Asymptotically the same threshold is attained under the stated little-oh conditions. The 4,096-temperature approximation costs under 0.000123 for every prior by monotonicity of the true normalized row-loss mean. With actual normalized-response errors at most 0.0012 (clean) or 0.0007 (noisy), the published decision thresholds 0.12162 and 0.1221 apply, with fresh preparations on independent trials. A uniform polynomial-time quantum implementation on all good prints would put SAT in BQP. The external premise $`P=\mathrm{BQP}`$ would then give $`P=\mathrm{NP}`$. Establishing the implementation on those prints is still necessary. [Finite-message margin transfer](shared-and-private-coins-in-translated-sat-thermometry.md#the-finite-message-bound)

### Measurements with small noncommuting blocks

An arbitrary number of classical labels can coexist with a small quantum register. Suppose a supplied common block decomposition of all visible POVM effects has $k$ sectors of dimension at most $t$, with arbitrary multiplicity on which the effects act as identity. In each frame the off-diagonal input blocks disappear from every probability. Measure the sector, discard its multiplicity, then resolve the remaining state into pure eigenstates for analysis. The total number of conditional spectral labels is at most $kt$, giving the hot entropy charge $`\log(kt)`$. The fixed minorant family has at most $`k(1+4t/\delta)^{2t}`$ labelled members. Thus the upper bound in (1) holds with $`\log(kt)`$ in the first root and $`\log k+2t\log(1+4t/\delta)`$ in the second. The lower dominance bound uses $`\log(kt)`$ by choosing the maximally mixed reference on the direct sum of the reduced sectors. This permits $`\log k=o(m)`$ at fixed $t$, including exponentially many possible classical states in the number of qubits transmitted. A commuting visible POVM also obeys the original classical bound directly. For an unrestricted $b$-qubit message, (1) instead requires $2^b(b+1)=o(m)$ as a sufficient growth condition.

A receiver with no restriction on dimension can reproduce the deliberate classical low-loss deletion without a shared seed. Send $Ag$ in a basis state of $`\mathop{\mathrm{rank}}\nolimits A`$ qubits. The receiver privately samples a uniform site word and applies the published loss-membership test and disjoint shift for that frame. It can compute every translated loss from $Ag$. This single, fixed measurement with classical postprocessing has a visible hot deficit tending to zero, but its output never has translated loss below $m/4$. Its normalized integrated mean is therefore at least $1/4$ before numerical readout. This implements the misleading **hot preparation** in polynomial time on the true matrix. It assumes no access to cold samples. The range between the general dimension certificate and this linear-qubit control remains open for arbitrary measurements. [Disjoint shift on the actual sites](shared-and-private-coins-in-translated-sat-thermometry.md#one-bit-with-independent-shared-coins)

### Exact normalized readout for a measured affine register

Suppose the only frame-sensitive part of the fixed hot POVM is a $k$-bit outcome $V$. The receiver then makes an independent uniform named-site lift with $T X=V$ for a known rank-$`k`$ binary matrix $T$. The actual quantum program can be unknown and its states can be mixed. Only independent fresh preparations at the same frame and its fixed measurement are required. Write $`p_g(v)`$ for its outcome law. If $`\pi_g`$ is the ordinary uniform-prior Gibbs law at the requested weight, the heated word distribution is proportional to
```math
                            \pi_g(x)\,p_g(Tx).
```
Draw $`X\sim\pi_g`$ and independently measure one fresh program. Return $X$ when $TX=V$, using fresh independent draws on each retry. This equality test realizes the required normalized law, including its shifted posterior on the measurement outcomes. An included row can be read directly from the accepted named site word and its translated sign.

Let $`d_1,\ldots,d_k`$ be the actual retained occurrences of $k$ sites forming an invertible column submatrix of $T$. Conditional on all other sites each pivot value has probability at least $`1/(1+w^{-d_i})`$. After fixing the nonpivots, each register outcome requires one vector on the pivots. Successive conditioning therefore gives
```math
 \pi_g(TX=v)\ge p_*=\prod_{i=1}^k(1+w^{-d_i})^{-1}
```
uniformly on the outcomes, frames and signs. The mean calls to each source are at most $`1/p_*`$. A cap of $`\lceil\log(1/\eta)/p_*\rceil`$ trials gives failure probability at most $`\eta`$, allowing an arbitrary fallback bit with at most this additive error. Independent columns of minimum total occurrence are obtained by greedy elimination in increasing occurrence order. At the original bounds $`k=O(\log m)`$ gives polynomial expected work if the reference word sampler and the hot message preparation have polynomial cost. The program description, a purification, and its conditional probabilities are unnecessary for this collision sampler. [Named-coordinate selection and reference-sector transport](lifting-a-single-thermal-sector-of-the-retained-sat-parities.md) · [Executable collision sampler](../experiments/normalized_sat_rows_from_private_quantum_messages.py)

There is also a dimension-independent pointwise endpoint bound. At $`B=\log256`$, the normalized partition ratio to the ordinary thermal law is $`2^k\sum_v p_g(v)\pi_g(TX=v)`$, between $`2^kp_*`$ and $2^k$. Consequently
```math
 -\frac{k\log2}{Bm}\le F_{\mu_g,g}-F
       \le\frac{\sum_i\log(1+256^{d_i})-k\log2}{Bm}
       \le \frac{\sum_i d_i}{m}.
```
Even adversarial choice of the outcome law in each frame thus has vanishing endpoint cost when the pivot occurrence sum is $o(m)$ and $k=o(m)$. This result addresses physical acquisition from a supplied ordinary Gibbs word sampler on a checkable class. The general included-row reader on the genuine near-square matrices is still an open computational requirement.

### Rational measurement checks

For any near-fit received matrix, two affine register outcomes can already force $`\exp(\Omega(k))`$ fresh copies to obtain a specified cold mark. If their cold masses have ratio $t$, the minimax exact expectation is $t$ with supplied masses. Reversible coherent preparation and its inverse give query order $`\sqrt t`$. [Copy lower bound and native realizations](copies-needed-to-normalize-one-privately-programmed-sat-row.md)

The one-qubit control measures the four effects $`(I\pm3X/5\pm4Z/5)/4`$. Its tensor square acts on Pauli translates of $`(3|00\rangle+4|11\rangle)/5`$. Direct summation at four weights checked 64 one-qubit and 1,024 two-qubit thermal atoms. Normalizing each pure component before taking its spectral mixture changes 12 and 48 of the corresponding mean-loss comparisons, respectively. All 3,136 nearby-state inequalities held, including 784 entries whose trimmed lower bound was zero. At $`m=10^{18}`$, nine unrestricted qubits and visible deficit 100 nats give an upper endpoint error below 0.0000067. A separate control prices 20,000 classical message bits with a two-dimensional quantum sector. [Exact noncommuting measurement checks](../experiments/check_normalized_sat_temperature_after_one_or_two_qubits.py)

The named acquisition test starts from the 574,560-row and the 756,000-row relabeled native inputs with transmitting signed diamond blocks. Each has two matched 234-row retained restrictions. The hot program selects two received row parities with the one-qubit measurement above and a uniform lift. At weights $1,7/8,1/256$, exact contraction of the outside terminal graph and all 64 local words checked 6,144 joint program/word atoms. The executable collision sampler returned 72 named words in 323 trials. Each accepted word was scored on three original signed parity records. Both observed marks changed on all 24 comparison settings. On one far-sign control the tilt also changed all five remaining local marks at both positive inverse temperatures. These are thermometry checks on fully decoded prints. [Received-row acquisition checker](../experiments/check_private_program_acquisition_on_received_sat_rows.py) · [Reference Gibbs sampler](reading-the-included-sat-row-on-a-connected-graph-of-weak-block-couplings.md)
