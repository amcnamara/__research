# Optimal native interference within a left syndrome Hamming ball

On the signed Not-2 verifier, applying the right-site Hadamards first exposes a mixed basis: right sites are word labels $y$, while left sites are still syndrome bits $z$. Conditional on any $y$, both the actual raw clause count and the preferred parity score are affine functions of the final left signs. At bounded left occurrence this gives an exact polynomial-size spectral optimization for the chance of passing a specified threshold using any amplitudes supported on $`|z|\le r`$. The radius $r$ can be extensive. The construction prescribes the amplitudes, handles ancillary registers in the upper bound, and admits controlled preparation. It also shows that a subextensive radius gives exponentially small probability of a constant raw improvement on the annotated input, irrespective of the right amplitudes. [Native verifier and tracking](prescribed-exceptions-in-near-parity-sat.md) · [Retained-syndrome circuit](retaining-fourier-residuals-on-signed-blocks.md)

## The input-dependent score

Write $M$ for the number of native blocks, $`d_i`$ for the occurrence of left site $i$, and $`D=\max_i d_i`$. With target signs $`s_e`$ and word spins $`a_i,y_j\in\{\pm1\}`$, the preferred parity correlation at a fixed right label is
```math
 C(a,y)=M^{-1}\sum_i g_i(y)a_i,\qquad
 g_i(y)=\sum_{e=(i,j,k)}s_e y_j y_k .
```
The remaining Hadamards identify $`a_i`$ with the Pauli $`X_i`$ in the $z$ basis. For the raw objective compute $`u_i^+(y),u_i^-(y)`$ by actually counting the failures of color $i$ at its two possible left signs. Each native block contributes at most one failed clause. Twice the raw failure count is $`\sum_i(u_i^++u_i^-)-\sum_i (u_i^- -u_i^+)a_i`$. Thus either threshold reduces to $`\sum_i b_i X_i\ge L`$ for explicitly computed integer weights $`|b_i|\le D`$, using an appropriate integer cutoff for strict inequalities. These expressions apply to the printed unweighted clauses, including repetitions.

One simple optimum prices the *mean* left occupation rather than imposing a hard cutoff. For $`W=\sum_i(I-Z_i)/2`$ and $`\lambda\ge0`$, the largest possible expectation of $`\sum_i g_i X_i-\lambda W`$, conditional on $y$, is
```math
              \sum_i \frac{\sqrt{\lambda^2+4g_i(y)^2}-\lambda}{2}.
```
Indeed the one-qubit terms act on separate sites. In their top product state, qubit $i$ has occupation probability $`(1-\lambda/\sqrt{\lambda^2+4g_i^2})/2`$ and its two amplitudes have relative sign $`\mathop{\mathrm{sign}}\nolimits(g_i)`$. At $`g_i=\lambda=0`$ choose the zero bit. The resulting parity numerator is $`\sum_i 2g_i^2/\sqrt{\lambda^2+4g_i^2}`$ with zero terms interpreted continuously. These formulas give an attainable supporting line for each penalty, for any fixed right word distribution by averaging over $y$. If the right word is fair, edges at each native color have disjoint endpoints, so $`g_i`$ is the sum of $`d_i`$ independent fair signs regardless of correlations across colors. The mean optimum for this initialization is a sum of explicit one-dimensional binomial averages. At $`\lambda=0`$ it agrees with the classical best response to the right signs.

## Maximum threshold probability with a hard cutoff

Let $`B_r`$ project onto the span of left strings with at most $r$ ones and let $`P_L`$ be the spectral projection of $`\sum_i b_iX_i`$ onto $`[L,\infty)`$. The answer at fixed $y$ is
```math
                        p_r(y)=\lambda_{\max}(B_rP_LB_r|_{\mathrm{ran}\,B_r}) .
```
Ancilla entanglement and mixed states cannot increase the largest eigenvalue. A ball with a different known center gives the same value by translating the $z$ bits, since all the $`X_i`$ commute with this translation. A controlled center depending on $y$ is permitted. The following procedure computes additive precision $`\epsilon`$ in $`n^{O(D+1)}\mathop{\mathrm{poly}}\nolimits(\log(1/\epsilon))`$ time for $n$ left sites. The finite matrices below specify the exact value without rounding.

Conjugate negative $`b_i`$ by $`Z_i`$ and form classes of equal $`w=|b_i|`$, including zero, of sizes $`n_w`$. At fixed $w$ the operators use only the collective Pauli sums. In each irreducible spin sector choose $`0\le j_w\le\lfloor n_w/2\rfloor`$ singlet pairs and put the remaining $`m_w=n_w-2j_w`$ qubits in the symmetric subspace. This realizes one copy of every possible collective spin: the spin of $`n_w`$ qubits ranges over $`n_w/2-j_w`$, and its multiplicity is $`\binom{n_w}{j_w}-\binom{n_w}{j_w-1}`$. The singlets contribute $`j_w`$ ones in the computational basis and zero planar spin. Multiplicity spaces carry identity operators and can be omitted. This is the usual spin decomposition under tensor powers of $SU(2)$. [Bacon, Chuang and Harrow](https://arxiv.org/abs/quant-ph/0407082)

Use normalized Dicke vectors indexed by $`k_w`$, the number of ones on the remaining qubits. In their $Z$ basis $`B_r`$ retains $`\sum_w(j_w+k_w)\le r`$. In the corresponding $X$ basis the accepted indices $`t_w`$ satisfy $`\sum_w w(m_w-2t_w)\ge L`$. On $m$ symmetric qubits the change of basis has entries
```math
 U_{k,t}=2^{-m/2}\sqrt{\binom{m}{k}/\binom{m}{t}}\,
        \sum_l (-1)^l\binom{k}{l}\binom{m-k}{t-l},
```
by summing tensor Hadamard matrix elements. Take the tensor product over weight classes, transform the diagonal threshold projection into the $Z$ basis, and restrict rows and columns to the retained indices. The largest eigenvalue among the nonempty reduced blocks is $`p_r(y)`$. Both the number of sectors and each matrix dimension are at most $`(n+1)^{D+1}`$. Binomial entries have polynomial bit length; symmetric matrix approximation gives the top value and a unit vector approaching that value to any specified additive precision. For example approximate entries in operator norm to $`O(\epsilon)`$ and use a polynomial-precision symmetric eigensolver, or project a trial coordinate onto a top spectral band with an inverse-polynomially separated upper cutoff. There is no need to identify a unique eigenvector.

Prepare the maximizing vector on its weight-index registers, encode each index as a symmetric fixed-weight state by successive binomial conditional rotations, and append the chosen singlet pairs in a fixed ordering within each weight class. The index can be erased by computing the output weight on the symmetric subset. Undo the tracked sign changes. Approximation errors can be budgeted additively in output probability. If a polynomial-time circuit prepares the prescribed right amplitudes, this entire calculation can be performed reversibly controlled by $y$, using deterministic index ordering and cleaning temporary arithmetic. With a classical right word it is simply a conditional preparation. After the final left Hadamards, measuring gives the displayed native threshold probability. Classical sampling from the prepared conditional optimum is also efficient: transform its small coefficient tensor to $X$-basis Dicke weights, sample their squared amplitudes, draw uniform strings of those weights, and generate the opposite and fair outcomes of each singlet before undoing signs.

The two-color control has two distinct guarded triples with one left site apiece. At fixed right word the signed preferred votes can be taken as both positive. With $r=1$, asking that both parities pass gives probability $3/4$ from the uniform superposition on $00,10,01$ in the left syndrome. The best independent product state with that same hard support achieves only $1/2$: one site must remain in its zero mode. More generally, if the accepted left word is unique on $n$ bits then $`p_r=2^{-n}\sum_{j\le r}\binom nj`$ by projecting its rank-one Fourier vector into the ball. The gain in the control comes from interference among several choices of which site to change.

## Maintaining the physical syndrome span

The spectral bound above permits the entire mixed site space and is valid as an upper bound for any smaller encoding. For preferred parity and center zero its optimum is attainable inside the physical subspace $`S=\mathop{\mathrm{im}}\nolimits A`$ before the right Hadamards, when the right amplitudes are uniform. To see this write $`K=\ker A^T`$. For $`k\in K`$, flipping the right word by $`k_R`$ changes $`g_i`$ by the sign $`(-1)^{k_{L,i}}`$ because all rows satisfy the homogeneous preferred parity. The magnitude classes $`|g_i|`$ and their site lists remain fixed. For $`g_i=0`$ use the signed vote of any one incident edge as a tie sign; it transforms by the same factor. Omit unused left sites. Build the unsigned optimizing amplitudes by one deterministic choice based only on the magnitude classes and threshold. Restoring signs multiplies the amplitude at $z$ by $`\prod_i\mathop{\mathrm{sign}}\nolimits(g_i)^{z_i}`$ with these tie choices. The mixed-basis amplitudes obey
```math
       F(z,y+k_R)=(-1)^{z\cdot k_L}F(z,y).
```
Here the right argument denotes bits, equivalently right-spin multiplication. Consequently the inverse right Hadamard produces zero amplitude at any joint syndrome outside $`K^\perp=S`$, by translating the Walsh sum by $`k_R`$. All normalized states on $S$ have native site Fourier readout. The same construction works with right amplitudes constant under the projection $`K_R`$ and a center invariant under that projection, using the sign factor on the actual bit $z$. The raw-threshold operator at a prescribed right word need not have this gauge covariance. The raw optimum is stated in the full mixed site space.

## A sharp threshold at extensive radius

For preferred parity set $`L=\tau M`$ and assume $`r\ge\rho M`$ at a fixed $`\rho>0`$. Define
```math
 V_y(r)=\max_{0\le p_i\le1/2,\ \sum_i p_i\le r}
              \sum_i 2|g_i(y)|\sqrt{p_i(1-p_i)}
       =\min_{\lambda\ge0}\left[\lambda r+
           \sum_i (\sqrt{\lambda^2+4g_i(y)^2}-\lambda)/2\right].
```
The equality follows by the one-qubit optimization. At an interior optimum choose $`\lambda`$ so that the displayed occupations from the penalized problem sum to $r$. If half-occupation at each nonzero vote fits, take $`\lambda=0`$. This scalar function determines the transition of the optimized *threshold probability* as well. For fixed $`D,\rho,\delta>0`$, uniformly in the actual votes,
```math
 \begin{array}{ll}
 L\ge V_y(r)+\delta M &\Longrightarrow p_r(y)\le e^{-\Omega(M)},\\[0pt]
 L\le V_y(r)-\delta M &\Longrightarrow p_r(y)\ge 1-e^{-\Omega(M)}.
 \end{array}
```

For the upper bound put $`T=\sum_i g_iX_i`$. At any $`s,\lambda>0`$ insert $`e^{-sT/2}e^{sT/2}e^{-s\lambda W/2}e^{s\lambda W/2}`$ between the spectral projectors onto $`T\ge L`$ and $`W\le r`$. The first and last factors on their respective ranges have norms at most $`e^{-sL/2}`$ and $`e^{s\lambda r/2}`$. The two middle factors split into single-qubit products. For one site the squared norm of their product has logarithm
```math
     -s\lambda/2+
       \mathop{\mathrm{arcosh}}\nolimits\big(\cosh(sg_i)\cosh(s\lambda/2)\big).
```
Indeed, on removing a scalar the positive matrix of squared singular values has determinant one and trace $`2\cosh(sg_i)\cosh(s\lambda/2)`$. The log norm squared divided by $s$ tends to $`(\sqrt{\lambda^2+4g_i^2}-\lambda)/2`$. The convergence is uniform for $`|g_i|\le D`$, $`0\le\lambda\le1/\rho`$: Taylor's formula for the two cosines and $`\mathop{\mathrm{arcosh}}\nolimits(1+u)=\sqrt{2u}(1+O(u))`$ gives uniform error tending to zero, including at the zero pair. Use a minimizing $`\lambda`$ for $`V_y(r)`$, bounded by $M/r$ since $`\sum_i|g_i|\le M`$. For sufficiently small fixed $s$, summing the log norms incurs error at most $`s\delta M/2`$, since the number of used left sites is at most $M$. This proves $`p_r(y)\le e^{-s\delta M/2}`$, also at $`\lambda=0`$ by continuity.

For the other direction take optimizing occupations and multiply each by $`1-\epsilon`$, for a sufficiently small fixed $`\epsilon>0`$. The total mean weight is now at most $`r-\epsilon r`$ and the new attainable score is at least $`\sqrt{1-\epsilon}\,V_y(r)`$, hence exceeds $`L+\delta M/2`$. In the optimal product state with these thinned occupations, measuring all $`Z`$'s yields independent occupation bits and measuring all $`X`$'s yields independent signs. Hoeffding bounds give exponentially small upper-tail error for the $Z$ cap and lower-tail error for the $X$ score. Projecting the state onto $`B_r`$ and renormalizing changes its trace distance by at most the square root of the first error. This gives the claimed probability under exact hard support. Equivalently the supported amplitudes of this product state can be prepared directly by conditioning a product of Bernoulli variables on total weight at most $r$, using suffix dynamic programming and controlled rotations.

For uniform right words on the native linear-block image, the transition is determined up to $o(M)$ by the left degree profile. In the dual formula replace each one-site expression by its mean over a sum of $`d_i`$ independent fair signs, and call the resulting minimum $`V_{\rm deg}(r)`$. For fixed $`\lambda`$, changing one right bit changes the sum by at most twice that site's incidence count, since the penalty term is 1-Lipschitz in $`g_i`$. If $`D_R`$ is the maximum right occurrence the sum of those squared changes is at most $`8D_RM`$. The normalized dual functions on $`[0,1/\rho]`$ are uniformly Lipschitz (clamp $r$ to the number of left sites), and the minimizing parameter for either function belongs to this interval. A fixed mesh and bounded differences show that $`|V_y(r)-V_{\rm deg}(r)|>\delta M`$ has probability $`e^{-\Omega_{D_R,\rho,\delta}(M)}`$ at any fixed $`\delta>0`$. Integrating the conditional result gives the same exponential zero-versus-one alternatives around $`V_{\rm deg}(r)`$ for the optimal parity threshold readout at fair right initialization. The proof concerns the probability of success and makes no claim inside the vanishing normalized transition window. Individual amplitudes use the actual edge signs, while the limiting cutoff under fair right labels uses only the degrees. Favorable right-label correlations can change this cutoff.

## Extensive left corrections are necessary for a constant native advantage

The conditional obstruction can be stated on every annotated input. It requires no special clone lift or restriction on a decoder's output alphabet. Given $y$, a fair left word has
```math
  \Pr[\sum_i g_i(y) a_i\ge\tau M]
  \le \exp[-\tau^2 M^2/(2\sum_i d_i^2)]
```
for $`\tau>0`$, by multiplying the independent sign moment-generating functions. For any left syndrome amplitude supported in a radius-$`r`$ ball, the final left word amplitude is a Walsh polynomial of degree at most $r$ times a character (remove the center). For a real degree-$`r`$ polynomial $F$ on fair signs, the cube hypercontractive inequality gives $`\|F\|_4\le3^{r/2}\|F\|_2`$. For complex or vector-valued amplitudes, split into real components and sum their squared absolute values using the triangle inequality in $L^2$. Cauchy–Schwarz on the event then bounds its probability under the normalized squared amplitudes by $3^r$ times the square root of its fair probability. [Bonami's hypercontractive inequality](https://doi.org/10.5802/aif.357)

More generally let $`\eta`$ be the squared norm outside the controlled left balls, measured in the same mixed basis, with arbitrary right marginal and auxiliary registers. Decompose into its two orthogonal portions before the final Hadamard and apply the triangle inequality after projecting onto the success event. This gives
```math
 \sqrt{\Pr[C(a,y)\ge\tau]}
 \ \le\ \sqrt\eta+3^{r/2}\exp[-\tau^2 M^2/(8\sum_i d_i^2)] .
```
With $D$ bounded one has $`\sum_i d_i^2\le DM`$. At fixed positive $`\tau`$, an inverse-polynomial success probability therefore requires inverse-polynomial mass outside every radius $`r\le \tau^2 M/(8D\ln3)`$ ball, even if its center is chosen as a function of the measured right label. On the annotated source the all-word relation $`|v-e/4|\le\alpha`$ connects the raw loss $v$ to the preferred error $e=(1-C)/2$. Raw loss at most $`1/8-\alpha-\delta`$ implies $`C\ge8\delta`$. Thus the necessary extensive corrections also apply to any fixed improvement $`\delta>0`$ below the raw NO threshold on that source. This prices the width of coherent left amplitudes in a particular basis. An extensive occupation is achievable; the missing guarantee is the selection of useful right labels on every YES. For any sampled right word the best measured left completion itself is obtainable classically by comparing two counts per color.

[Exact finite spin, raw-count and support controls](../experiments/interference_under_a_left_syndrome_budget.py)
