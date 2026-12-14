# Transport of a satisfying state by the printed clause Hamiltonian

Can the sum of the native tilted projectors carry a particular satisfying state to a tilt at which it gives a verifiable word? This section gives a criterion using only the part of the spectrum excited by that state's derivative. It has both a constructive example with an exponentially small positive gap and an explicit obstruction in the evolving state itself. [Original clause operators and row expansion](coherent-clause-response.md) · [Word readout at fixed tilt](tilted-word-readout.md)

## A finite-time bound using the derivative of one state

Let $`H(s)=\sum_e P_e(s)`$ be a differentiable sum of possibly overlapping orthogonal projectors, $`0\le s\le1`$, and let $`\phi(s)`$ be a twice differentiable normalized vector in its kernel. Use a twice differentiable phase convention. Write
```math
    \dot\phi=\sum_e v_e+r,\qquad P_ev_e=v_e,\qquad
    B=\int_0^1\Big(\sum_e\|v_e(s)\|^2\Big)^{1/2}ds,\qquad
    R=\int_0^1\|r(s)\|ds .
```
No directions need to be prepared or listed to run the evolution. If an initial state is within Euclidean distance $b$ of $`\phi(0)`$, evolution under $`i\partial_s U=T H(s)U`$ ends within
```math
 b+R+\frac{\sqrt{\delta}}2 B+
 \frac{2D_1/\delta+D_2/\delta+D_HD_1/\delta^2}{T}
```
of $`\phi(1)`$, for every $`\delta>0`$, where $`D_j=\sup_s\|\phi^{(j)}(s)\|`$ and $`D_H=\sup_s\|\dot H(s)\|`$. With fixed polynomial upper bounds on $`B,D_j,D_H`$, the last two terms can be made inverse polynomial in polynomial physical time. For explicit bounded-arity clauses with an efficient smooth schedule, the time-dependent local sum can be simulated to this accuracy, for example by time slicing and a product formula with polynomially many slices using bounds on the norm and first derivative. The representation $`v_e,r`$ is only used in the proof.

To see the estimate, take the map $V$ summing vectors from the direct sum of the ranges of $`P_e`$, so $`VV^*=H`$. Exact synthesis of $`\dot\phi`$ is possible precisely when it is perpendicular to $`\ker H`$; in that case the minimum squared coefficient norm is $`\langle\dot\phi,H^+\dot\phi\rangle`$ by singular-value decomposition. Put $`h=(H+\delta I)^{-1}\dot\phi`$. The residual $`\dot\phi-Hh`$ has norm at most $`\|r\|+(\sqrt\delta/2)(\sum_e\|v_e\|^2)^{1/2}`$, because $`\sup_{x\ge0}\delta\sqrt{x}/(x+\delta)=\sqrt\delta/2`$. Also $`\|h\|\le D_1/\delta`$ and differentiation of the resolvent gives $`\|\dot h\|\le D_2/\delta+D_HD_1/\delta^2`$. In Duhamel's formula for the tracking error integrate the term $U(1,s)H(s)h(s)$ by parts using $`\partial_sU(1,s)=iT U(1,s)H(s)`$. This yields the displayed bound. This regularization uses the integration-by-parts method for adiabatic evolution without a gap. [Avron and Elgart, *Adiabatic theorem without a gap condition*](https://arxiv.org/abs/math-ph/9805022)

For an isolated SAT word $w$, take the true tilted product $`\phi(s)=\psi_w(t(s))`$ and start the circuit at $`|0^n\rangle`$. The initial distance is at most $`\sqrt n\,t_0`$. A linear schedule from $`t_0=1/n`$ to a fixed $`t_1>0`$ has polynomial derivative bounds for these products and for the sum of polynomially many raw projectors. A polynomial $B$ and, for example, $`R\le 1/4`$ uniformly on isolated YES inputs would therefore suffice for SAT in BQP, by word readout, witness verification, randomized isolation and a polynomial cap on all inputs. Finite small inputs can be solved directly. The claim is conditional on that state-specific estimate on the **same printed instances**.

## Local certificates that force a bit

Write $`\sigma_i=(-1)^{w_i}`$, $`\lambda=(1-t^2)/(1+t^2)`$, and let $`\tau_i`$ be the product with its $i$-th factor replaced by $`(-t|0\rangle+\sigma_i|1\rangle)/\sqrt{1+t^2}`$. Then $`\partial_t\psi_w=\sum_i\tau_i/(1+t^2)`$ and
```math
 \langle\psi_y|\tau_i\rangle
 =-\frac{2t}{1+t^2}\,\mathbf 1[y_i\ne w_i]
        \prod_{j\ne i}\lambda^{[y_j\ne w_j]}.
```
Suppose the mismatch indicator equals a sum of functions $`c_\ell p_{e_\ell}(y)g_\ell(y)`$ identically on the Boolean cube, where $`p_e`$ indicates the actual forbidden row of clause $e$, $`|g_\ell|\le1`$, and $`i,e_\ell,\mathop{\mathrm{supp}}\nolimits(g_\ell)`$ together use at most $d$ sites in each summand. On those sites prescribe the local overlaps with the tilted words to be the right side of the last display with the indicator replaced by $`p_{e_\ell}g_\ell`$ and the product restricted to the other sites of that scope. The local analysis map is invertible. Its least singular value is at least $`(1-\lambda)^{d/2}`$, so the synthesized vector has norm at most $`(2/(1-\lambda))^{d/2}`$. Extend by the unchanged true product on the remaining sites. The vector is in the range of $`P_{e_\ell}`$, since all the overlaps against allowed rows on its scope vanish, and the span of the corresponding tilted words is the kernel there. Summing with coefficients $`c_\ell`$ gives $`\tau_i`$ by equality of every overlap. At $`t\ge1/n`$, fixed $d$ and polynomial total coefficient norm $`\sum_{i,\ell}|c_\ell|`$, this gives polynomial $B$.

This bounded-scope sufficient condition itself has a classical search procedure. Enumerate scopes of size at most $d$ and span the products of forbidden-row indicators with all local characters allowed on each scope. To test a mismatch indicator, compare coefficients in the multilinear Boolean basis through degree $d$ by ordinary rational linear algebra. There are only polynomially many basis functions and candidate columns. Membership forces the corresponding bit on every solution. If all bits have such certificates on YES, testing both values recovers a word; verify it directly. This restriction on the decomposition is stronger than the general squared-norm criterion.

## An excited direction on the expanding parity instance

Take the full-column-rank signed ternary parity system with the expanding row boundaries proved in the row construction. Let $`B_0`$ be the ball about the empty subset of radius $`\lfloor\alpha n/3\rfloor`$ in its row moves. It contains the empty set, no singleton, and every subset admitting a step out has Hamming weight $`\Omega(n)`$. Let $v(t)$ be the true product restricted to this ball and normalized, retaining its actual signed amplitudes. The row Dirichlet identity gives $`\langle v,Hv\rangle=\exp[-\Omega(n\log n)]`$ or smaller uniformly for $`0\lt t\le A/\sqrt n`$, any fixed $`0\lt A\le1/8`$. Here and below this notation is an upper bound. [Construction, boundary and normalization](coherent-clause-response.md)

The squared amplitudes of the unrestricted product have law $`\pi(S)=t^{2|S|}/(1+t^2)^n`$. Direct differentiation gives
```math
 \langle v,\partial_t\psi_w\rangle
   =\frac{\sqrt{\pi(B_0)}}{t}
       \left(\mathbb E_\pi[|S|\mid B_0]-\frac{nt^2}{1+t^2}\right).
```
Writing $u=nt^2$, the first conditional mean is at most $`\sum_{j\ge2} j u^j/j!\le2u^2`$, because the restricted partition function includes the empty term. Also $`\pi(B_0)\ge e^{-A^2}`$. Throughout $`A/(2\sqrt n)\le t\le A/\sqrt n`$ the magnitude of this overlap is therefore at least $c nt$ for an absolute $`c>0`$. For any synthesis on the interval, Cauchy–Schwarz gives
```math
 |\langle v,\partial_t\psi_w\rangle|
 \le \|r\|+\sqrt{\langle v,Hv\rangle}\left(\sum_e\|v_e\|^2\right)^{1/2}.
```
Integration gives $`R\ge c' A^2-o(1)`$ for any polynomial $B$. Exact synthesis costs superpolynomially much on this interval, including after a smooth monotone change of schedule. This lower bound excludes arbitrarily accurate tracking by this certificate. Its size alone does not rule out a constant-accuracy word readout.

The continuous dynamics also exhibits the early discrepancy. Start at the empty subset. Along any nondecreasing schedule up to $`t_f=A/\sqrt n`$, the restricted state's integrated speed is at most $`\sqrt3 A^2/2`$, by its conditional weight variance and absence of singletons. Its Hamiltonian residual has norm at most $`\sqrt{\|H\|\langle v,Hv\rangle}`$. Duhamel's formula for evolution in polynomial physical time thus bounds the distance from $`v(t_f)`$ by $`\sqrt3 A^2/2+o(1)`$. The actual singleton probability is at most $3A^4/4+o(1)$; the intended state has singleton probability at least $`A^2 e^{-A^2}`$. This comparison concerns the early interval. [Analogous discrete all-pass trajectory and length calculation](coherent-clause-response.md)

## A small positive gap compatible with exact transport

For each raw clause $C$ of the last parity system print $`C\lor a\lor\neg b`$ and $`C\lor\neg a\lor b`$, using the same two new bits. The resulting tilted sum is $`G_{ab}(t)\otimes H(t)`$, where $`G_{ab}`$ is the sum of the two projectors onto unequal local forbidden rows. The Bell vector $`(|01\rangle+|10\rangle)/\sqrt2`$ is killed by both, for all $t$, by cancellation of the two opposite terms. Prepare it on the guard. Any fixed state of the remaining bits now stays exactly in the kernel and a Walsh readout has equal guards, satisfying every new clause. The product spectrum still has a positive eigenvalue at most $`2\mathop{\mathrm{gap}}\nolimits_+(H)`$. One can tensor this entire example with an independent evolving instance, for example the signed torus with a polynomial transport bound. Its evolution from the prepared spectator and the primary initial state is exactly the primary evolution on that factor. A proof requiring the minimum positive gap on the whole register fails on these systems even though the actual initialized trajectory succeeds. The example uses two high-occurrence guard bits, width five, and the specified initial preparation.

## At what tilt does low energy imply a word?

For two raw tests let $h(e,f)$ count the common variables with opposite forbidden signs. If $h=0$ their projectors commute, so their contribution to $H^2-H$ is nonnegative. For $`h>0`$, the norm of $`P_eP_f`$ is $`\lambda^h`$ by the tensor product of local overlaps. Define a nonnegative symmetric matrix $C$ with entries $`\lambda^{h(e,f)}`$ on conflicting pairs only and zero elsewhere. For any vector $z$, put $`a_e=\|P_ez\|`$. On a conflicting pair $`|\langle P_ez,P_fz\rangle|\le C_{ef}a_ea_f`$ by the angle between the two ranges. Hence $`H^2\succeq(1-\|C\|)H`$. This gives a uniform positive gap once the maximum conflict degree times $`\lambda`$ is bounded below one by a fixed constant. In particular bounded-occurrence raw clauses have a terminal interval of fixed width with this property.

There is also a word-loss test that permits NO instances. On any normalized (possibly mixed) state, with $m$ native tests and $`\Delta^2=m^{-1}\sum_e\|P_e(t)-P_e(1)\|^2`$, the triangle inequality on the direct sum of all tested vectors gives
```math
 \sqrt{\langle H(1)\rangle/m}\ \le\space
       \sqrt{\langle H(t)\rangle/m}+\Delta .
```
For mixed states use a purification. At the endpoint this energy is exactly the expected loss of the actually measured Walsh word. For a raw test on $k$ bits its projection distance is $`\sqrt{1-c^2}`$ with $`c=((1+t)/\sqrt{2(1+t^2)})^k`$. This also applies to a color *vertex*, whose forbidden two-bit word gives a rank-one local projector with $k=2$. For a color *edge* the two color differences have binary rank two and its four-bit violating projector has rank four. In natural coordinates the smallest cosine is $`c=((1+t^2)/\sqrt{2(1+t^4)})^2`$. Indeed each coset of the two color-difference rows factors into two paired-bit orbits, even or odd. Their normalized tilted violating directions have overlaps $`(1+t^2)/\sqrt{2(1+t^4)}`$ and 1, respectively, against their endpoint directions. The local projection distance is the maximum over the four orthogonal cosets, attained on the even-even coset. [Coset projections](affine-clause-projections.md)

On any NO instance whose minimum word loss is at least $`\gamma m`$, the inequality gives $`\lambda_{\min}(H(t))\ge m(\sqrt\gamma-\Delta)_+^2`$. For a fixed positive gap $`\gamma`$ this is extensive at all sufficiently late fixed tilts in the guarded color construction. Conversely an actually prepared state for which the displayed upper bound on the square root of the word loss fraction is at most $`\sqrt{\gamma-\eta}`$, $`0<\eta<\gamma`$, gives a word below the original threshold with probability at least $`\eta/\gamma`$, by Markov's inequality. The gap here must refer to the tested native representation, with any reduction loss rescaling included before verifying the source. The checker compares all four edge cosets and both two-bit vertex sites at rational tilts, then verifies the word-loss inequality against an independent Walsh transform of the measured state, including mixed inputs and an inconsistent family. There is still no proof that an affordable evolution from SAT reaches this energy or sufficient satisfying-word overlap on every YES. [Guarded starting energy](guarded-color-energy.md) · [Exact tangent and overlap controls](../experiments/tilted_tangent_transport.py)
