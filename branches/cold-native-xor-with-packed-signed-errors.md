# Sampling the cold native XOR law with extensively many violated rows

On the connected degree-24 tripartite cores of the cold XOR sampler, an unknown subset of a publicly computable row packing can have arbitrary signs. The printed clauses suffice for exact expected-polynomial native sampling, deterministic relative counting and inverse-polynomial-accuracy clean preparation of the old word and its loss at \(\eta=2^{-256}\). Every minimum word and its loss are computable. There are inputs here where every assignment violates at least \(r/70\) of the \(r=8n\) XOR rows. These are genuinely frustrated instances with a linear optimum. Their native optimum lies between the perfect YES case and the verifier's \(r/4\) NO gap. [Four-phase sampler and uniform distance theorem](sampling-the-cold-native-xor-phases.md)

## Recovering the reference from the clauses

Each ternary row prints the four proper clauses forbidding its wrong parity, with exactly one failure at each violated row. Grouping by sorted public variable names gives the ordered rows of \(D\) and their signs \(y\). Greedily take a row if it meets no previously chosen row. The resulting \(M\) is determined by the scopes alone. Each selected row excludes at most \(1+3(24-1)=70\) rows including itself, so \(r/70\le |M|\le n/3=r/24\).

Write \(G\) for the four class flips and \(d(x)=\min_{g\in G}|x+g|\). We use a core satisfying the established \(|Dx|\ge(14/3)d(x)\) simultaneously for every \(x\). This holds with probability tending to one for the regular family. More generally one may erase any supplied row set \(M\) of maximum vertex incidence four. If \(D_{\bar M}x=0\), choose a nearest representative of support \(S\). Every odd row meets \(S\) and belongs to \(M\), so \(|Dx|\le4|S|\). The distance bound forces \(x\in G\). Hence the kernel stays exactly \(G\).

Solve \(D_{\bar M}h=y_{\bar M}\) by elimination, under the stated promise of consistency there. Compute the actual residual \(E=\operatorname{supp}(Dh+y)\) from all printed signs. In the packing family \(E\subseteq M\) and its maximum vertex incidence \(b\) is at most one. Under the more general erasure rule assume the measured \(b\) is at most two. For any nearest representative \(1_S\) of \(x+h\),
\[
 V_y(x)-|E|
   =|D1_S|-2|E\cap\operatorname{supp}(D1_S)|
   \ \ge\ (14/3-2b)|S|.                                            \tag{1}
\]
Each odd residual row charges an incident site of \(S\). Thus \(h+G\) are exactly the four minimizers, with loss \(|E|\). Taking \(E=M\) attains the extensive minimum claimed above.

Use the same graph of variables sharing a row and the same hereditary nearest-phase test on a connected component \(C\). Its new activity is
\[
      \eta^{|D1_C|-2|E\cap\operatorname{supp}(D1_C)|}
\]
if allowed, and zero otherwise. Distinct components touch disjoint row sets. The signed energy increments therefore add exactly. Their product, multiplied by the common ground factor \(\eta^{|E|}\), gives the absolute native weight at the emitted word. Whenever \(0<\eta\le1\) and \(\eta^{14-6b}\le2^{-84}\), (1) gives the same \(2^{-28|C|}\) activity envelope. This includes \(\eta=2^{-256}\) even at \(b=2\).

Choose a uniform center, draw the gas, and accept precisely at the assigned nearest center. Its acceptance \(A\ge1-2^{-8n}\) includes ties by their deterministic assignment. The absolute partition is \(4\eta^{|E|}Z_g A\). Division by \(2^n\) gives the normalized uniform-cube expectation. All insertion-ratio bounds and the reversible chart erasure apply with these signed activities. The clean state has amplitudes proportional to \(\eta^{V_y(x)/2}\) and includes the actual loss record. At \(\eta=0\) the absolute partition is zero whenever \(E\ne\varnothing\). The printed constructor accepts the option for packed errors and computes both the possible row packing and its true residual. [Signed sampler, count and gate inputs](../experiments/sampling_cold_native_xor_phases.py)

## A clean conditional reconstruction has exponential moment

Consider a matching \(E\) of nonzero residual rows and the proposal obtained by using clean conditional updates after learning \(h\). Retain the first-color site of every residual row, and expose every other old bit. The true and clean conditional laws on the retained sites each factor, since no row contains two first-color sites. The clean odds \(d\) of one such bit range from \(\eta^{24}\) to \(\eta^{-24}\). Flipping the sign of its one bad row multiplies them by \(\lambda\in\{\eta^2,\eta^{-2}\}\).

For any exterior proposal law using these conditionally independent clean bits the native reverse moment is at least
\[
 \left[1+\frac{\eta^{24}(1-\eta^2)^2}{(1+\eta^{26})^2}\right]^{|E|}. \tag{2}
\]
Indeed the exact conditional factor is \(1+d(1-\lambda)^2/(1+\lambda d)^2\). Complementation reduces to \(\lambda=\eta^2\). Its minimum on the odds interval is at the lower endpoint. Multiply the conditional factors, then sum over the exterior using \(\sum P^2/Q\ge1\). The exponential rate in (2) is positive at each fixed \(0<\eta<1\); it is extremely small at the final clause weight.

## Passing probability on the direct neutral path

At \(p=20r+4\), the direct path gives the inactive terms \(2^p+1\) and reference weight \(2^{2p}\eta^{V_y(x)}\) at an active old word. The original-strength microscopic upper comparison costs at most \(2^{9p/50}\) relative to the lower reference. One known minimum word supplies \(2^{2p-256|E|}\) denominator units. At most \(2^n\) old words fail the strict native passing threshold \(V_y<r/4\). Therefore for every matching residual the physical probability of an active passing word is at least
\[
  1-2^{9p/50+256|E|}\frac{2^p+1+2^{2p+n-64r}}{2^{2p}}
   \ \ge\ 1-2^{-p/4}.
\]
Here \(|E|\le r/24\), \(n=r/8\), and the numerator in the fraction is at most \(3\cdot2^p\). This is a statement about the physical readout on these intermediate-loss inputs. [Neutral path weights and microscopic comparison](uniform-packet-failures-on-redundant-xor-clauses.md)

There are also extensively frustrated inputs with the temperature obstruction. Take exactly \(\lfloor n/10^6\rfloor\) residual rows from the public packing. For \(\eta\ge1/64\) the signed-to-clean density ratio is at most \(\eta^{-2|E|}\le 2^{12n/10^6}\), by applying the weight comparison to both the numerator and denominator. The annulus \(S=\{0.09n\le d(x+h)\le0.49n\}\) consequently has probability at most \(2^{-n/24000}\) on the previously established good cores. For \(0<\eta\le1/64\), divide by one ground weight and apply (1) to bound the same probability by \(2^n(1/64)^{(8/3)0.09n}=2^{-11n/25}\). The zero-temperature limit is supported on the four minima.

For distance above \(0.49n\) the clean row-failure probability in the independent comparison is above \(0.499\). The Chernoff and class-total argument for the regular core excludes any word at this distance with clean loss below \(17r/64\), with probability tending to one. The additional strict inequality for the union over all words is \(2^8 3^{17}(1-2\cdot0.499/3)^{64}<1\). Changing the specified signs leaves loss at least \(r/4\) outside the annulus and inner region. Hence the uniform stationary level of mass \(w_0\) has, under any sequence of kernels preserving the same augmented scalar-temperature law with moves of size at most \(2n/5\),
\[
  \Pr(\text{pass by }T)\le 4e^{-n/5000}+(T+1)2^{-n/24000}/w_0 .
\]
A microscopic completion retaining a selected candidate from \(R\) such trajectories has full reverse moment at least \((1-2^{-p/4})^2\) divided by \(R\) times this probability bound. The result uses a positive but small fixed residual density. [Warm initialization and crossing argument](tempering-the-signed-native-xor-loss.md)

The 480-clause control recovers every residual on its public four-row packing, checking 524,288 signed energies, 32 normalized partition enclosures, 64 exact native draws and 12,004 assigned ties. An eight-row residual of incidence two has exact minimum eight. The separate clean-update test checks 12,288 signed one-port odds. [Reproducer and integer constants](../experiments/check_cold_xor_packing_errors.py)
