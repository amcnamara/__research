# Sampling the paired words of plane four-switch completions

On a plane graph with \(m\) edges, the uniform pairs of a legal completion and a perfect word project exactly to the \(q=4,v=2\) random-cluster distribution. At fixed decorated native activity \(t=2^{-256}\), copying each sparse signed clause \(k\) times gives effective raw error activity \(y=a^k\), where \(a=H_0H_2/H_1^2\). For all members of the plane four-switch family there is a two-way sampling reduction once \(m^2y^2\) is small. A connected family of plane triangles proves the worst-case scale sharp. On plane cycles a different scale holds, and both families have exact full native samplers at every \(0\le y\le1\) arising from a physical activity. [Signed comparisons and exact-count reductions](counting-perfect-words-on-plane-four-switch-completions.md)

## The price of projecting to perfect comparisons

For a mode \(A\), let the lengths of the rings measured in selected comparisons be \(l\), so that \(\sum l=2m\). Its unnormalized weight is \(2^{c(A)}R_A(y)\), where
\[
 R_A(y)=\prod_l B_l(y),\qquad B_l(y)=\big((1+y)^l+(1-y)^l\big)/2.
\]
The private scale \(K_{8mk}\) is common. The conditional distribution given *zero raw comparison errors* is exactly the uniform perfect-pair law on modes and wire colors, followed by the genuine positive-temperature physical conditional on those named bits. The helper bits can still make errors. Write \(Z_m(y)\) for the private-scale-divided partition. Then \(Z_m(0)=N_0\) counts raw perfect pairs.

Every \(B_l\ge1\), and \(B_l(y)\le\cosh(ly)\le\exp(l^2y^2/2)\) since \(1\pm y\le e^{\pm y}\). Thus
\[
 1\le Z_m(y)/N_0\le e^{2m^2y^2},\qquad
 \Pr(\text{some raw error})=1-N_0/Z_m(y)\le 2m^2y^2 .
\]
An approximate random-cluster sample, fair ring colors and the literal private conditional therefore give the amplified full physical law to the sum of the input error and \(2m^2y^2\) in total variation. Conversely, project a native sample and repair any raw failure to an arbitrary legal pair. It has the same bound against uniform perfect pairs. Relative counts transfer at the displayed multiplicative factor after removing the known native scale. Taking \(k=O(1+\log(m/\epsilon))\) gives these conversions at specified inverse-polynomial accuracy; the fixed physical strength enters their constant. These are reductions for the specified amplified inputs.

The approximate random-cluster sampling and relative-counting tasks themselves are equivalent at inverse-polynomial accuracy on plane graphs. For an edge, the probability of absence conditioned on the other edges lies in \([1/3,2/3]\), by comparing the two subset weights according to whether its endpoints are connected. Estimate the probability of the all-absent word as the product of these conditional marginals on the successive deleted graphs. Their reciprocal times \(4^{|V|}\) is the partition. Inverse-polynomial marginal accuracy, polynomial sample repetition and a union bound give any specified relative error with bounded failure probability. Conversely the deletion and contraction partition ratios sample successive edges to the sum of the single-step errors. Components separate. Loops and bridges use their explicit independent probabilities. The exact Tutte hardness by itself settles neither of these approximation tasks.

## Two exact thermal samplers

On the primal cycle \(C_m\), \(A\ne E\) is a forest. Each interval component of \(j\) vertices has one boundary ring of length \(2j\) comparisons. On \(A=E\) there are two rings of length \(m\). For \(r=(1-y)/(1+y)\) and a marker \(z\) per selected primal edge, the partition divided by \((1+y)^{2m}\) is
\[
 \operatorname{tr}(T_z^m)+2(rz)^m,\qquad
 T_z=\begin{pmatrix}1+z&r^2\\1&(1+z)r^2\end{pmatrix}.
\]
To verify the trace, assign a binary spin to each interval, weighting each vertex of spin one by \(r^2\). A neighboring equal-spin pair can use or omit its edge, while unequal spins omit it. This also assigns the full edge set weight \(z^m(1+r^{2m})\). Its actual two-ring weight needs the extra \(2(rz)^m\). Taking \(z=1\), choose the exceptional full mask with its displayed mass, or use cyclic two-state matrix backtracking and independent fair decisions at equal-spin pairs. Given the mask, use the parity-conditioned wire draw and the conditional table of each numbered private block. This is an exact rational full sampler including all copies.

In particular
\[
 Z_m(y)=\lambda_+(y)^m+\lambda_-(y)^m+2(1-y^2)^m,\qquad
 \lambda_\pm(y)=2(1+y^2)\pm\sqrt{1+14y^2+y^4}.
\]
At \(y=0\), \(N_0=3^m+3\). Since \(\lambda_+(y)=3+9y^2+O(y^4)\), if \(y\sqrt m\to c\ge0\) the probability of zero comparison errors converges to \(e^{-3c^2}\). The raw success probability tends to zero for fixed \(y>0\), even though the perfect-word decision is always YES.

For the second family join \(n\) triangles at one vertex, concatenating their dart rotations there. Cutting a fixed exterior wire on each petal and reconnecting in circular order splices its marked ring into one common ring. Every other ring remains within its petal. Thus the common length is the sum of \(n\) marked lengths, each at least two. At zero activity the one-petal histogram, counted with its two orientations per ring, is

| Marked length | 2 | 3 | 4 | 6 |
| --- | ---: | ---: | ---: | ---: |
| Perfect pairs | 12 | 4 | 8 | 6 |

For a triangle state with marked length \(d\), let \(B\) be the product of \((1+y)^l+(1-y)^l\) on its *other* rings. Sum \(B(1\pm y)^d\) over the eight triangle masks to obtain \(L_\pm(y)\). The full compiled raw partition is \(L_+(y)^n+L_-(y)^n\). Choose the global sign with these two weights and sample all triangle masks independently from their indicated eight-entry tables. Completing colors and private bits as above gives a second polynomial-time exact sampler. Here \(L_\pm(0)=15\) and \(L_\pm(y)/15=1\pm(52/15)y+O(y^2)\), from the marked-length histogram and the evenness of the other factors. If \(ny\to c\ge0\), the probability of zero raw errors tends to \(1/\cosh(52c/15)\).

For every mode of this connected bridgeless graph, \(R_A(y)\ge1+\binom{2n}{2}y^2\). With \(m=3n\), the general upper bound and this lower bound give the sharp worst-case copy scale for raw-error probability at most \(0<\epsilon\le1/2\):
\[
 k=\frac{\log m+\tfrac12\log(1/\epsilon)+O(1)}{\log(1/a)}
\]
up to integer rounding and the minimum one copy. The exact samplers show that a low probability of a perfect raw word can coexist with inexpensive full thermal sampling.

## The cost of starting from fair completion modes

On \(C_m\) the ground probability of a particular mode with \(j\) selected edges is
\[
 p_j=\frac{2^{m-j}+3[j=m]}{3^m+3}.
\]
Equivalently, use independent \(1/3\)-bits with weight \(3^m/(3^m+3)\) and otherwise take the full mask. A proposal drawing fair modes and then sampling the correct conditional word has reverse importance moment \(\sum P^2/Q=2^m(5^m+15)/(3^m+3)^2\), of exponential order \((10/9)^m\). Selecting from a menu of \(M\) fair masks with arbitrary dependence and arbitrary completion still costs at least this value divided by \(M\): each mode has proposal mass at most \(M2^{-m}\), and marginalizing the completion only lowers the moment.

Let the chosen fair mask be editable in at most \(h\) bit positions. For \(h\le(1/6-\delta)m\), the binomial tail bound says that with probability \(1-e^{-\Omega_\delta(m)}\) every member of a polynomial menu has weight greater than \((1/2-\delta/3)m\). The target has weight at most \((1/3+\delta/3)m\) with probability tending to one. Total variation tends to one, and the reverse moment is exponential by Cauchy–Schwarz on this event.

Already \(h=\lfloor m/6\rfloor\) suffices for an **exact** ground-mode sampler with constant expected fair candidates. First take \(m=6n\). With probability one half keep the fair mask. Otherwise erase \(n\) of its ones uniformly, or all its ones if fewer. All weight layers remain uniform. Write \(U_j=\binom{6n}{j}/2^{6n}\), \(D_j=\binom{6n}{j}(1/3)^j(2/3)^{6n-j}\). For \(j\ge\lceil6n\log_2(4/3)\rceil\), the identity part of the proposal supplies at least \(D_j/2\). Below that cutoff its shifted part supplies at least \(U_{j+n}/2\). The ratio \(R_j=U_{j+n}/D_j\) satisfies
\[
 \frac{R_{j+1}}{R_j}=\frac{2(5n-j)(j+1)}{(j+n+1)(6n-j)} .
\]
Up to \(j=3n\), its minimum is at \(2n-1\) for \(n\ge1\). Indeed the numerator minus denominator has sign given by the concave quadratic \((j+1)(6n-j)-n(6n+j+2)\), negative at \(2n-2\), positive at \(2n-1\) and \(3n\). Stirling's formula gives \(R_{2n-1}\to2\sqrt2/3\). These strictly positive finite ratios are uniformly bounded below. The remaining \(m\bmod6\) bits can stay fair at a bounded likelihood cost. The full-mask atom is also covered, since its total probability is at most \(4\,2^{-m}\). Consequently there is an absolute constant \(C\) with \(P\le C Q\) pointwise. The exact maximum likelihood ratio is computable by checking \(O(m)\) weight pairs, allowing exact rejection sampling with constant expected trials. A hard budget of \(O(\log(1/\epsilon))\) trials suffices for error \(\epsilon\).

At the natural cycle thermal scale \(my^2\le B\), the same edited proposal with an exact *thermal* conditional on its chosen mask has bounded full reverse moment. The square of each \(B_l(y)\) is at most \((1+y^2)^l B_l(2y/(1+y^2))\), by the two-point second-moment inequality. Thus the full moment is at most
\[
 C(1+y^2)^{2m}\frac{Z_m(2y/(1+y^2))Z_m(0)}{Z_m(y)^2}\le 4C e^{14B}.
\]
Here \(\lambda_+(u)\le3+9u^2\), and \(Z_m(y)\ge Z_m(0)\). The thermal conditional assigns positive probability to imperfect raw comparisons and to their full private completions.

For a fixed \(r\in(0,1]\) the strict total-variation edit threshold on the cycle can also be read from the same two-state matrix. Let \(\Lambda(z)\) be the positive top eigenvalue of \(T_z\) and \(\rho=\Lambda'(1)/\Lambda(1)\). The target mode density concentrates exponentially around \(\rho\), by the positive analytic moment generating function \(\operatorname{tr}(T_{e^\theta}^m)+2(re^\theta)^m\) near zero and the exponential Markov bound. A polynomial fair menu and fewer than \((1/2-\rho-\delta)m\) edits miss the target. Conversely, use a fair mask for the equal-spin coins in the exact two-state sampler and erase its ones at disagreements. The exceptional full-mask branch is exponentially rare. On the trace branch the edit count concentrates exponentially around \((1/2-\rho)m\): its moment generator multiplies both off-diagonal transfer entries by \((1+e^\theta)/2\), and its mean is the fair count minus the retained count. Clipping above \((1/2-\rho+\delta)m\) gives exponentially small total variation after true conditional completion. The sharper pointwise rejection guarantee above concerns the ground threshold.

## Verification

The independent replay compared 39,336 spin/subset histories, 18,720 joined masks and 215,006 fair-mask edit transitions. It checked 238 exact domination constants, 1,512 thermal moment terms and 16 complete positive-temperature native words on 33,600 numbered rows. At the two displayed critical scales the zero-error probabilities had millionths floors 52,542 and 50,477 on cycles of lengths 225 and 900, and 61,529 and 62,165 on 100 and 400 joined petals. [Algorithms](../experiments/sampling_plane_four_switch_words.py) · [Literal checks](../experiments/check_sampling_plane_four_switch_words.py)
