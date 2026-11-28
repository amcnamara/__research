# Direct hyperplane rounding on the 21-row signed NAE block

The Gram matrix that minimizes total signed triangle correlation has many optimal realizations on the connected chain of 21-row blocks. Direct Gaussian hyperplane rounding has constant perfect-word probability for the published shared rank-three realization. At the specified minimum-Frobenius point of the same optimal face, each fixed reduction in loss below the mean has probability at most \(\exp[-\Omega(\sqrt k)]\) on a chain of \(k\) blocks. This rules out the direct randomized readout with polynomial retries at the small gap below. [Primary Gram construction](when-the-global-nae-gram-selects-an-odd-cycle.md)

## Loss seen by a single direction

Use the core vectors \(a,b,c\), primary variables \(z_e\) and private helpers \(w_{iet}\) of the original certificate. All optima satisfy
\[
 a+b+c=0,\qquad i-z_e+\tfrac32w_{iet}=0 .
\]
Draw a standard isotropic Gaussian normal in the span of the vectors and use the signs of its projections. Almost surely every scalar product is nonzero. The second equality forces each helper NAE clause to pass. The first makes the three core signs mixed, so only one primary per block, the one with equal core signs, can fail. The primary triple's signed correlations are \((-1/2,-1/8,-1/8)\). For three projected signs the indicator of monochromaticity is \((1+s_1s_2+s_2s_3+s_3s_1)/4\). Gaussian sign correlation at inner product \(c\) is \(2\arcsin(c)/\pi\), by the angle of the planar wedge where signs differ. Consequently the expected number of native failures per block at every optimal Gram is
\[
 p=\tfrac12-\tfrac3\pi\arcsin(1/8)=0.3803\ldots .
\]
The ordinary encoding of 21 NAE triples as 42 disjunctions has the same integer loss. Global literal switches preserve the calculation by changing the signs of the corresponding vectors.

In the published rank-three realization each block reuses the same three core vectors, possibly permuted, and the same perpendicular vector \(q\) with norm \(\sqrt{15}/4\). On edge \(ij\) with opposite core \(l\), \(z_e=l/4+q\). Accordingly all block failure indicators are identical under a common normal and the perfect probability is exactly \(1-p\). A generic normal in the common *core plane* succeeds deterministically: the equal cores' primary receives the opposite sign from \(l\). In this direction all helpers also have nonzero projections if ties with their finitely many lines are avoided.

## Concentration for the minimum-Frobenius Gram

Choose a different feasible optimal realization to bound the squared Frobenius norm. On each new block make the incoming shared core \(a\) its first unit vector. Using a fresh unit direction \(t\) perpendicular to all previously used directions, choose \(b=-a/2+(\sqrt3/2)t\) and \(c=-a/2-(\sqrt3/2)t\), with \(c\) the outgoing core. Use a second fresh direction for \(q\), then the preceding formulas and \(w_{iet}=-(2/3)(i-z_e)\). Consecutive entry and exit cores have inner product \(-1/2\). For variables in blocks at distance \(d\ge1\), their inner product has magnitude at most \(2^{-(d-1)}\). After the first exit, each subsequent transition multiplies projection onto an earlier vector by \(-1/2\); only the component along the last entry core can couple to that earlier vector. Count the 24 sites in every block, overcounting shared cores. The displayed optimal Gram has
\[
 \|G\|_F^2\le 24^2 k\left(1+2\sum_{d\ge1}4^{-(d-1)}\right)=2112k .
\]
Thus the minimum-Frobenius optimum satisfies \(\|G\|_{\rm op}\le\sqrt{2112k}\). This conclusion also holds for a computed exact optimum obeying the same norm budget.

Write \(y_i=\langle v_i,h\rangle\) and \(\phi_\eta(t)=\min(1,\max(0,t/\eta))\). In each primary row replace its failure indicator by
\[
 b_\eta(y_i,y_j,y_l)=
 \min(\phi_\eta(y_i),\phi_\eta(y_j),\phi_\eta(y_l))+
 \min(\phi_\eta(-y_i),\phi_\eta(-y_j),\phi_\eta(-y_l)).
\]
This lower bound agrees with the indicator whenever all three projected magnitudes exceed \(\eta\). The sum \(B_\eta\) over \(3k\) primary rows has mean at least \(pk-9k\sqrt{2/\pi}\,\eta\) since each projection is standard normal. Each site occurs in at most four primary rows. The Lipschitz constant of a row lower bound is at most \(2/\eta\) in its three scalars. Summing the row changes by Cauchy–Schwarz shows the whole sum is \(2\sqrt{12k}/\eta\)-Lipschitz in the site scalars. Their linear map from the independent standard Gaussian has operator norm \(\sqrt{\|G\|_{\rm op}}\). For fixed \(\delta>0\), choose a fixed \(\eta\) making the expectation discrepancy at most \(\delta k/2\). Gaussian Lipschitz concentration now gives
\[
 \Pr(f\le(p-\delta)k)\ \le\ \exp[-c_\delta k/\|G\|_{\rm op}]
 \ \le\ \exp[-\Omega_\delta(\sqrt k)] .
\]
Here \(f\) counts all raw failures. The first inequality holds at every optimal Gram, and the second uses the norm budget. The upper tail follows by adding to the smooth lower bound the number of near-zero coordinates counted with multiplicity, using Lipschitz tents equal to one on \([-\eta,\eta]\) and zero outside \([-2\eta,2\eta]\). Their summed mean is \(O(\eta k)\) and the same Lipschitz estimate holds up to an absolute constant. Thus \(f/k\) concentrates at \(p\) for this tiebreak. [Gaussian concentration for Lipschitz functions](https://perso.math.univ-toulouse.fr/ledoux/files/2023/11/GB-concentration-v1.pdf)

At an ordinary NO gap \(\gamma\) with \(21\gamma<p\), polynomially many direct draws at this Gram have superpolynomially small probability of hitting the actual passing threshold \(f<21\gamma k\). Above that constant the same family passes with high probability. At the original fixed strengths an unconditional *physical moment* obstruction covers every allowed \(\gamma\le1/8\). Use the event \(f<k/4\), which is strictly below \(pk\). At \(n=23k+1\) raw sites, \(m=42k\) ordinary clauses and \(N=\lceil\sqrt{n+m}\rceil^2\le70k\) selectors for large \(k\), the clamped comparison gives
\[
 \pi_X(f\ge k/4)\le
 v^N(1+\lambda)^{m+N+n}2^{-N}
 +v^N 2^n(1+\lambda)^m(2\lambda)^{k/4}.
\]
This uses one satisfying raw word of weight at least \(b_-^M2^N\). The original choices give \(v=1.01(1+\zeta)<1.02\) and \(\lambda\le2^{-768}\) from \(4\lambda^{\gamma/16}\le1/16\). Both terms are exponentially small. Selecting any returned word among \(T\) rounds has physical reverse second moment at least \((1-e^{-\Omega(k)})^2e^{\Omega(\sqrt k)}/T\), even with ideal conditional completion. [Clamped comparison](passive-start-raw-word-chains.md#two-bounds-after-fixing-a-raw-word)

## Deterministic directions and a repair

There are also rank-three optimal Grams on this family for which every generic global direction fails in a positive fraction of blocks. For each coordinate plane \(xy,yz,xz\) use \(s\) consecutive pairs of blocks with a single equilateral core triangle in the plane. Within a pair take opposite perpendicular vectors \(q\). The blocks can reuse an entry core by taking a second palette element as their common intermediate core and returning to the entry core. Use the \(y\)-axis for the entry core in the \(xy\) and \(yz\) groups, and the \(x\)-axis in the \(xz\) group. Two bridge blocks connect these groups, since the unit vector \((-1/2,-1/2,1/\sqrt2)\) has inner product \(-1/2\) with both the \(y\)-axis and the \(x\)-axis. Two vectors with that inner product can be the entry and exit cores of an equilateral triple. The whole chain has \(6s+2\) blocks.

For any unit direction \(h\) choose its largest coordinate in absolute value. In the group perpendicular to that axis, \(|h\cdot q|\ge\sqrt{15}/(4\sqrt3)>1/4\). Thus all three \(z_e\)'s have the same sign in one block and the opposite sign in its mate. The signs on the equal-core edge agree across the mates, so precisely one primary of each pair fails. This gives at least \(s\) failures at every generic normal, an asymptotic fraction of at least \(1/126\) of the native triples. Arbitrary adaptive selection of a global generic normal cannot repair this realization at smaller thresholds.

Every exact optimum nevertheless allows a native witness on this control by a local repair of the rounded signs. At each failed primary flip \(z_e\), and then set each of its at most six private helpers whose row now fails to the passing sign. No other primary, helper, or shared core is affected. This changes at most seven bits per failed primary. The representation supplies a cheap repair on these private contacts. On a shared residual a proposed repair has to control what the same change does to the other incident rows. [Finite checks](../experiments/direct_hyperplane_odd_cycle.py)
