# Selector votes during the cold-start reversal

Start the single-site heat bath on the positive consecutive-triple cycle with all Boolean and ternary sites zero. Every microscopic site rings at rate one. Write \(N=L^2\), \(L=\lceil\sqrt{2n}\rceil\), for the size of the Margulis–Gabber–Galil selector graph and \(A(t)\) for the number of selectors equal to one. Use the original fixed strengths and \(0<\gamma\le1/2\). For any fixed \(T\ge\log3\), with probability \(1-e^{-\Omega_T(n)}\),
\[
       A(t)>\tfrac{19}{25}e^{-t}N\qquad(\log3\le t\le T).
\]
In particular more than a quarter of all selectors are active at \(\log3\). More than \(3N/80\) remain active at \(\log20\), when the private rows already favor truth. The population stays above \(N/512\) throughout \([\log3,\log384]\); its integrated occupation there exceeds \(N/4\). These statements hold for every legal choice of roles, first literals and physical ring order on this source. [Compiler](interior-selector-marginal.md) · [Private weights and the native passing test](native-loss-after-the-private-pin-reversal.md)

## A strict local vote at the original strengths

At fixed private colors the false-to-true exponent in a body row is a sum of \(a\) variables
\[
 H={\bf1}_{u=0,\ v\ne0}-{\bf1}_{u=v\ne0},
 \qquad \text{with odds base }342/341.
\]
At time \(s\) let \(q=1-e^{-s}\), \(\theta=(341/342)^2\), and \(h(q)=(2q/3)(1-6q/5)\). At each refreshed endpoint use an independent field draw with probability \(\theta\), and the residual of its actual conditional otherwise. Reserve the field draw on every update. The reference endpoints use these draws and retain zero on untouched sites. The reference \(H\) has mean \(h(q)\). A pair with a residual last mark at either end is uncertain. Replacing its reference \(H\) by \(+1\) or \(-1\) gives independent upper or lower envelopes over the copies of a row, simultaneously valid on the actual trajectory. [Endpoint coupling](native-loss-after-the-private-pin-reversal.md#the-reversal-of-a-private-row)

The two envelope means are exactly \(h+b_+\) and \(h-b_-\), where
\[
 \begin{split}
 b_+(q)&=\tfrac{17}{15}q^2(1-\theta^2)+\tfrac43q(1-q)(1-\theta),\\
 b_-(q)&=\tfrac{13}{15}q^2(1-\theta^2)+\tfrac83q(1-q)(1-\theta).
 \end{split}
\]
Indeed the reference means given both, only left, or only right refreshed are \(-2/15,0,2/3\), respectively. Put \(b=\max(b_+,b_-)\). For a bundle of \(m\) copies its average actual exponent differs from \(h\) by at most \(b+\eta\) outside an exogenous event of probability \(2e^{-m\eta^2/2}\). Apply this bound at a selector clock, which is independent of the private clocks and marks used in these envelopes.

Here \(a>169000/\gamma\ge338000\) and the integer \(J\) is at least three for large \(L\). To see the last assertion from the compiler condition \(Jh\!_{\rm exp}\ge6\), cut the bottom \(\ell=\lfloor L/2\rfloor\) rows. Only the two vertical generators cross. The shifts \(2i,2i+1\), over all columns \(i\), cover each residue twice. Counting both directions across the cut gives \(4\ell(L-\ell)\) boundary edges. Thus \(h\!_{\rm exp}\le4(L-\ell)/L\le2+2/L\).

At one selector, each incident edge contributes two alternative bundles of \(aJ\) copies, one per implication. A disagreement selects one false bundle; an agreement selects none. Outside the equality rows at most five work rows can change. For either selector value at most two of the changing work rows are false, since at most one of the four clause guards is false and each host has only one work role besides its reward. The source trailing row does not depend directly on the selector. Exclude the single probe site.

For \(1/8\le q\le2/3\), take \(\eta=1/200\) for equality bundles and \(1/125\) for work rows. On the good envelopes all work exponents are positive. Against at least two more neighbors at zero than at one, the exponent favoring an active update is at least
\[
 a\{J[2h-8(b+1/200)]-2(h+b+1/125)\}>a/100 .
\]
For the numerical bound take \(J=3\): each polynomial \(4h-26b_\pm-24/200-2/125\) is concave and exceeds \(1/100\) at both endpoints. Also \(h>b+1/125\) throughout by the same concavity check. This verifies positivity of the coefficient of \(J\). The same estimate with exchanged labels gives the opposite of either strict neighbor majority during this interval. Dropping selector loops removes two incidences per loop, so a strict vote always has margin at least two; degrees and votes count parallel edges with multiplicity.

There are at most sixteen equality bundles and five work rows. The chance of an adverse envelope or a binary mark outside the interval forcing the early one is bounded by
\[
       32e^{-aJ/80000}+10e^{-a/31250}+(341/342)^{a/100}<1/100 .
\]
This event can be tested from private clocks, field draws, and the independent selector mark alone. Holding the reward, raw bit and private gate at zero is unnecessary. In particular the bound still applies when the other neighbors have already responded to this selector.

## Activation on the actual joint trajectory

Except at \(O(L)\) vertices, all eight neighbors are distinct and different from the center. For the horizontal neighbors a coincidence requires equality between two of \(0,\pm2j,\pm(2j+1)\) modulo \(L\). Nonidentical affine expressions with equal slopes cannot coincide for \(L>1\); otherwise there are at most four solutions per pair. The same count holds vertically with \(i\). Horizontal and vertical neighbors can coincide only at a loop.

Let \(s\) be the last ring of a regular nonprobe center before \(t_0=\log3\). Restrict \(s\) to \([-\log(7/8),t_0]\). If at least five neighboring clocks have not rung before \(s\), the center faces at least five actual zeros. The early vote then sets it to one on the sufficient mark event just proved. These five silent neighbors need not be specified in advance. The private-envelope event is independent of the neighboring selector clocks and the center ring schedule. For \(z=e^{-s}\), the mean sufficient indicator at \(t_0\) is at least
\[
 \frac{99}{100}e^{-t_0}\int_{1/3}^{7/8}
       \Pr\{\operatorname{Bin}(8,z)\ge5\}\,\frac{dz}{z^2},
 \qquad
 \int_{1/3}^{7/8}\cdots=\frac{3553404751}{4586471424}.
\]
The density of the last ring is \(e^{-(t_0-s)}ds\). Its earlier rings are unrestricted. Each indicator is determined by its own center and neighboring clocks, its incident private bundles and its host rows. Indicators at selector graph distance greater than two read disjoint randomness; this remains true when their private pairs are physically adjacent. Coloring the bounded-degree dependency graph and applying bounded-variable concentration gives more than \(0.765Ne^{-t_0}\) certified actual ones with probability \(1-e^{-\Omega(n)}\). The strict constant absorbs the exceptional sites.

Given the history at \(t_0\), the certified ones that remain untouched up to a later \(t\) have independent survival probability \(e^{-(t-t_0)}\). At a fixed \(t\le T\) a binomial lower tail gives more than \(0.764Ne^{-t}\) such survivors except with probability \(e^{-\Omega_T(n)}\). Apply the bound on a grid of mesh at most \(1/300\), including the final time. The surviving set decreases between grid points and \(0.764 e^{-1/300}>0.76\). Integrating gives \((19/25)(1/3-1/384)N>N/4\) units of activity through \(\log384\). The proof follows labeled sites of the microscopic random scan, so concentration of its independent Poisson update count also transfers the excursion to the discrete scan, with any fixed slack in the two endpoint times.

## Later strict majorities and the remaining tie test

After \(s\ge\log1000\), the late work-row band \([-4a/25,-a/10]\) fails with probability at most \(2e^{-a/8192}\) per row. For \(q\ge999/1000\), \(h(q)\le-33/250\), and \(b_\pm(q)<19/1000-1/180\). Use \(\eta=1/180\) on the equality bundles. A strict majority favors *agreement* by an exponent at least
\[
       a[J(2\cdot 33/250-8\cdot 19/1000)-2\cdot4/25]
                      \ge 2a/125 .
\]
Thus every actual update contradicting a strict majority at a nonprobe site is contained in an exogenous clock-time event of probability at most
\[
 32e^{-aJ/64800}+10e^{-a/8192}+2(341/342)^{2a/125}
       \le44 e^{-a/21600}.
\]
The last two endpoint intervals for the uniform mark allow either winning label. In every unit interval starting at \(\log1000+j\), \(j\) a nonnegative integer up to a polynomial deadline, there are at most \(100e^{-a/21600}N\) such contrary updates with probability \(1-e^{-\Omega(n)}\) simultaneously. For this count integrate the sufficient events against each site's rate-one clock. Counts on disjoint stars have bounded dependence and each site count is dominated by a Poisson variable of mean one. In each dependency color the log moment generating functions are bounded by \(z\) times the individual means plus \(O(z^2)\), uniformly at small \(z>0\); exponential Markov and a union bound over the colors and intervals give the stated bound.

On every even side \(L\), the selector word \(t_{ij}=i\bmod2\) has just two opposing incidences at each site, from the odd horizontal shear. The only ties are the four sites with \(2i=2j=0\bmod L\); all other sites have a strict majority for their own bit. Keeping the incumbent on ties therefore preserves this mixed word under every ideal majority update. Its existence leaves the selection of a basin by the cold dynamics undecided. The cold excursion above precedes the late necessary-window test. For example, at any fixed \(\gamma<2/384^3\), untouched raw triples still prevent a native pass through \(\log384\) with probability \(1-e^{-\Omega(n)}\), even as the stated selector excursion occurs. The probability of a later native pass from zero remains open. [Untouched-triple proof](cold-joint-scan-on-the-positive-triple-cycle.md#clause-loss-and-an-explicit-early-witness-event) · [Stopping-time bounds](selector-occupation-in-the-joint-scan.md) · [Exact checker](../experiments/selector_votes_after_pin_reversal.py)
