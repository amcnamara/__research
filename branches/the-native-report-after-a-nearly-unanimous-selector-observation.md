# The native report after a nearly unanimous selector observation

On the connected positive trailing-cover cycle, a single sufficiently late observation of almost unanimous selectors determines the original verifier at every time in a long following interval. This holds at every fixed original \(a,J,K,\ 0<\gamma\le1/2\), from microscopic zero. Take \(12\mid L,\ N=L^2,\ n=N/2\). No other coordinate is observed.

Let \(\beta=1/450,\ q=\beta\gamma/20000,\ W=\lceil2700\log(8/\gamma)\rceil\). Put
\[
 p=\tfrac12(342/341)^{-\lceil aJ(0.035+0.27/J)\rceil-1},
 \qquad B=\lceil\gamma/p\rceil,\qquad \delta=q/100 .
\]
Consider any time \(\sigma\ge17\) before a polynomial deadline at which at most \(\delta N\) selectors differ from a bit \(b\). Except on a common event of probability \(e^{-\Omega(n)}\), the following statements hold for **all** such times, even if selected after inspecting the trajectory.

* At all times in \([\sigma,\sigma+B]\) the total number of distinct selectors that have differed from \(b\) since \(\sigma\) is at most \(qN\).
* If \(b=0\), every state in \([\sigma+12,\sigma+B]\) fails the native verifier. If \(b=1\), every state in \([\sigma+W+2,\sigma+B]\) passes it.

Here \(B\) grows exponentially with the fixed physical strength and is independent of \(n\). The conclusion with \(b=1\) differs from the general mixed-template result in both its strength range and its guarantee for every reported state. The chance that the honest zero start reaches one of these selector populations remains open. [Mixed strict templates](native-passage-after-a-strict-selector-entrance.md)

At the original strengths the number of updates against a strict vote, counting also the irregular and probe rings, is at most \(10^{-30}pN\) in each late unit grid interval. Use that event simultaneously over the polynomial horizon extended by \(B+2\). Start with the minority at \(\sigma\), add all \(O(L)\) exceptional sites, and charge every subsequent first departure from \(b\) made against a strict vote. The resulting number of seeds is at most \(\delta N+O(L)+(B+3)10^{-30}pN\). Every remaining first departure has four earlier minority incidences, for either choice of \(b\). For a first-visit prefix \(D\) of size at most \(N/2\), the expansion bound yields
```math
       4(|D|-\#\text{seeds})\le |E(D)|\le(4-1/5)|D|.
```
The original \(a>169000/\gamma,\ J\ge3\) imply \(p<\tfrac12 e^{-133/\gamma}<\gamma/4\). Hence \((B+3)p<2\gamma\), \(B>W+3\), and $`20\,\#\text{seeds}<qN<N/2`$ for large \(n\). Crossing this last bound would produce a forbidden first prefix. The count of strict exceptions and the edge inequality are insensitive to interchanging the two labels. [All-strength rates](three-core-occupation-at-all-cold-cycle-strengths.md) · [First-visit edge accounting](active-components-before-a-late-cold-pass.md)

In the passive case the active population stays below \(N/512\). Every native pass requires a larger peak in the preceding eleven sweeps. In the active case use the all-active work loss \(V\), the sum of incorrect gates and false trailing rows for the printed order. The native loss satisfies \(f\le V\). The two-update repair gives \(V_{j+W}\le(1/4+54/1000)\gamma n\) at all qualifying integer endpoints \(j+W\). In each intervening unit interval let \(B_j,K_j\) count the envelope anomalies and the raw or gate rings touching a passive label up to the first exit above \(qN\). The cited uniform estimates give \(B_j,K_j\le\beta\gamma n/1000\), and only these rings can increase \(V\), by at most three. Starting at an integer endpoint therefore keeps \(f\le V<0.305\gamma n<\gamma n/2\) throughout the subsequent qualifying interval. These estimates are uniform on the original cold sample path and include arbitrary work when \(\sigma\) is observed. [Native peak and literal two-update repair](native-loss-after-the-private-pin-reversal.md) · [Work and contact estimates](selector-occupation-in-the-joint-scan.md)

The checker traces 161,280 selector updates on three printed tori in both label orientations. It verifies the edge inequality at each new departure, including 163 uncharged four-neighbor departures. It checks the native margins and the window lengths for five positive tolerances. [Checker](../experiments/nearly_unanimous_selectors_on_the_native_cycle.py)

    python3 -Bu experiments/nearly_unanimous_selectors_on_the_native_cycle.py
