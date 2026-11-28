# Rare native words after an adaptive winding repair

On the frustrated four-row torus at \(t=2^{-256}\), any adaptive repair of radius \((1+1/280)w\) from \(R\) exact trivial-sector candidates has full reverse importance moment at least \(2^{w/64}/(2048R)\), for even circumference \(w\). The candidates may be mutually dependent. The editor can read the formula, use arbitrary computations and randomness, choose its input after seeing all candidates and complete the emitted differences by any native lift. At the smaller radius \((1+13t)w\) the lower bound is \(2^{7w/4}/(2048R)\). At that very radius, an independent exact target draw followed by clipping already gives exponentially small total variation error. Both conclusions concern the same printed law on the \(96w\) proper NO clauses. [Native torus and exact target draws](cold-clause-histograms-in-the-periodic-winding-sector.md) · [Total variation clipping estimate](straight-walls-on-the-cold-four-row-torus.md)

## Counting the horizontal edits left after winding is corrected

The column spin word \(x_j\) has four bits. Write \(v_s(x_j)=|\nu_s(x_j)|\) for the number of vertical primal defects, with the wrap edge twisted at \(s=1\) and untwisted at \(s=0\). The horizontal defects at join \(j\) are the mask \(x_j\oplus x_{j+1}\). Their Hamming weight is \(k_j\). Let
\[
                         K(x)=\sum_{j=1}^w (k_j\bmod2).
\]
The vertical parity in every column is even on the trivial input and odd on any valid target. At least \(w\) of the allowed edits change vertical edges. Each remaining horizontal edit can increase \(K\) by at most one. Thus if a valid output \(X\) lies within \((1+b)w\) edits of some input \(Y_i\), then \(K(X)\le K(Y_i)+bw\). The argument counts changes of actual axis-edge bits, including on paths with several crossings or with backtracking. [Column coordinates and both periods](fluctuating-winding-walls-on-the-cold-four-row-torus.md)

Write \(P_s\) for the normalized defect law in sector \(s\), \(Q\) for the editor's law, and \(C=\sum P_1^2/Q\). For any \(u\ge1\), Cauchy–Schwarz applied to \(u^{K(X)}\) gives
\[
                 C\ge
       \frac{(\mathbb E_1 u^K)^2}
            {R\,u^{2bw}\,\mathbb E_0 u^{2K}}.                       \tag{1}
\]
Indeed the second moment of the test under the editor is at most \(u^{2bw}\sum_i\mathbb E u^{2K(Y_i)}\). Missing support gives infinite cost. For an editor also emitting invalid records, set the test to zero there. Projection to the defect record bounds the complete-word moment from below. The global spin and all free pad bits cancel when sampled from the exact conditional lift.

## Evaluating the two tilted partition functions

A symmetric column transfer for \(\mathbb E_s d^K\) has entries
\[
 M_{s,d}(x,y)=t^{(v_s(x)+v_s(y))/2+k}d^{k\bmod2},
       \qquad k=|x\oplus y|.
\]
The expectation is \(\operatorname{tr}M_{s,d}^w/\operatorname{tr}M_{s,1}^w\). Each trace counts both global spin lifts. For even \(w\) the trace of a real symmetric matrix to that power is bounded below by the largest eigenvalue to the power \(w\), and above by sixteen times its spectral radius. This applies to the tilted matrices even when they have negative eigenvalues.

Take \(c=3/4\) and \(u=c/t\). Among the eight one-defect target columns, each column has its loop and two Hamming-distance-one neighbors. The induced row sums are at least \(t(1+2tu)=5t/2\). The positive vector on that principal submatrix, or its constant-vector Rayleigh quotient, gives this lower bound on the target Perron root. The untilted target has spectral radius at most \(t(1+t)^4\) by the row sums. Hence
\[
                \mathbb E_1 u^K
                \ge \frac1{16}\left[\frac{5/2}{(1+t)^4}\right]^w.
\]

For the trivial squared tilt, \(M_{0,u^2}(x,y)\) equals \(c^{2(k\bmod2)}t^d\) with
\[
               d=(v_0(x)+v_0(y))/2+k-2(k\bmod2)\ge0.
\]
At an odd join one column has odd spin weight and exactly two vertical defects, and \(k\ge1\). The power-zero entries are precisely the two loops at the uniform spin columns and their edges of weight \(c^2\) to the four nearest one-spin changes on each side. The two sets of four leaves are disjoint. Give the uniform sites test-vector weight one and all others weight \(13/40\). On the power-zero entries the maximal weighted row ratio is
\[
             \max\{1+4c^2(13/40),\ c^2(40/13)\}=277/160.
\]
The positive-power entries add at most \((640/13)t\) to any ratio. Thus the Perron root is below \(433/250\) at the printed activity. The untilted trivial normalizer is at least one after dividing its trace by two, by the two uniform constant records. This gives \(\mathbb E_0u^{2K}\le 8(433/250)^w\).

Inserting the bounds in (1) yields the finite certificate
\[
 C\ \ge\ \frac1{2048R}
 \left[\frac{(5/2)^2}{(1+t)^8(433/250)u^{2b}}\right]^w .              \tag{2}
\]
Before paying for edits the base has log greater than 1.85 bits. Since \(u<2^{256}\), the edit charge is at most \(512b\) bits per column. Directed rational log bounds give at least \(1/64\) bit for \(b\le1/280\), \(1/32\) bit for \(b\le1/288\), and \(7/4\) bits at \(b=13t\).

The leading small-activity constant of this particular test can also be optimized. For \(u=c/t\) at any fixed \(c>0\), the limiting target matrix after division by \(t\) has the eight-state nearest-neighbor cycle of weight \(c\) and a loop of weight one. The other entries vanish. The limiting trivial squared tilt consists of the two four-leaf stars just computed. Its Perron root is \((1+\sqrt{1+16c^4})/2\). The unpenalized base in the infinite-width pressure comparison therefore tends to \(2(1+2c)^2/(1+\sqrt{1+16c^4})\). Its maximum is at the unique positive root of \(4c^3-c-1=0\), by differentiating. At small activity this test obstructs extra radii of order \(w/\log(1/t)\). The minimum sufficient radius for polynomial reverse moment remains open.

A separate check uses total defect count \(D\). Here \(D(X)-w\le D(Y_i)+bw\). In (1) take \(u^{D-w}\) on target and \(u^{D}\) on input. For \(s\le1/32\) the trivial transfer with activity \(s\) has Perron root at most \(1+16s^4\). In the nonsymmetric transfer with row factor \(s^{v_0(x)}\), use a positive test vector one on uniform columns and \(3s^3\) elsewhere. Uniform row ratios are at most \(1+s^4+3s^3[(1+s)^4-1]\). Nonuniform row ratios are at most \(s^2[2s+3s^3(1+s)^4]/(3s^3)<1\). Take \(u=2^{109}\), \(s=tu^2=2^{-38}\) and \(\rho=tu=2^{-147}\). The target ground-state row sum at the tilted activity is at least \(\rho(1+2\rho)\). The natural-log exponent after canceling \(u^w\) is at least \(4\rho-4\rho^2-8t-16s^4-2b\log u>\rho\) for \(b\le2^{-153}\), with the same prefactor \(1/(2048R)\). This independently covers the total variation clipping budget.

## Pricing the clipped generator itself

Draw \(Y\) from the exact trivial sector and independently draw \(X\) from the exact target. Output \(X\) if the axis distance is at most \(L=\lfloor(1+13t)w\rfloor\). Otherwise toggle one of the four uniformly chosen straight walls into \(Y\). Pin the first spin when representing defects and let \(B\) contain the pinned difference words with twisted loss at most \(L\) on axis edges. Let \(A\) be the four straight representatives. The emitted defect law is exactly
\[
 Q_L(x)=P_1(x)(P_0*{\bf1}_B)(x)
       +\frac14\sum_{h\in A}P_0(x\oplus h)
                            [1-(P_1*{\bf1}_B)(x\oplus h)].
\]
The first term sums all accepted sources. Each fallback has the unique preimage \(x\oplus h\) and the displayed rejection probability there. The convolution is on pinned spin words under XOR. For a supplied \(x\), both ball masses are computable in polynomial bit time by carrying the distance used so far in the sixteen-state periodic transfer, up to \(L\). The two independent periodic draws and the native spin and pad completion are also exact. [Clipped sampler and marginal likelihood](../experiments/clipped_winding_repairs_on_the_cold_torus.py)

At width three the entire native law has 2,048 defect atoms. At width four there are 32,768. Integer Walsh convolutions compute their exact clipped probabilities. The table reports rounded values from exact rational sums. At the printed activity the coefficient of \(t^2\) in each displayed total variation value and the displayed normalized moment each have absolute numerical enclosure radius \(10^{-8}\).

| \(w\) | \(t\) | Hard radius | Valid difference words | Total variation from the exact lifted target | Full reverse moment |
|---:|---:|---:|---:|---:|---:|
| 3 | \(1/16\) | 5 | 28 | 0.00022495 | 2.19189507 |
| 4 | \(1/16\) | 7 | 52 | 0.00067956 | 18.23005181 |
| 3 | \(2^{-256}\) | 3 | 4 | \((6\pm10^{-8})t^2\) | \(9\pm10^{-8}\) |
| 4 | \(2^{-256}\) | 4 | 4 | \((12\pm10^{-8})t^2\) | \((1\pm10^{-8})2^{513}\) |

The checker compares the masked transfers and cutoffs with complete defect enumeration, audits every candidate parity change on the difference words, and checks the actual accepted and fallback outputs including nonminimal edits. At both activities the tilted finite traces agree with direct summation. It checks 100 native spin and pad lifts and the earlier independent-wall sampler uses the same lift routine. [Exact finite controls](../experiments/check_clipped_winding_repairs.py)

    python3 -B experiments/check_clipped_winding_repairs.py
