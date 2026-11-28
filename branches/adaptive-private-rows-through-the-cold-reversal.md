# Native loss through the physical selector reversal

On the positive consecutive-triple cycle at \(\gamma=1/3500\), start every microscopic site at zero and use the trailing-cover literal order. For every original choice of strengths, selector placement and physical ring order, the probability of reaching fewer than \(n/7000\) false native clauses by \(\log30\) sweeps is \(\exp[-\Theta(n)]\). The deadline also holds for \(\lfloor S\log30\rfloor\) discrete updates, where \(S\) is the microscopic site count. Its upper bound permits arbitrary causal selector choices at their own clocks. On the actual physical scan more than \(0.35N\) selectors are already one at \(\log2\) sweeps. By \(\log10\), more than \(n/4000\) raw-pin selectors and more than \(n/4000\) clause selectors have written one under a strict opposing vote and subsequently returned to zero under a strict agreeing vote. These population bounds have exponentially high confidence. [Previous \(\log24\) deadline](recent-selector-writes-before-a-cold-cycle-pass.md) · [Physical rows and strengths](interior-selector-marginal.md)

## Adaptive controls at the two ends of a private pair

Keep the two private spins and one spacer on each side in a four-site cell. At an inner update allow the binary truth of its private row to be chosen with knowledge of the site and the complete past. At either outer update allow any of the three exterior colors. Retain both physical factors and the actual field at every site. Disjoint cells cover all changed private copies, since the original bounds imply \(K\ge3\). Shifting the two outer coordinates absorbs the retained connector demands. This may change their initial colors. The central colors still start at zero. [Four-site construction and literal score \(H\)](recent-boolean-histories-of-cold-selector-votes.md)

For a function \(v\) on the 81 words form

\[
 B_c v(x)=\tfrac14\sum_{i=1}^4\max_{\alpha} E_\alpha[v(x^{i\leftarrow Y})].
\]

Here the maximum is over the boundary color or allowed inner truth for the selected site, with \(Y\) drawn from its printed heat bath. The subscript permits the truth to be fixed when a recent hold is known. Conditional on \(k\) rings in a time interval, \(B_c^k v\) upper bounds the best expected terminal value even when the controller knows \(k\) and the event times. Hence the Poisson sum with mean four times the interval length is an upper bound for a time slab. Compose the upper bounds backwards across successive slabs.

The score \(H={\bf1}_{u=0,v\ne0}-{\bf1}_{u=v\ne0}\) favors a change from true to false. For the independent field refreshes its mean after \(k\) uniformly selected cell updates is

\[
 h_k=-2/15+(14/15)(3/4)^k-(4/5)(1/2)^k .
\]

This follows by counting which of the two inner sites were hit. For both signs \(\sigma=\pm1\), the checker propagates \(1+\sigma H\) upwards with fixed-point integer arithmetic. For each \(0\le k\le64\) it evaluates all nine choices of outer initial colors with inner colors zero. At \(k=64\) it also takes the maximum over **all** words. Subsequent Bellman iterates preserve a constant upper bound, and the remaining field transient is at most \((14/15)(3/4)^{64}+(4/5)2^{-64}\). Thus the expected physical signed score, even for fully adaptive controls, is at most \(h_k+0.00054\) for sign plus and \(-h_k+0.00066\) for sign minus. The continuous-time reference is

\[
 h(q)=(2q/3)(1-6q/5),\qquad q=1-e^{-t}.
\]

It is the exact Poisson average of \(h_k\). [All jump counts and adaptive heat-bath code](../experiments/adaptive_private_rows_in_the_cold_scan.py)

The expectation bound yields exponential concentration across copies even if all controls react to all cells. For a cell with a signed terminal score of range \([-1,1]\) and a uniform upper bound \(U\) on its controlled mean from the allowed starts, Hoeffding's lemma bounds its optimal exponential moment at \(z\ge0\) by \(\exp(zU+z^2/2)\). For disjoint cells the joint optimal moment is bounded by the product of these bounds. To see this, let \(V_i(t,x)\) be the single-cell optimal expected exponential payoff with its specified terminal time, allowed controls and remaining slabs. The finite-state backward equation uses the sum, over its four clocks, of the maximum conditional expectation minus its current value. Its positive solution exists by finite-state dynamic programming. The product of the cell values, run forwards on their states with the remaining times decreasing, has nonpositive drift under every joint adapted choice. Each jump changes only its own factor, and all other factors are positive. Before a cell's start use its uniform initial upper bound as a constant, dropping to the actual value on entry. After its deadline freeze its realized payoff. This proves the product claim also for staggered tests with disjoint cells and with global Boolean rings fixed at prescribed times. For a cold start use the value at the known initial word; for a later start bound over all initial words.

If an assertion requires a truth to stay fixed on a slab, couple an auxiliary copy to the real one with its real exterior and the prescribed truth on that slab. Start from the same state and reuse its trit clocks and uniforms. On the asserted hold they agree throughout. The auxiliary process always has admissible controls, so the probability charged for a wrong vote and its hold is unconditional. A union over the finitely many candidate present words and affected copies then covers the real adaptive choice. No future Boolean label is conditioned upon.

For example, at a prescribed Boolean ring a given row of \(a\) copies has average \(H\) in

\[
 [\,h(q)-0.00066-\eta,\ h(q)+0.00054+\eta\,],\qquad \eta=1/2000,
\]

except with probability at most \(2e^{-a\eta^2/2}\). Every raw or gate test uses a bounded number of rows. The same price applies to each disjoint star in a simultaneous set of tests by the product proof, with one Chernoff multiplier per star.

For clarity, this implies a bound on the number of **distinct sites** with an exceptional ring in any fixed window of length \(L\). Color the bounded-degree overlap graph of the stars so the private copies within a color are disjoint. For any \(j\) sites in that color, the expected count of \(j\)-tuples of exceptional rings, one per site, is at most \((Lp)^j\) whenever \(p\) is the per-site price after union over eligible rows and directions. This is the rate-one Poisson factorial moment formula, integrating the joint bound at the prescribed centers' ring times. Extreme binary marks can be included by a union over the subset of marked centers, fixing their independent uniform marks before applying the trit bound. If \(Y\) counts the exceptional sites in a color of size \(m\), then \(E(1+z)^Y\le(1+zLp)^m\). Hölder over the fixed number of colors gives exponential concentration of the sum to any fixed density strictly above its mean bound. This argument also works for polynomially many windows of fixed length. Here \(a>591500000\), giving \(a\eta^2/2>73\).

## Actual selector switches

At a strict neighbor vote the difference between the counts of changing rows of the two signs has magnitude at least \(2J-2\), with at most \(8J+5\) rows in all. The subtracted two bound the number of currently violated work rows under either candidate bit. For

\[
 1/72\le q\le41/50
 \quad\hbox{or}\quad
 127/150\le q\le1
\]

the minimum magnitude of \(h(q)\) is \(82/9375\). The gap in exponent units of \(a\) is at least \((2J-2)|h|-(8J+5)(0.00066+\eta)>1/1000\) for all \(J\ge3\). The single probe costs at most one exponent. Thus at good rings the actual selector opposes a strict majority in the first interval and agrees with it in the second, allowing the adverse extreme mark as above. The separating time interval is \((\log(50/9),\log(150/23))\).

At all but \(O(\sqrt n)\) centers the eight neighbors are distinct. Put \(B(z)=\Pr\{\mathrm{Bin}(8,z)\ge5\}\). At a center's last ring \(s\) before \(\log2\), at least five untouched neighbors and \(s\ge\log(72/71)\) force an early one outside the exceptional sites. Integrating the independent clock patterns gives the fraction

\[
 \tfrac12\int_{1/2}^{71/72} B(z)z^{-2}\,dz >0.356 .
\]

For a return to zero, take the last two center rings before \(t=\log10\) at \(s\in[\log(72/71),\log(50/9)]\) and \(r\in[\log(150/23),t]\). If at least five neighbors stay untouched to \(r\), the center first writes one, then zero, and stays there until \(t\). The ordered last-two density is \(e^{-(t-s)}\,ds\,dr\). The clock certificate has probability

\[
 \tfrac1{10}(50/9-72/71)\int_{1/10}^{23/150} B(z)z^{-1}\,dz
 >0.000267 .
\]

The naked clock certificates concentrate separately on the pin and clause hosts by bounded overlap. Subtract the exceptional centers by the joint moment estimate. This proves the claimed excursion and reversion counts for every allocation of roles. At these deadlines the native loss is still above the passing threshold with exponential confidence.

## Native passage on the trailing-cover order

For the sixteen-clock game around a target triple retain all previous literal masks and exterior choices. For a zero-to-one change spoiling \(p\) rows and repairing \(m\), use the lower exponent \((p-m)h-p(0.00066+\eta)-m(0.00054+\eta)\) and the upper exponent \((p-m)h+p(0.00054+\eta)+m(0.00066+\eta)\), in units of \(a\). A strict margin beyond \(\eta\) forces the corresponding binary write outside a mark of probability at most \((341/342)^{a\eta}\). The unchanged case is exactly fair. Minimize the terminal triple-failure probability over the resulting bands, the common exterior raw choices for that update and every selector label. [Sixteen-clock Bellman proof](recent-selector-writes-before-a-cold-cycle-pass.md)

The backwards slab functions are bounded by one and give a submartingale lower comparison for the sum over triples. Freeze a root's value at one the first time one of its raw or gate sites has an exceptional ring. At that jump one dominates the prospective value at the update clipped to the allowed band. This permits charging each affected root only once. The terminal sum is at most \(f_t+5Y\), where \(Y\) counts distinct exceptional raw or gate sites. Each source belongs to at most five roots. The compensated jump bound of the sixteen-clock proof and the just-proved bound on \(Y\) give exponential concentration to fixed additive slack. On the next interval retain the terminal false triples whose three raw clocks are silent. Their mean survival fraction from \(\log D\) to \(\log E\) is \((D/E)^3\) and concentrates exponentially by bounded dependence.

| \(D\) | \(E\) | Lower probabilities at \(\log D\) for the three residues, in units of \(2^{-30}\) | Surviving millionths |
|---:|---:|---|---:|
| 24 | 28 | 327730, 196136, 349435 | 170 |
| 28 | 30 | 217957, 132198, 232824 | 147 |

Each row exceeds \(1/7000+10^{-6}\) after survival. The existing bound covers all earlier times. For the homogeneous physical process the number of steps by \(\log30\) reaches its floored mean with probability at least one half, independently of the update sequence. This transfers the hitting upper bound to that discrete deadline. The known early exact-witness trajectory costs only \(e^{-O(n)}\), giving the matching lower rate on the actual process. For any selection from \(R\) honest runs through this deadline with arbitrary additional physical completion, the full reverse importance second moment is at least \((1-0.55^N)^2 e^{\Omega(n)}/R\) by the target pass mass and Cauchy–Schwarz. [Rational checked deadlines and clock integrals](../experiments/check_adaptive_private_row_native_deadline.py) · [Early witness event](exact-witness-times-in-the-joint-scan.md) · [Target pass mass](completing-raw-words-on-the-full-spin-reduction.md)

## Ties with moving neighbors

There is a shorter hold test after sixteen sweeps. Suppose the selector currently has a tied neighbor vote and has kept its own value for the last \(h\) sweeps. Every equality implication that flipping the center would spoil was true throughout those \(h\) sweeps, even if its neighbor moved. Among the currently opposing incidences, let \(k\) have held their opposing label throughout this interval. At these at least \(k\) incidences the repaired implication was false throughout. The remaining repaired implications may have any truth history.

Start the cell game at an arbitrary word sixteen sweeps before the ring. Propagate the terminal payoff backwards through \(h\) held sweeps for the designated copies and through arbitrary control for the preceding \(16-h\). Work rows can use all sixteen sweeps of free control. The upward integer calculation encloses the complete Poisson sum by rounding coefficients upward through 192 rings and bounding the remaining tail by a geometric series, using \(4t\le64\) in each slab. With \(aJ\) copies per equality incidence, the expected sum of the signed equality scores divided by \(aJ\) has the following joint upper bounds for every \(d=4,6,8\).

| Held sweeps \(h\) | Held opposing incidences \(k\) | Upper equality score |
|---:|---:|---:|
| 1 | 2 | \(-0.00060\) |
| 2 | 1 | \(-0.00070\) |
| 2 | 2 | \(-0.00174\) |

The free work upper means per changing copy are below \(0.1339888\) for a repair and \(-0.1328599\) for a spoil. Thus in units of \(a\) all work gains cost below \(0.268\), or below \(0.00226\) if no more work rows are repaired than spoiled. If no work row changes their cost is zero.

Consequently a tied flip costs less than \(10^{-10}\) per prospective ring jointly with any of these observed histories:

* At \(J\ge512\), one opposing incidence held for two sweeps suffices, or two held for one sweep. Hold the center for the same duration.
* At every original \(J\), two opposing incidences held with the center for two sweeps suffice when no more work rows are repaired than spoiled. If no work row changes, one held opposing incidence suffices.

For the price, write \(-\alpha\) for the applicable table entry and \(w\) for the work upper bound. The margin in exponent is \(a(\alpha J-w)\). Spend nine tenths of it on the product-moment concentration for at most \(a(8J+5)\) copies, or \(8aJ\) for unchanged work. The remaining tenth minus the probe pays for the extreme mark. The respective exponents exceed 44 and 300 at the minimum allowed \(J\) in each case and increase with \(J\). There are at most \(2^{12}{8\choose2}\) choices of current word and designated incidences per test. This proves the stated price, also across multiple disjoint stars by the staggered product argument.

In particular for \(J\ge512\), a pass after \(30S\) discrete steps through a polynomial horizon requires more than \((3/25-10^{-6})n\) work selectors in the following count. Include those already one at the start of the preceding \(\lceil11S\rceil\) steps. Add the distinct work selectors newly activated there at a strict one-majority or at a tie evading both short hold tests. The previous distinct-writer bound supplies the required total. The new joint ring prices remove the exceptional sites with exponential confidence. One can conservatively use holds longer by \(10^{-6}\) in index-divided-by-\(S\) units by the uniform Poisson timing bound. These statements still leave the unrestricted probability of such an activation pattern, and of a native pass at a general polynomial deadline, open. [Recent-writer threshold](recent-selector-writes-before-a-cold-cycle-pass.md) · [Indexed Boolean history test](recent-boolean-histories-of-cold-selector-votes.md)
