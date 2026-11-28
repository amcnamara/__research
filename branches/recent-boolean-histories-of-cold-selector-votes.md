# How recent Boolean values determine a microscopic selector vote

Consider the all-zero start on the connected positive consecutive-triple cycle at \(\gamma=1/3500\). Use the original fixed strengths and the Margulis–Gabber–Galil selector graph, with any legal allocation of roles and any physical ring order. A clock has rate one in sweep time. A selector's recent Boolean history gives an estimate of its actual log odds at its next ring. The estimate needs at most twelve Boolean sites, sixteen sweeps, and a heat bath on four ternary spins. On the trailing-cover order this gives a necessary test for native passage using only the Boolean update record and its discrete indices. [Physical compiler](interior-selector-marginal.md) · [Earlier passage and strict-majority bounds](recent-selector-writes-before-a-cold-cycle-pass.md)

The earlier consecutive-run construction exhibited a held tie at \(J\ge512\) where integrating the colors reverses the microscopic preference. Here every private placement admits a recent-history estimate. When the same number of body rows would become true and false, a sixteen-sweep hold of the affected truths strongly favors the incumbent. If those same truths had their opposite values until one recent center flip, the actual vote strongly favors flipping back for at least the next eighth of a sweep. The statements price a wrong update jointly with its specified history at an independent selector clock. A rare selected history can itself convey information about the private spins. [Earlier held-tie construction and its positive-density occurrence](held-selector-ties-after-the-cold-reversal.md)

## Reading a row with its two adjacent spacers

Write \(H={\bf1}_{u=0,v\ne0}-{\bf1}_{u=v\ne0}\) for a body edge's contribution to the base-\(342/341\) log odds when a true row is spoiled. A repair contributes \(-H\). Let \(R,S_b\) count the body rows repaired and spoiled by flipping the current selector, with equality multiplicity \(J\) included and private repetition \(a\) omitted. The number of changing body copies is \(M=a(R+S_b)\). The optional neutral probe contributes an additional exponent of absolute value at most one. A selector has \(d\in\{4,6,8\}\) nonloop incidences, counted with multiplicity. Exactly one implication per incidence changes, giving \(M\ge adJ\ge12a\). Here \(a>169000/\gamma\) and \(J\ge3\) for sufficiently large side lengths. The affected clauses depend on the center, its at most eight neighbors, its reward, and at most one raw and one gate bit. [Printed row counts and strength bounds](selector-votes-through-the-cold-pin-reversal.md)

Keep \((l,u,v,r)\) around each private pair, taking one intermediate spacer from either side and deleting the two exterior edges. These four-site sets are disjoint across private copies. Indeed \(K\le2\) would give \(\rho^{D_0}\ge1+3a/(1024^2-1)>1.01\), contrary to the physical choice. Retain the printed shifts \(b_1,b_2\) on the two surviving spacer edges. For control \(c\in\{0,1\}\) the unnormalized reference atom is

\[
 (1,2,2)_u(341+{\bf1}_{u=cv})
 (341+{\bf1}_{l-u=b_1})(341+{\bf1}_{v-r=b_2}),
\]

where the spacer differences are modulo three. Summing the spacers costs the same constant at every \(u,v\). In the reference stationary law \(\pi_c\),

\[
 E_{\pi_0}H=-u_0=-340/2559,\qquad
 E_{\pi_1}H=-v_1=-343/2560.
\]

Couple a real cell and a reference with the same proposed control path. Every conditional on either side contains the site's normalized field law with coefficient \(\theta=(341/342)^2\). At a field mark use the same draw. At a residual mark use the same uniform quantile for the two residual conditionals. Put \(\epsilon=1-\theta\). A flag at a site may be cleared on every field mark. On a residual mark set a boundary flag to one and an inner flag to the OR of its two neighbor flags. This dominates all disagreements while the proposed control path agrees with the real one. The flags use only the cell's four clocks and independent marks. In particular the two ends of a deleted physical edge can be treated by different cell comparisons.

Let \(q(s)\) and \(v(s)\) bound the boundary and inner flag probabilities. Their upper drift equations are \(q'\le-q+\epsilon\) and \(v'\le-v+\epsilon(q+v)\), taking maxima over the two respective sites. A stationary supersolution is \((\epsilon,\epsilon^2/(1-\epsilon))\). Starting from arbitrary discrepancies, adding \(e^{-(1-2\epsilon)s}\) to both coordinates gives a supersolution above the initial values. Starting both copies at the microscopic zero only the stationary supersolution is needed. For a fixed signed row score use the reference score when both inner flags are clear, and use respectively \(+1\) and \(-1\) otherwise. The expected upper or lower error relative to the reference is at most \(4v(s)\). Consequently the error for sixteen sweeps from arbitrary initial cells, or any time from the common zero, is less than

\[
 4\left[\frac{\epsilon^2}{1-\epsilon}+e^{-16(1-2\epsilon)}\right]
 < 7/50000 .
\]

For every fixed program these upper scores are independent across the \(M\) private copies, and so are the lower scores. They lie in \([-1,1]\).

## Choosing a program on the actual path

At a prospective selector ring at time \(t\), form the local Boolean record since \(\max(0,t-16)\). For each currently changing row start the reference at zero at that left endpoint and evolve with its recorded truths, using its four rate-one heat baths. Average the expected signed row scores over the \(M\) copies to predict the flip odds. Orient the resulting number toward writing one, reversing its sign when the incumbent is one, and call it \(m_1\).

Condition only on the times of the at most twelve local Boolean clocks in this preceding interval, under the Palm law of the current ring. If there are \(B\) such rings, the actual local history is one of at most \(2^{12+B}\) initial-value and update-label programs. For each candidate use its own present set of changing copies, directed row scores and truth schedules. Couple its references using the real trit tapes. A union over candidates is valid even when the real Boolean labels depend on those tapes. As \(B\) is Poisson of mean at most 192, the probability of an anomalous envelope is bounded by

\[
  2^{13}e^{192}\exp[-12a(3/10000)^2/2]< e^{-110}.
\]

Here Hoeffding is applied to one upper and one lower envelope per program. Off this event the actual log odds of one, divided by \(M\log(342/341)\) in natural logarithms, differ from \(m_1\) by at most \(7/50000+3/10000+1/M\). A score of at least \(1/2000\) therefore writes one except on the anomalous envelope or an additional extreme uniform mark of probability at most \(e^{-1200}\). The negative threshold gives the opposite label. This estimate includes the probe and starts at time zero.

The test can use \(k/S_{\rm phys}\) as its timestamps in the discrete scan, where \(S_{\rm phys}\) is the number of microscopic sites. Embed each step at the successive arrivals of a rate-\(S_{\rm phys}\) process. Up to any polynomial deadline, all elapsed times between indices at most \(17S_{\rm phys}\) apart differ from their index separations divided by \(S_{\rm phys}\) by at most \(\delta=10^{-9}\), except with probability \(e^{-\Omega_\delta(n)}\). The exponential waiting-time Chernoff bound with threshold \(\delta S_{\rm phys}\) for the unscaled sums is uniform over these lengths; take a union over all pairs and include the initial time.

At a given selector ring discard the exogenous exception of more than 512 local Boolean rings in the preceding 17 sweeps, which has probability less than \(e^{-140}\) by the Poisson bound with mean 204. On aligning the terminal times, each recorded Boolean change moves by at most \(\delta\). The two reference programs can disagree in control on a set of times of total length at most \(512\delta\). A common reference coupling is preserved unless an inner clock rings in this set. If the two initial times at zero are misaligned, their separation is at most \(\delta\), costing at most four further clock rates times \(\delta\). Thus the two predicted scores differ by at most \(4(512)\delta+8\delta\), including the factor two for the range of \(H\). Events near either window endpoint are covered by clipping their shifted intervals there. This leaves an extreme-mark cost at most \(2e^{-1100}\) at the same thresholds. The indexed test reads the Boolean values at the start of the window and their subsequent writes.

## A settled tie and a recent reversal

When each currently affected truth is constant for the last sixteen sweeps, start each reference in the stationary law of its current truth. There are at most \(2^{12}\) choices of current Boolean word. Put \(g=(u_0+v_1)/2\) and \(b=(v_1-u_0)/2=7337/13102080\). The mean reference flip score is exactly

\[
 \frac{Ru_0-S_bv_1}{R+S_b}
       =g\frac{R-S_b}{R+S_b}-b .
\]

Using Hoeffding tolerance \(1/10000\) now costs at most \(2^{13}\exp[-12a(1/10000)^2/2]\). A predicted flip score of absolute value at least \(1/4000\) then gives the corresponding label, with additional extreme-mark probability at most \(2e^{-200}\). The total price is less than \(10^{-10}\) per prospective selector ring. This also holds with just equality copies tested, at the same minimum number of copies.

In particular a settled tied neighbor vote retains its incumbent when \(R\le S_b\). A strict improvement \(R>S_b\) at such a tie wins if \(dJ\le128\), since \(g/133-b>1/4000\). The work changes satisfy \(|R-S_b|\le2\) at a tie. Thus at \(J\ge256\) every settled tied vote retains the incumbent, since \(2g/1024-b<-1/4000\). At \(J\ge4096\) it suffices to age only the changing equality truths. Their inward exponent in units of \(a\) is at least \(dJ(b-0.00024)>5.1\), which pays for all five work rows, the probe and the final mark. A constant selector word on the center and neighbors during the preceding sixteen sweeps suffices for this last test.

For a different price on the same present Boolean data take \(R=S_b\). Suppose the affected truths were the opposites of their present values throughout the sixteen-sweep window until one center flip at elapsed age \(s\in[0,1/8]\), and subsequently stayed fixed. Start the affected cells at the stationary law of the earlier truth. Write \(P_c(s)\) for their open heat-bath semigroup. For these starting laws a shift just relabels a uniform outer coordinate. The reference flip score is

\[
 e(s)=\big(\pi_0P_1(s)H-\pi_1P_0(s)H\big)/2 .
\]

An integer lower-mass computation gives \(e(s)>3/10000\) throughout this interval. At zero it equals \(b\), at \(1/8\) it is between \(0.000363579185\) and \(0.000363579187\), and at one sweep it is between \(-0.000293295394\) and \(-0.000293295391\). To enclose the full first interval, the code uses the grid \(j/128\) and \(|e'|\le4\|\pi_0-\pi_1\|_1=4(1109/818880)\). Indeed the row law minus the final stationary law contracts in total variation, and \(\|L_cH\|_\infty\le4\) since only two rate-one clocks change \(H\). For each rational time, uniformization uses the rate-four single-site kernel and nonnegative lower bounds for every retained coefficient and atom. Assigning all missing mass to either extreme gives the reported enclosures.

The candidates here are indexed by the current word and the location of the preceding center flip. The mean number of candidate times in the last eighth of a sweep is \(1/8\), even under the Palm law of the present ring. Using the same \(1/10000\) Hoeffding tolerance and the sixteen-sweep flag estimate, a failure to reverse on this specified history has joint probability less than \(10^{-10}\) per prospective ring. There is no assumption that the center actually makes a recent flip with appreciable probability. [Executable for the heat baths, both histories and all held vote margins](../experiments/cold_selector_votes_from_boolean_histories.py)

## A necessary observation before native passage

Let \(f_k\) count the false native clauses at index \(k\). With probability \(1-e^{-\Omega(n)}\), simultaneously at every passing index \(k\ge14S_{\rm phys}\) up to a polynomial deadline, more than \((3/25-10^{-6})n\) distinct work selectors had an indexed score \(m_1\ge-1/2000\) at one of their own rings among the preceding \(\lceil11S_{\rm phys}\rceil\) updates. The native threshold is \(f_k<n/7000\).

Indeed the earlier rolling-clock result requires more than \(3n/25\) distinct pin and clause selectors to write one there. All anomalous rings above admit local exogenous upper events. Their construction uses the local Boolean clocks, the private-cell clocks, marks and independent reference seeds if needed, and the current center mark. Counts on a bounded-degree coloring of the sites are independent within each color. Distinct stars sharing no relevant Boolean clock or private copy use disjoint sources, regardless of ring order. Each site's count in a fixed thirteen-sweep window is dominated by its rate-one Poisson count and has expectation at most thirteen times the per-ring anomaly price. Its log moment generating function is bounded by \(zE X+O(z^2)\) uniformly near zero by Poisson domination. Since \(N\le2.05n\) eventually, exponential Markov bounds in the finitely many colors and a union over polynomially many integer window starts bound the total by \(10^{-6}n\) per window with the claimed confidence. The elapsed duration of \(\lceil11S_{\rm phys}\rceil\) steps is below twelve sweeps on the same simultaneous timing event. [Distinct-writer theorem](recent-selector-writes-before-a-cold-cycle-pass.md)

For \(J\ge4096\) a simpler necessary count holds after \(30S_{\rm phys}\). Count the work selectors already one at the start of the eleven-sweep indexed window. Add the distinct work selectors with a zero-to-one update in the window at a strict one-majority or at a tie with a center or neighbor change in the preceding sixteen continuous sweeps. The sum exceeds \((3/25-10^{-6})n\) with the same confidence at every pass. A newly activated site outside those cases needs a contrary late strict-majority mark or a failed equality hold. The former has the exponentially small per-ring price from the earlier strict-vote proof; the single probe can be charged separately. The same bounded-dependence count applies. Sufficiently late windows have sixteen sweeps of preceding history for every tested ring. [Strict-vote estimate](selector-votes-through-the-cold-pin-reversal.md)

A proposal can inspect polynomially many honest runs, complete any selected raw word arbitrarily, and use the zero raw word as fallback. If its passing candidates after \(14S_{\rm phys}\) are required to violate this history test and its earlier candidates are limited to the proved initial exclusion interval, their total pass probability is at most the number of runs times \(e^{-\Omega(n)}\). The equilibrium physical target passes with probability at least \(1-0.55^N\), giving full reverse importance moment at least \((1-0.55^N)^2e^{\Omega(n)}\) divided by the number of runs. The abundance of history-admissible writes on the unrestricted cold trajectory, and its typical polynomial-time passage probability, remain open. [Target mass and full completion](completing-raw-words-on-the-full-spin-reduction.md)
