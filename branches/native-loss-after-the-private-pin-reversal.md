# Native clause loss after the private pin weights reverse

Take the positive consecutive-triple cycle and the microscopic, rate-one-per-site heat bath from zero on all variables. Use the original fixed strengths, with \(0<\gamma\le1/2\), and \(n\) divisible by three. Write \(N=\lceil\sqrt{2n}\rceil^2\) for the number of selectors. The passing event is \(f(X)<\gamma n/2\), where \(f\) counts false original clauses. The following estimates concern the actual joint dynamics, including the ternary clocks and the arbitrary physical ordering. [Previous cold-start theorem](cold-joint-scan-on-the-positive-triple-cycle.md)

## The reversal of a private row

Write \(a\) for the number of private pairs realizing a body row. At a pair with endpoint colors \(u,v\) the false-to-true weight ratio at fixed spins equals \((342/341)^H\), with
\[
                  H={\bf1}_{u=0,\ v\ne0}-{\bf1}_{u=v\ne0}.
\]
The total exponent for this row is \(S_a=\sum H\). At a left or right endpoint the local conditional has density at least \(\theta=(341/342)^2\) against its field alone. This uses the two incident edge weights, each in \([341,342]\). Realize each update by an independent Bernoulli\((\theta)\) mark. On success set the spin by an independent draw from the field; otherwise use the residual conditional. Reserve a field draw even for an unsuccessful mark. In a reference process always use the last field draw and use zero on untouched sites.

At a fixed time \(s\), put \(q=1-e^{-s}\). The two reference endpoints are independent mixtures of zero and their fields, \((1,2,2)/5\) on the left and uniform on the right. The mean reference exponent is \(h(q)=(2q/3)(1-6q/5)\). Call a pair uncertain if either endpoint's last update used a residual mark. Bounds \(H^-,H^+\) use the reference exponent on a certain pair and \(-1,+1\) on an uncertain one. They enclose the actual exponent on every trajectory. Across copies the bounding variables are independent and lie in \([-1,1]\). These statements use the exogenous clocks and marks and hold without conditioning on the realized Boolean trajectory.

Always \(\mathbb EH^-\ge h(q)-4q(1-\theta)\) and \(\mathbb EH^+\le h(q)+4q(1-\theta)\). The first bound exceeds \(1/32\) for \(1/4\le q\le3/4\), by checking the endpoints of a concave quadratic. The second is below \(-1/16\) for \(q\ge19/20\). Thus for \(\log(4/3)\le s\le\log4\) the row favors false by exponent at least \(a/64\) except on a clock-and-mark event of probability \(e^{-a/8192}\). For \(s\ge\log20\) it favors true by exponent at least \(a/32\) except with probability \(e^{-a/2048}\). The elementary bounds used here are Hoeffding bounds on the two envelopes. They hold also at an update time of an independent Boolean clock.

For \(q\ge999/1000\) there is a narrower simultaneous band. If both endpoints refreshed, the reference mean is \(-2/15\) and the uncertain-mark probability is \(1-\theta^2\), independently of the reference draws. With exactly one refreshed, the expected envelope error in either direction is at most \(4q(1-q)(1-\theta)\). Hence
\[
 \mathbb EH^+\le h(q)+\tfrac{17}{15}(1-\theta^2)+4q(1-q)(1-\theta),\qquad
 \mathbb EH^-\ge h(q)-\tfrac{13}{15}(1-\theta^2)-4q(1-q)(1-\theta).
\]
The upper bound is below \(-1/10-1/64\) and the lower bound above \(-4/25+1/64\). From time \(\log1000\), in each row
\[
                 -4a/25\ \le S_a\le -a/10
\]
except on an envelope event of probability at most \(2e^{-a/8192}\). A single update can query several rows. A union bound suffices and does not assume the queried Boolean values are independent of the exponents.

## A recent selector excursion is necessary for late passing

For any polynomial number of sweeps, with probability \(1-e^{-\Omega(n)}\), every passing word at continuous time \(t\ge13\) had **more than \(N/512\) active selectors at some time in \([t-11,t]\)**. In fact a window with at most this many active selectors throughout leaves at least \(n/3\) false native clauses at its end. All statements are asymptotic in \(n\); constants may depend on the fixed compiler.

Let \(j\ge13\) be an integer. For a raw bit \(i\), require that each of its three incident gates rings in \([j-10,j-5]\) and the raw bit rings in \([j-5,j]\). Check its three gate clocks throughout \([j-10,j+1]\), and its raw clock throughout \([j-5,j+1]\). At each gate check require the lower true preference \( -S_a\ge a/32\) for all five body rows and a uniform mark in the interval guaranteeing zero when its clause selector is zero. With that selector zero, gate zero satisfies all its rows, whereas gate one violates at least one guard row. At each raw check require the same true preference of its pin and a mark guaranteeing zero when its own pin selector, the three clause selectors and the gates are zero. Under these values only the pin can change. In either test the required mark interval has length at least \(1-(341/342)^{a/32}\). Use the sufficient endpoint envelopes to define these tests.

The probability of a missing refresh or any failed clock test is at most
\[
       4e^{-5}+39[5e^{-a/2048}+(341/342)^{a/32}]<0.03.
\]
This follows by integrating at the independent Boolean ring times. The original compiler condition \(4(5118/5120)^{a\gamma/16}\le1/16\) gives \(a>169000/\gamma\). Indicators for raw sites at cycle distance greater than two use disjoint clocks and marks, including their private endpoints. Coloring and bounded-variable concentration show that no more than \(n/25\) sites fail the tests, except with probability \(e^{-\Omega(n)}\).

Stop at the first time after \(j-10\) when more than \(N/512\) selectors are active, treating an excess at the starting time as immediate stopping. Up to this stop the ring count at currently active selectors has intensity at most \(N/512\). Its probability of exceeding \(14N/512\) over eleven time units is exponentially small in \(N\), by the exponential martingale for Poisson clocks (or thinning a clock of rate \(N/512\)). Until the stop, the number of distinct selectors ever active is at most \(15N/512\): each previously active site has either rung while active or is still active. At most three raw sites per such selector have their certificate invalidated. All other sites passing the tests are zero throughout the part of \([j,j+1]\) before the stop.

For all large \(n\), \(N\le41n/20\). Consequently at most \(n/25+45N/512<2n/9\) raw sites are one. Each one covers at most three clauses, giving \(f(X)>n/3\). A union bound over polynomially many grid windows proves the claim, including for a word selected by inspecting the trajectory. For the discrete uniform scan let \(S\) be its number of microscopic sites. Poisson concentration shows that the first \(13\) sweeps of continuous time use fewer than \(14S\) updates, and that each of the eleven-unit windows uses at most \(12S\) updates, with exponentially high probability. Thus a passing word after \(14S\) updates and before any polynomial deadline requires the same excursion in its previous \(\lceil12S\rceil\) updates, with the same exponential confidence.

## A sustained active population suffices for native passing

Use the displayed trailing-cover order: \(A=\{i:i=0\bmod 3\}\) contains exactly one site of each native clause, and it never supplies a first literal. Set
\[
 \beta=1/450,\quad \alpha=\beta\gamma/1000,\quad
 \delta=\beta\gamma/20000,\qquad W=\lceil (6/\beta)\log(8/\gamma)\rceil .
\]
With probability \(1-e^{-\Omega_\gamma(n)}\), the following holds for every integer \(j\ge7\) up to any polynomial sweep horizon. If at most \(\delta N\) selectors are inactive throughout \([j,j+W]\), the **actual** raw word at \(j+W\) passes. This is a joint path statement and does not require conditioning the dynamics on a rare selector trajectory.

For a clause with first site \(u\), trailing sites \(v,w\), and gate \(s_c\), define its contribution to the all-active violation count by
\[
             [s_c\ne 1-x_u]+s_c(1-x_v)(1-x_w).
\]
Let \(V\) sum these terms with the current raw and gate bits, irrespective of actual selector values. Always \(f(X)\le V\le2n\). With all relevant selectors active the raw pin is true at both values. Flipping a raw site changes at most one violation status per incident clause: a first occurrence toggles the correctness of its gate, and a trailing occurrence can only change the last row. Flipping a gate changes at most two statuses. If \(V\) would rise, at most three changed statuses are involved, with either no removed violation or at least two added violations for one removed. On the late exponent band the microscopic heat bath assigns that move odds at most \((341/342)^{a/25}\), since \(2/10-4/25=1/25\).

On a unit interval call a raw or gate update anomalous if any potentially changed row's envelope fails the band, or its mark lies within \((341/342)^{a/25}\) of either endpoint of the unit interval. There are at most thirteen potentially read rows for a raw and five for a gate. Each clock-time anomaly has probability at most \(28e^{-a/8600}\). Let \(B_j\) count anomalies in \([j,j+1]\). Its mean is at most \(56e^{-a/8600}n<\alpha n/2\) at the original strengths. With exponentially high probability \(B_j\le\alpha n\), simultaneously for polynomially many intervals. For this concentration use the envelope events themselves and the exogenous marks. Counts from disjoint clause neighborhoods are independent and each site's raw and associated gate count is bounded by a Poisson variable of mean two. Within each of a fixed number of colors the log moment generating functions at small \(z>0\) are bounded by \(z\mathbb E B_i+O(z^2)\) uniformly, by that Poisson second exponential moment. Exponential Markov bounds give the assertion. No independence from the state at time \(j\) is needed for this estimate.

Stop each interval if more than \(\delta N\) selectors are inactive. Until then the rate of raw or gate updates touching an inactive pin or clause selector is at most \(4\delta N\). A clause selector has three raw sites and one gate, and a raw pin has one raw site. The probability of more than \(8\delta N\) such updates before the stop is exponentially small. On an interval with no stop denote their number by \(K_j\); then \(K_j\le8\delta N<\alpha n\) with the same confidence. Except at these updates and anomalies, \(V\) never increases. Its increase in any single update is at most three.

At time \(j\) group the clauses by their trailing cover site. Each group has three clauses and contributes at most six to \(V_j\). Choose one damaged clause from each group with a positive contribution. It has a cover bit \(x_A\), two other raw bits, and a private gate. Consider the following schedule during the next unit interval. The other two raw bits do not ring, the cover bit and the gate each ring exactly once in that order, the cover mark is in its upper half, and the gate mark is in the half favoring the value \(1-x_u(j)\). The conditional probability given the starting configuration is \(e^{-4}/8>\beta\). Define binary heat-bath marks with one in the upper interval. On this schedule, provided the two named updates have no anomaly or inactive contact, the cover becomes one. Setting a trailing-only cover to one cannot make any of its three trailing rows false, and its active pin is constant. With this cover one, the chosen gate becomes correct because the trailing row is true at either gate value. If its gate was initially incorrect this last update pays off a violation. If it was correct, the damaged clause had a false trailing row which the cover update repaired. Neither named update increases the other contributions to \(V\).

Different groups charge different cover and gate updates. Their schedule indicators have bounded dependence, conditional on the configuration at \(j\), since the other raw bits lie within cyclic distance two of the cover. Coloring and Hoeffding's bound give at least \(\beta V_j/6-\alpha n\) scheduled repairs except with probability \(e^{-\Omega_\gamma(n)}\). At most \(B_j+K_j\) of these can be spoiled at a named update. Counting all possible increases at the same bad updates gives, throughout every qualifying interval,
\[
          V_{j+1}\le (1-\beta/6)V_j+\alpha n+4(B_j+K_j)
                       \le (1-\beta/6)V_j+9\alpha n.
\]
Iterating \(W\) times gives \(V_{j+W}\le\gamma n/4+54\gamma n/1000<\gamma n/2\), as claimed. The proof keeps selector changes, any initial gate errors, and the full connected ring. In particular it supplies a sufficient active trajectory event without assuming that the private coordinates have first equilibrated.

Starting the discussion at a selector population threshold leaves a genuine dynamical question. These bounds do not yet establish how often the scan from microscopic zero sustains the active region, or the total probability of a native passing word over a polynomial horizon from that start.

Active-selector time integrated over the previous eleven units must exceed $n/20$ at a late pass, with exponentially high confidence from zero. A discounted integral of inactive selectors suffices for the two-update repair even when the process is restarted at a stopping time. [Occupation-time corollaries](selector-occupation-in-the-joint-scan.md)

The checker verifies the envelope inequalities by rational arithmetic and sums 108 literal endpoint conditionals. On the three- and six-site trailing-cover cycles it checks 49,536 Boolean update alternatives against the uphill bound and 13,932 repairs starting at a damaged clause. Exact iteration of the literal three-site raw/pin ring under all three connector twists gives positive mean false preference at three updates and negative mean at eighteen. [Reproducer](../experiments/native_loss_after_pin_reversal.py)
