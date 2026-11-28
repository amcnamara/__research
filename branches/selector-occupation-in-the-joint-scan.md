# Selector occupation before a passing word in the joint heat bath

Take the positive triple cycle on \(n\) raw sites at the original fixed strengths. Write \(a\) for the number of private pairs per body row and \(N=\lceil\sqrt{2n}\rceil^2\) for the number of selectors. Let \(A(s)\) count the active selectors and \(I(s)=N-A(s)\) the inactive ones. Every microscopic site has an independent clock of rate one. Time is in sweeps, \(0<\gamma\le1/2\) is fixed, and a pass means fewer than \(\gamma n/2\) false original clauses. With probability \(1-e^{-\Omega(n)}\) through any polynomial horizon from the microscopic zero start, **every pass at \(t\ge13\) satisfies**
\[
                        \int_{t-11}^t A(s)\,ds>n/20 .
\]
This holds for any legal layout. On the trailing-cover layout a small weighted integral of \(I\) suffices for passing. The latter estimate holds conditionally on the full history at any finite stopping time, including entry into a rarely visited state. The probabilities that the occupation conditions themselves occur remain open. [Private-spin reversal and native repair](native-loss-after-the-private-pin-reversal.md)

## Charging failed passive updates to occupied selector time

Fix an integer \(j\ge13\). Use the passive certificates from the reversal theorem. For all but \(n/25\) raw sites, at exponentially high confidence, each of the three incident gates rings in \([j-10,j-5]\), the raw site rings in \([j-5,j]\), and all the required update marks and private-row envelopes pass their tests through \(j+1\). Gate tests start at \(j-10\) and raw tests at \(j-5\). A gate test sets the gate to zero whenever its clause selector is passive. With all three gates zero, the raw test sets the site to zero if its pin and its **first-literal** clause selectors are passive. Indeed a trailing raw literal occurs only in a trailing row that is true at gate zero. For a first literal, a passive selector and a zero gate make all its incident guard rows independent of that literal. Thus the pin alone can affect the update.

From \(j-10\) on, charge three for each gate ring at an active clause selector. Charge one for a raw ring if either its own pin or any of its first-literal selectors is active. Write \(J(t)\) for the accumulated charges through \(t\). Up to \(t\in[j,j+1]\), each charged gate ring can spoil the tests of at most its three raw sites, and a charged raw ring can spoil only its own test. For all other successful certificates the gates have reset by \(j-5\) and the raw bit has reset by \(j\), remaining zero through \(t\). Hence the number of ones at \(t\) is at most \(n/25+J(t)\). A pass needs more than \(n/4\) ones because each one covers at most three clauses. It follows that \(J(t)>21n/100\) at every pass on the good certificate event.

Use the predictable selector states immediately before each ring. The charge-three clock rate is at most \(A(s-)\). The charge-one rate is also at most \(A(s-)\), since each active pin names one raw site and each active clause has one first literal. Set \(z=1/64\), \(K=e^{3z}-1+e^z-1\). The counting-process exponential
\[
                  \exp\!\left(zJ(t)-K\int_{j-10}^t A(s)\,ds\right)
\]
is a nonnegative supermartingale started at one. This follows by multiplying by the conditional exponential moment of one clock increment. The rate bounds hold for the interacting dynamics. Using \(e^x-1\le x/(1-x)\) gives
\[
 K/z\le 3/(1-3z)+1/(1-z)<4.164,\qquad
 z(21/100)-K/20>1/40000 .
\]
By the maximal inequality the probability of reaching the necessary charge while the integrated activity is at most \(n/20\) is at most \(e^{-n/40000}\). Combine this with the certificate error, sum over polynomially many grid windows, and use \([j-10,t]\subset[t-11,t]\). This proves the claim even for a passing time selected after inspection of the whole trajectory.

## Restarting from a stopping time

Let \(\tau\) be an almost surely finite stopping time of the natural microscopic filtration. Conditional on the full past \(\mathcal F_\tau\), use only post-\(\tau\) clocks and marks. At each endpoint the heat bath has an independent field-draw part of weight \(\theta=(341/342)^2\). At lag \(s\), declare a pair certain only when both endpoints have rung after \(\tau\) and their respective last marks selected that part. Certainty has probability \(w=[(1-e^{-s})\theta]^2\). On a certain pair the two colors have their independent endpoint fields and \(H=\mathbf1[u=0,v\ne0]-\mathbf1[u=v\ne0]\) has mean \(-2/15\). On every other pair bound \(H\) by \(-1,+1\). The envelopes depend only on independent post-restart randomness across copies, whatever the entry state. The row's false-to-true weight ratio is \((342/341)^{\sum H}\).

At \(s\ge4\), \(w\ge[(49/50)\theta]^2>15/16\); hence the upper envelope mean is \(1-17w/15<-1/16\). Hoeffding gives the passive test \(-\sum H\ge a/32\) except with probability \(e^{-a/2048}\). Taking \(j\ge14\) on the grid measured from \(\tau\) puts the first tests at lag at least four. The preceding necessity statement therefore holds through a polynomial horizon with conditional probability \(1-e^{-\Omega(n)}\) at all lags \(t\ge14\) after \(\tau\).

At \(s\ge8\), \(w\ge[(9996/10000)\theta]^2>0.9875\). The upper and lower envelope means are at most \(1-17w/15<-1/10-1/64\) and at least \(-1+13w/15>-4/25+1/64\). Thus a row has \(-4a/25\le\sum H\le-a/10\) except with probability \(2e^{-a/8192}\), also at an independent Boolean ring time. This recovers the late band uniformly from every stopping-time state.

## Sufficient inactive occupation for a pass

Use the trailing-cover order, with \(3\mid n\), and let \(\beta=1/450\), \(\alpha=\beta\gamma/1000\), \(r=1-\beta/6\) and \(W=\lceil(6/\beta)\log(8/\gamma)\rceil\). Define
\[
 U_\tau=\sum_{i=8}^{W-1}r^{W-1-i}
                   \int_{\tau+i}^{\tau+i+1} I(s)\,ds.
\]
For every stopping time above,
\[
  \Pr\!\left(U_\tau\le\gamma n/256,\quad
           f(X(\tau+W))\ge\gamma n/2\ \middle|\ \mathcal F_\tau\right)
       \le e^{-\Omega_\gamma(n)}
\]
almost surely. The eight-unit refresh period fits inside \(W\). This is a bound on the joint failure event conditional on the past. In particular the conditional passing probability is at least the conditional probability of the occupation event minus this error.

Let \(V_i\) be the old all-active violation count at \(\tau+i\), so \(f\le V\le2n\). In interval \(i\ge8\) let \(B_i\) count exogenous envelope or mark anomalies, and let \(K_i\) count raw or gate rings touching an inactive pin or clause selector. The fresh envelopes give the same \(B_i\le\alpha n\) estimate as in the reversal theorem. Indeed each site's checks depend only on its own bounded neighborhood of fresh clocks and marks. Each site's count is dominated by a Poisson variable of mean two, and coloring disjoint neighborhoods gives exponential concentration. Given the interval's starting configuration, each chosen damaged group has the same two-update repair schedule of probability \(e^{-4}/8>\beta\). On the joint good event there are at least \(\beta V_i/6-\alpha n\) scheduled repairs. These estimates hold conditionally on \(\mathcal F_\tau\) with error \(e^{-\Omega_\gamma(n)}\) over all the intervals. Each anomaly or inactive contact can spoil one charged repair and can add at most three violations. Thus, **with every inactive contact counted**, the original argument gives
\[
                         V_{i+1}\le rV_i+5\alpha n+4K_i .
\]
No upper bound on the instantaneous number of inactive selectors is needed in this recurrence. [Repair schedules and anomaly estimates](native-loss-after-the-private-pin-reversal.md#a-sustained-active-population-suffices-for-native-passing)

Inactive contacts have predictable intensity at most \(4I(s-)\), since a clause selector touches three raw sites and its gate. Weight each contact in interval \(i\) by \(c_i=r^{W-1-i}\). The log compensator at tilt one is at most \(4\sum_i(e^{c_i}-1)\int I\le8U_\tau\), using \(0\le c_i\le1\). Therefore
\[
  \Pr\!\left(\sum_i c_iK_i\ge\gamma n/20,\ U_\tau\le\gamma n/256
                \ \middle|\ \mathcal F_\tau\right)
   \le e^{-(1/20-1/32)\gamma n}.
\]
On the remaining good event iterate the recurrence from \(V_8\le2n\). At the endpoint it gives
\[
 V_W\le 2n r^{W-8}+\frac{5\alpha n}{1-r}
                   +4\sum_i c_iK_i
       \le \big(e^{8/2700}/4+0.030+0.200\big)\gamma n
       <0.481\gamma n .
\]
In particular the old requirement \(I\le\gamma N/9000000\) during these intervals suffices, since \(N\le41n/20\) eventually and \(\sum_i c_i\le2700\). The occupation bound also permits individual intervals with larger inactive populations. The estimates apply at polynomially many chosen stopping times by conditional expectation and a union bound.

## Occupation measured at discrete scan updates

Let \(S\) be the number of microscopic sites, and let \(A_k,I_k\) be the populations just after uniform random-scan update \(k\). One sweep is \(S\) updates. For any fixed \(0<\varepsilon<1\), from zero every pass at a step \(k\ge14S\) through a polynomial horizon satisfies
\[
              \frac1S\sum_{h=k-12S}^{k-1} A_h>(1-\varepsilon)n/20
\]
with probability \(1-e^{-\Omega_\varepsilon(n)}\) simultaneously over all such passes.

To see this, embed the discrete sequence in rate-\(S\) Poisson time. Conditional on the entire embedded update sequence, the holding times \(E_h\) after its states are independent exponentials of rate \(S\). For any fixed interval of step indices, let \(0\le a_h\le N\) be determined by the sequence and put \(\mu=\sum a_h/S\). At \(v=\varepsilon S/(2N)\),
\[
 \log\mathbb E[\exp(v\textstyle\sum a_h E_h)\mid\text{sequence}]
   =-\sum_h\log(1-va_h/S)\le v\mu/(1-\varepsilon/2).
\]
Whenever \(\mu\le(1-\varepsilon)u\), the probability of duration-weighted occupation at least \(u\) is at most \(\exp[-\varepsilon^2 S u/(4N)]\). Uniformly for polynomially many \(k\), step \(k\ge14S\) occurs after time 13, and its preceding \(12S\) holding intervals cover the preceding eleven time units except with probability \(e^{-\Omega(S)}\), by exponential waiting-time concentration. Apply the bound with \(a_h=A_h\), \(u=n/20\). The continuous theorem covers these random times up to a polynomial horizon by the same clock concentration.

There is also a sufficient condition observable at the discrete steps. From any finite scan stopping index \(k_0\), on the trailing-cover layout let
\[
       \frac1S\sum_{h=7S}^{(W+1)S-1} I_{k_0+h}\le(1-\varepsilon)\gamma n/256 .
\]
Conditional on the history at \(k_0\), the joint probability of this event and **no pass between steps \(k_0\) and \(k_0+(W+1)S\)** is at most \(e^{-\Omega_{\varepsilon,\gamma}(n)}\). With exponentially high probability, the waiting times in that range cover the entire post-restart time interval \([8,W]\) because step \(7S\) occurs before eight sweeps of continuous time and step \((W+1)S\) after \(W\). On this clock event the unweighted duration integral over the indicated holding periods dominates \(U\) of the restarted process. Apply the holding-time bound with \(a_h=I_{k_0+h}\) and \(u=\gamma n/256\), then the continuous stopping-time estimate. The word at continuous time \(W\) is among the visited words on this clock event. [Finite controls](../experiments/selector_occupation_in_the_joint_scan.py)
