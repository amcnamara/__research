# A uniform flow bound across temperatures for the routed clause reporter

There is a complete guarded SAT image on which tempering in both the physical noise and a common clause weight encounters an exponentially small stationary flow. It holds even with exact temperature normalizers and with exchanges between replicas. The obstruction is visible after integrating every private routed center. The added clauses also admit an explicit block preparation that avoids their bottleneck and preserves the decision gap.

## Two sets of proper positive clauses

Start with the parsimonious planar positive exact-one SAT source and retained guard \(g\), with a supplied satisfying dummy at \(g=0\), and \(2^q\#\mathrm{SAT}(F)\) satisfying words at \(g=1\). Attach a fresh complement \(g'\) by an exact-one row \((g,g',z)\) where \(z\) is forced to zero by the usual three proper positive pin rows. It may be given the outer-face embedding at \(g\). Add \(n\) independent rows \((g,a_i,b_i)\) and \(n\) independent rows \((g',c_i,d_i)\), with all \(4n\) new sites distinct. Each family embeds in a single sector at its guard because its incidence graph is a tree attached only there. Write \(d_0\) for the number of variables before adding these rows, including the complement and its pin. Let \(D\) be the number of preexisting rows meeting \(g\), including the complement row. With \(g'=1-g\), each paired pair of added rows contributes exactly two satisfying extensions, for either value of \(g\). Thus the two satisfying-sector counts receive the same factor \(2^n\). The dummy still has an explicit lift. We do not require this lifted dummy to be the sole guard-zero satisfying word. [Guarded source and routed clause table](routed-cut-entropies.md)

After eliminating the private centers, the weight of a row with \(j\) true bits is
\[
 W_j=\exp\{u\,j(3-j)+v(3-j)\},\qquad
 u=s\log Q,\quad v=s\log\cosh(\log Q).
\]
Allow **any** \(1\le Q\le2\) and \(0\le s\le R\), shared across all rows. Here \(Q=2/(1+t^2)\) for the signed-cell parameter \(t\); the actual routed square-noise marginal uses \(t=1/K(p)\) and \(s=R\). Uniform source phases have \(s=0\) or \(Q=1\); uniform microscopic minimum errors give \(Q=2,s=R\). Real \(s\) also permits a common continuous power on the auxiliary clause weight. Work in relative guard coordinates in the physical version. The independently controlled reference bias reads the relative bit with inverse-exponential endpoint error as in the original construction.

Choose \(R=O(n+d_0+q)\), with a large enough fixed constant that at the fixed \(p=1/3\) endpoint the probability of any unsatisfying assignment is at most \(2^{-q-4}\). This follows from the old uniform per-clause gap \(B>1\) and at most \(2^{d_0+4n}\) data assignments. The same \(R\) suffices at the minimum-word endpoint \(Q=2\). We can take \(n\) a sufficiently large constant times the square of the original input size including \(d_0,D,q\). In particular \(n\gg d_0\) and \(n\) exceeds any required fixed multiple of \(D(\sqrt R+1)\). The printed graph remains polynomial; exponents below are expressed in \(n\).

## One boundary with exponentially small mass at every level

Let \(k=\#\{i:a_i=0\}\). Define \(A=\{g=1,\ k\ge3n/4\}\). Conditional on \(g\) and on all non-petal variables the \(a_i\)'s are independent with identical distribution, including after all private centers are summed. Normalize \(W_0,W_1,W_2,W_3\) by \(W_2\), giving
\[
 (a,b,1,d)=(e^{2v-2u},e^v,1,e^{-2u-v}).
\]
We have \(0<d\le a\le1\le b\). The conditional partition sums of a single row at guards zero and one are \(Z_0=a+2b+1,\ Z_1=b+2+d\). Their respective probabilities of \(a_i=0\) are
\[
 p_0=(a+b)/Z_0\le1/2,\qquad p_1=(b+1)/Z_1.
\]
If \(b\le4/3\) then \(p_1\le7/10\); if \(b\ge16\) then \(p_1\ge17/19\). In the middle range,
\[
 Z_1/Z_0=1-(b-1+a-d)/(a+2b+1)\le13/14.
\]
Keeping all preexisting variables except \(g\) fixed and summing the new rows, flipping \(g\) from zero to one in this range costs the factor at most \((13/14)^n\) from its own rows. The \(g'\) rows cancel exactly even if the soft complement row is violated. The \(D\) preexisting rows change the weight ratio by at most \(\exp(D(2u+3v))\). Since \(\log\cosh h\ge h^2/3\) for \(0\le h\le\log2\) (integrate \(\tanh h\ge2h/3\) on this range), \(u\le\sqrt{3Rv}\). Now \(v\le\log16\) and the chosen \(n\) makes \(\Pr(g=1)\le e^{-\Omega(n)}\) throughout this entire middle range.

Let \(\mathcal B\) consist of \(g=0,\ k/n\ge3/4-1/64\) and \(g=1,\ |k/n-3/4|\le1/64\). Uniformly on the full two-parameter rectangle,
\[
                  \Pr_{Q,s}(\mathcal B)\le e^{-\Omega(n)}.
\]
For \(g=0\) this is the upper binomial tail at \(p_0\le1/2\). For \(g=1\) use the upper tail at \(p_1\le7/10\), the lower tail at \(p_1\ge17/19\), or the just-proved middle-range sector bound. Any update changing at most \(n/64\) of the selected \(a_i\)'s can cross the boundary of \(A\) only through \(\mathcal B\) at one endpoint, even if it changes \(g,g'\), every old variable, every \(b_i\) and all routed private bits. An update changing only temperature cannot cross. At each low-temperature decision endpoint \(A\) has probability at least \(1-2^{-q}-O(2^{-q})-e^{-\Omega(n)}\) on YES. At the uniform hot level its probability is exponentially small. The guard alone can be one at the hot level without being in \(A\).

For unrestricted changes of the physical reference strand use instead \(A_* = A\cup\{g=0,\ k/n\le1/4\}\), and enlarge \(\mathcal B\) by its image under global complementation. The new phase is invariant under complementing \(g\) and all selected bits. We have \(p_0\ge1/3\) (since \(2a+b\ge1\)) and \(p_1\ge1/2\) (since \(b\ge d\)). Consequently the extra half-phase and the reflected boundary have exponentially small mass at every level by binomial tails. A change of the reference alone complements all relative bits; a change of the reference plus at most \(n/64\) of the selected **absolute** data strands differs from this by at most \(n/64\) selected flips. Every transition crossing the enlarged phase still meets the enlarged boundary. Its complement has probability at least \((1-e^{-\Omega(n)})\pi(g=0)\). Thus the following bounds apply equally to the absolute physical strands with arbitrary reference motion.

## Simulated tempering and replica exchange

Consider a stationary simulated-tempering chain whose conditional word law at each level is the designated law on this rectangle, with any desired temperature weights. The same argument applies to its physical realization under the stated support bound in relative coordinates. The stationary one-step flow into \(A\) is at most \(2\pi(\mathcal B)\), by applying stationarity to the source and destination endpoints. This calculation requires no detailed balance. From the exact hot law at a level of temperature weight \(w>0\), the probability of starting in \(A\) or entering it in \(t\) steps is at most \(\Pr_{\mathrm{hot}}(A)+2t\, e^{-\Omega(n)}/w\). Indeed the initial density relative to stationarity is at most \(1/w\). A polynomially weighted hot level supplies an exponentially slow start even though the hot law is easy to prepare. The same flow bound divided by \(\pi(A^c)\) applies from the stationary law conditioned on \(A^c\).

For \(M\) replicas at any temperatures in the rectangle, take the usual stationary product and allow swaps or permutations of whole replica words and one-replica data updates as above. Define \(D_0\) by every replica lying outside \(A\). Swaps preserve the number inside \(A\). For an entry from \(D_0\) into its complement by an update of replica \(i\), all others stay outside. Stationarity bounds the two possible boundary endpoints by \(2\pi_i(\mathcal B)\prod_{j\ne i}\pi_j(A^c)\), even if the chosen move depends on the full configuration. Also
\[
             \pi_i(A^c)\ge\pi_i(g=0)\ge 1/(1+2^{d_0})
\]
at **every** temperature. Indeed the satisfying pre-petal dummy gives the largest possible weight on each original row and contributes \(Z_0^nZ_1^n\) on the new rows. Each fixed pre-petal word with \(g=1\) has at most this total weight, since \(Z_1\le Z_0\) and \(g'\) may be either bit. Summing over at most \(2^{d_0}\) such words proves the bound. Dividing by \(\pi(D_0)\) and summing over \(i\) bounds the exit probability per stationary step conditional on \(D_0\) by \(O(M2^{d_0}e^{-\Omega(n)})\). A trajectory initialized from that conditioned law has probability at most \(t\) times this bound to exit in \(t\) steps, by bounding its initial density relative to stationarity. This includes polynomially many replicas and arbitrary temperature spacings. It does not cover arbitrary nonstationary quenches, already prepared guard-one witnesses, collective source proposals, or inference that never samples this phase.

For an ergodic reversible tempering update this also obstructs the specific quantum walk built from its transition and time-reversal isometries. If the weights of \(A,A^c\) are both inverse-polynomial, the centered indicator trial function bounds the classical spectral gap by \(\mathrm{flow}(A,A^c)/(\pi(A)\pi(A^c))\). In the standard product-of-reflections walk an eigenvalue \(\lambda\) near one gives a phase \(2\arccos\lambda=O(\sqrt{1-\lambda})\) on the corresponding two-dimensional invariant space. Thus a stationary-reflection implementation *based on resolving that walk's smallest positive eigenphase* lacks an inverse-polynomial gap certificate even with exact normalizers. These statements concern specified tempering transitions and the associated phase-gap construction. They do not bound arbitrary quantum access to the graph or to the reporter.

## A blocked preparation that removes the added bottleneck

Enforce the known complement relation \(g'=1-g\) directly during the interpolation and sum both petal families first. Their entire factor \((Z_0Z_1)^n\) is independent of \(g\) for every \(Q,s\). With the complement enforced, the connecting row \((g,g',z)\) also has weight independent of \(g\), as do the pin rows. Thus the remaining old source marginal is exactly the unaugmented source law at the same parameters. Given its sample, set \(g'=1-g\) and draw the two bits of each of the \(2n\) added rows from its four-entry conditional table. The pin variables have their own constant-size conditional law. All choices can be driven by controlled square-root rotations using the actual old \(g\), so a coherent preparer for the old law lifts with polynomial overhead and precision. The usual conditional center and rim tables then restore the physical word. This changes the intermediate distributions; near the two decision endpoints the total variation error from enforcing the complement is at most the previously bounded probability of a violated source row. For uniform microscopic minima the same bound concerns the weighted projected source law: all source assignments admit physical minima, and the multiplicities favor the satisfying ones. This block operation removes the artificial separator without learning the old guard. The remaining constructor is the old joint source inference.

The checker tests all three conditional inequalities on 48 rational temperature/fugacity pairs. It independently enumerates the new-row fillings and verifies exact cancellation after fixing the complement. On a 144-state projection it checks every phase-entering Metropolis adjacency, including level changes, and its stationary flow bound. [Finite controls](../experiments/tempering_routed_petals.py)
