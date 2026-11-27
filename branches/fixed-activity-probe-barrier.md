# Reading the guard and moving between its two values

On the [fixed-activity apex construction](fixed-activity-apex-paths.md), the hard observable is the probability that a specified physical edge \(ry\) is uncut under weight \(2^{\#\mathrm{cut}}\). A maximum cut is supplied, \(y\) has degree two, and its other neighbor is \(t\). Write \(S=\{r=t\}\) for the guard event. On YES, \(\pi(S)>0.95\), and on NO, \(\pi(S)<1/32\). Summing over the two possible colors at \(y\) gives
\[
\pi(y=r)=\tfrac12-\tfrac3{10}\pi(S).
\]
Thus additive \(1/10\) estimation decides SAT on the reduction. The converse on these promised outputs uses one NP query. Read the supplied cut score and ask whether a cut of that score has \(r=t\). The compensated probe has the same best score at either endpoint relation, so the answer is precisely the original SAT decision. Output \(1/5\) if the answer is yes and \(1/2\) otherwise. The error on this promise is below \(0.015\). This gives equivalence to SAT in BQP for uniform bounded-error quantum estimation on the family.

An independent enumeration fixes the apex and visits all \(2^{18}\) old colorings in each published finite control, including all six padding pairs. Grouping only after scoring all clauses gives 64 marked optima and one dummy on YES, and one dummy on NO. With \(L=3\), \(K=702\), the floors of \(10^8\pi(y=r)\) are respectively 20,398,481 and 49,999,999. [Integer enumeration and path checks](../experiments/audit_fixed_activity_probe.py)

## The physical paths record both endpoints

Use the \(K=(n+8)3^L\) private length-\(L\) paths of **one** old anchor occurrence \(rt\), where \(n\) counts old nonapex vertices. Conditional on all old spins the paths are independent. Put \(x=3^{-(L-1)}\). If the two endpoints agree, a path's first neighbor disagrees with its endpoint with probability \(2(1-x)/(3-x)\). This follows by weighting the remainder of the path by its two transfer entries \(1+x\) and \(1-x\), with a factor of two for the cut first edge. For different endpoints the probability is \(2(1+x)/(3+x)\). Reversing the path gives the same two bounds at the last neighbor. Since \(L\ge3\) is odd, the least disagreement probability is \(8/13\).

Call a configuration good when at least \(9K/16\) of the first neighbors disagree with \(r\), and at least \(9K/16\) of the last neighbors disagree with \(t\). Applying Hoeffding's inequality separately at each end gives the full Gibbs mass of the bad set \(B\):
\[
\pi(B)\le 2 e^{-cK},\qquad c=2(8/13-9/16)^2.
\]
If a pair of good configurations has opposite guard values, at least one endpoint flips. The two sets of neighbor positions disagreeing with that endpoint overlap in at least \(K/8\) positions. Each overlapping physical spin flips. This physical separation holds with the apex free or with its orientation fixed. At a fixed apex the last neighbors alone suffice.

## Slow escape from an explicit start

Let \(D\) fix the old coloring to the known dummy relative to the apex. Its conditional Gibbs law can be sampled exactly. Choose the orientation, draw the probe color conditional on its neighbors, and fill the independent paths by their two-state transfer tables. After contracting the paths, each old coloring has mass at most \(5U^{4m}\) up to a common scale and the dummy has mass \(4R_L U^{4m}\), with \(R_L=(1+3^{-L})/(1-3^{-L})\) and \(U=R_L^K\). Hence \(\pi(D)\ge4R_L/(5\cdot2^n)\).

Consider any sequence of Markov kernels each preserving \(\pi\), each changing strictly fewer than \(K/8\) physical spin bits in one step. A trajectory starting in \(D\) must visit \(B\) before or at its first visit to \(S\). Start a trajectory in stationarity, apply a union bound through step \(T\), then condition its initial state on \(D\). This proves
\[
\Pr_{\pi(\cdot\mid D)}[\text{hit }S\text{ by }T]\le (T+1)\pi(B)/\pi(D).
\]
Since \(K\ge(n+8)(n+2)\), the right side stays exponentially small in \(K\) even for \(T=\exp(cK/2)\) at sufficiently large \(n\). On every YES the target mass of \(S\) exceeds 0.95. This excludes polynomial-time mixing from this efficiently sampled start, including for irreversible kernels of the specified range.

For the quantum version let a Hamiltonian have a normalized ground vector \(\psi\) whose physical spin measurement law is exactly \(\pi\), with arbitrary ancillary states and phases. Assume its matrix elements vanish between words differing in at least \(K/8\) physical spin positions. Set \(J=H-E_0 I\), \(p=\pi(S)\), and use the trial vector \(P_S\psi-p\psi\). Its squared norm is \(p(1-p)\) and its energy under \(J\) is \(-\langle P_S\psi,J P_{S^c}\psi\rangle\). The part connecting two good configurations vanishes. Splitting off the bad part on either side and applying Cauchy–Schwarz bounds the energy by \(2\|J\|\sqrt{\pi(B)}\). On YES, \(p>0.95\) and \(1-p\ge\pi(D)\). The gap above a unique ground state is at most \(\|J\|\exp[-\Omega(K)]\). The bound holds at fixed apex as well. The ground-state variational principle for such bottlenecks is established. The application here comes from the two majorities already present on the printed paths. Direct estimators of the single observable and circuits using intermediate laws remain open. [Crosson and Bowen](https://arxiv.org/abs/1703.10133) · [Earlier source-bit obstruction on a different reduction](entropy-barrier-ground-words.md)

## What survives exact path elimination

Refreshing all interiors conditional on a newly chosen old coloring bypasses the physical distance bound. Choosing that coloring still matters. In the forest proposal of the fixed-activity construction, retain \(r,t,y\) and normalize each contracted edge factor by its maximum. Every logical coloring fails to cut at least \(2m\) of the \(6m\) old edge occurrences. Each uncut occurrence costs a factor \(1/U\). The full normalized partition sum with the apex fixed is therefore at most \(2^{n+1}U^{-2m}\), counting both choices of \(y\). The forest partition sum is at least one because a forest can meet every preferred edge relation simultaneously. Their ratio is the **actual acceptance probability** of the edgewise rejection step. Thus every such forest has exponentially small acceptance on the amplified family, including forests selected using the input. This strengthens the failure of its sufficient runtime certificate.

One test for a collective proposal is available directly at the old variables. Group whole exact-one clauses and sample uniformly from a tractable relaxation on the **same** \(n\) bits. For example, one can retain a subformula whose variable–clause incidence graph is a forest and draw a word by exact tree counting, including free bits. Write its accepted set as \(A\), containing every true old word. The exact marked-witness hit rate on YES is \(64\,\#\mathrm{SAT}/|A|\). Uniform sampling and inverse-polynomial hit rate on all YES suffice for bounded-error decision by verifying each draw. One can check the entire old cut and its guard without knowing the answer. A growing family with exponentially small hit rate would eliminate that choice of relaxation for direct rejection. Both outcomes concern the operation that selects the coupled old variables.
