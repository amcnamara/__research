# How much of a positive current reveals its signed parity

On a positive fraction of the actual signed-prefix queries from a successful NO lift, the queried Gibbs mismatch bit is more than \(0.01\) away from fair. Yet a perfect positive closed-current sampler reporting its sign and at most \(0.02P\) adaptively inspected row occupations is exponentially close to the experiment with an independent fair sign. The input, positive current law and inspection policy are the same in this comparison. The result prices this numerical evidence. It leaves algorithms that use other structure of the public input available. [Required marginal and genuine prefix path](one-weak-parity-marginal-on-a-sign-balanced-path-between-sat-prints.md) · [Cost of obtaining the positive sector](open-current-excursions-on-the-complete-signed-star-lift.md)

## Inserting spins under a signed current expectation

Use the positive law \(\nu(d)=v^{|d|}/D_0(v)\) on \(\ker B^\top\), \(0<v<1\), and let \(S=(-1)^{h\cdot d}\). Its positive mean is \(R=Z(h)/Z(0)\), where \(Z(h)=\sum_{y\in\operatorname{im}B}\exp[-\lambda|y+h|]\) and \((1+v)/(1-v)=e^\lambda\). For row \(i\) put \(W_i=v^{1-2d_i}\). On any set \(J\) of distinct row indices,
\[
 \mathbb E_\nu \left[S\prod_{i\in J}W_i\right]
   = R\,\mathbb E_{y,h}(-1)^{(y+h)\cdot J},\qquad
 \left|\mathbb E_\nu \left[S\prod_{i\in J}W_i\right]\right|\le R .
\]
Here the expectation on the right uses the positive Gibbs law on \(y\) at target \(h\). Expand the Gibbs product \(\prod_i[1+v(-1)^{y_i+h_i}]\), insert the \(J\) character and average uniformly over \(y\). The surviving masks have the form \(d\triangle J\) for closed \(d\). Their signs including the insertion are \((-1)^{d\cdot h}\) and their weights are \(v^{|d\triangle J|}=v^{|d|}\prod_{i\in J}W_i\). Dividing by the positive closed normalizer proves the identity. The single-row ratio therefore uses two signed expectations sharing the very same current, with no independence of numerator and denominator assumed.

Since \(W_i=v\) on an empty row and \(v^{-1}\) on an occupied row,
\[
  {\bf1}_{d_i=1}=(W_i-v)/(v^{-1}-v),\qquad
  {\bf1}_{d_i=0}=(v^{-1}-W_i)/(v^{-1}-v).
\]
Their absolute coefficient sums as linear polynomials in \(W_i\) are \(v/(1-v)\) and \(1/(1-v)\). Thus any fixed length-\(t\) observation pattern of \(u\) occupied rows satisfies
\[
  \left|\mathbb E_\nu[S\,{\bf1}_{\rm pattern}]\right|
      \le R\,v^u/(1-v)^t .
\]
This holds at the leaf of an adaptive tree because its observed history fixes the actual queried positions. Positions may be chosen from previous answers, the known signing and the reported sign itself. Repeated positions carry their earlier answers, and a shallow leaf can be padded to the common bound \(t\le P\) with fresh positions.

For each reported sign \(s\) the physical probability of a leaf is \(\frac12 [\nu(\mathrm{leaf})+s\mathbb E(S{\bf1}_{\rm leaf})]\). With a fair independent sign it is \(\frac12\nu(\mathrm{leaf})\). Sum the absolute difference over the two possibly different sign-dependent trees and divide by two. Summing the leaf weights gives \((1+v)^t\) for each complete tree. The resulting total variation bound is
\[
    \boxed{\quad d_{\rm TV}\ \le\
      \tfrac12 R\big[(1+v)/(1-v)\big]^t
       =\tfrac12 R e^{\lambda t}. \quad}
\]
Random policies follow by conditioning on their random tape. With \(M\) fresh independent currents and adaptive choices across records, a transcript hybrid adds the per-record bounds. A single report may equivalently contain any functions of those inspected bits. Parities that involve other positions are different observations.

## When the physical prefix actually asks for these bits

Let \(f_j=-(\lambda P)^{-1}\log R(h_j)\) on the quota-preserving path padded to \(P\) steps. The good NO endpoint has \(f_P>0.11\), the exact reference has \(f_0=0\), and a single exchange changes \(f\) by at most \(2/P\) since the cost change is bounded by two. Take the last \(j\) with \(f_j\le0.03\). Every prefix starting after \(j\) has \(R<e^{-0.03\lambda P}\). The first one has \(f_{j+1}\le0.03+2/P\). The sum of the true mean step changes on this suffix divided by \(P\) is at least \(f_P-f_{j+1}>0.08-2/P\), by the two-endpoint Jensen estimate. The mean step change is twice the mean of the spin \(m_{h,i}=1-2\Pr[X_i=1]\) on its uniformly selected endpoint. Null steps have zero contribution.

On the portion with \(m_{h,i}\le1/40\), the contribution is at most \(2/40\) even if that portion occupies the whole path. On the rest the conditional mean endpoint statistic is at most two. Consequently the probability over the actual padded step and endpoint of simultaneously selecting
\[
        R<e^{-0.03\lambda P},\qquad m_{h,i}>1/40
\]
is greater than \(0.015-1/P\). In particular the mismatch bit differs from fair by more than \(0.0125\) there. On every such query the physical sign and at most \(0.02P\) adaptively chosen occupations are within \(\frac12 e^{-0.01\lambda P}\) of a fresh fair sign with the true unsigned occupations. This result applies on the successful input itself, even when the positive current sampler has no computational cost. General estimators using the full sign matrix or aggregate nonlocal observations remain outside the transcript experiment.

## A sharp signed comparison on connected prints

Use the connected rank-one print with the same sixty distinct exteriors at every pivot. Here \(V=\{0,{\bf1}\}\) and the positive current is a product Bernoulli \(v/(1+v)\) row mask conditioned on even total parity. Write \(b=(1-v)/(1+v)\). For any target \(h\) of weight \(u\),
\[
  R(h)=\frac{b^u+b^{P-u}}{1+b^P},\qquad
  m_{h,i}=(-1)^{h_i}\frac{b^u-b^{P-u}}{b^u+b^{P-u}} .
\]
The rank-one input therefore computes this particular marginal directly. A positive closed mask can also be drawn exactly in polynomial expected bit time by conditioning each Bernoulli bit on the remaining parity sum. In a numerical readout experiment the formula above allows a comparison with the independently sampled reports.

Take \(P\) divisible by eight and a distinguished pivot outside two nested target supports of sizes \(P/4\) and \(3P/4\). The latter has complement of size \(P/4\). These signings are printed with the same unsigned scopes, original pivot signs and exact exterior quotas. Use thirty fixed pairs in each star, negate one exterior in the first pair exactly at the required target-zero pivots, and complement all exterior signs on alternate pivots of either pattern. Then \(m_{h,i}\) tends to \(+1\) and \(-1\) respectively as \(P\) grows at the same fixed registered temperature. Both \(R\) are at most \(2b^{P/4}\). In an experiment where the sign law is hidden, the two sign-and-occupation transcript laws are therefore within \(2M b^{P/4-t}\) at \(t\) reads per fresh record, by comparison with the common unsigned law. This tests information in the reports while holding the public querying policy fixed across the two candidate laws. Supplying the signing itself allows the direct formula.

Reading the entire smaller support in the first experiment predicts its supplied sign exactly. In the other experiment the prediction disagrees with probability \((1-R(h_1+h_2))/2\), tending to \(1/2\), since the symmetric difference has size \(P/2\). Thus \(P/4\) individual occupation reads suffice using one record. With \(t\le P/4\) fixed reads inside the first support and \(u=P/4\), the exact single-record distance of its sign from independent fair is
\[
   \frac{b^{u-t}+b^{P-u+t}}{2(1+b^P)}.
\]
Condition on the read bits under the product Bernoulli law and impose even total parity. Since \(u-t\le P-u\), the conditional bias has the sign of the observed parity. Averaging its magnitude gives the formula. At \(P=8\) and \(v=1/5\), the distances for zero, one and two reads were \(1746/6817,\ 2379/6817,\ 1/2\).

The four hidden 64-pivot controls returned native loss zero on 36,480 and 48,000 clauses for both signings. An input-only exterior word made each modal pair relation opposite, after which optimizing the pivots and filling the private variables gave the verified scores. At the distinguished physical name the two spins at the registered activity were \(+0.000488285\) and \(-0.000488285\). At \(v=1/7\) they were \(+0.9997991\) and \(-0.9997991\). The asymptotic calculation also applies at \(P=D=3{,}571{,}320\), with exactly the registered exterior degree. The whole family is satisfiable, and its parity distances are independent of that native fact. Another 504 exact signed insertions included arbitrary multivariate subsets and sign-dependent adaptive trees. [Exact sampler and readouts](../experiments/positive_star_currents_and_adaptive_sign_reports.py) · [Transcript experiments and both physical printers](../experiments/check_open_star_currents_and_partial_occupation_reports.py)

Lean 4.19.0 checks **occupancyIndicator** for the integer insertion numerator with **propext** only. The finite adaptive-tree charge **adaptiveBudget** uses **propext** and **Quot.sound**. Both built from a clean directory with **--trust=0 -DwarningAsError=true**. The Fourier identity, statistical distance and geometric application are mathematical derivations. [Formal occupancy and branch estimates](../lean/PartialSignedCurrentReports.lean)
