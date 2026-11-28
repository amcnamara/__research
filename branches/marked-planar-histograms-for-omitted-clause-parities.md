# Exact cold clause counts across a shared parity space

The signed terms omitted from a planar clause-loss calculation can have extensive total weight, rank and number of linear dependencies. Their effect on the original cold law is exactly computable when their span meets the planar span in few directions and the omitted terms have a narrow character trellis. This gives the complete loss histogram, exact conditional probabilities and full old-word draws on connected proper ternary inputs where dropping those terms misses the required log accuracy by more than \(6m\) bits. On the same inputs independent draws from the true conditional one-site marginals of five private bits per cell have exponential second moment.

## Counting at every loss level

Expand the failure count of every printed clause on the complete old Boolean cube as in the planar compiler. On \(n\) declared sites let
\[
 8V(x)=A(x)+B(x),\qquad
 A=c_0+\sum_{u\in\mathcal U} c_u(-1)^{u\cdot x},\qquad
 B=\sum_{v\in\mathcal R} c_v(-1)^{v\cdot x}.
\]
Represent directions by binary incidence vectors. The supplied retained terms \(\mathcal U\) have at most two sites, with a planar graph after adjoining one common reference spin for all fields. The residual directions \(\mathcal R\) may be cubic, may contain nonplanar pairs and may have arbitrarily large aggregate coefficients. Let \(U,R\) be the two spans and put \(u=\dim U,\ r=\dim R,\ I=U\cap R,\ b=\dim I\). For a supplied ordering of \(\mathcal R\), let \(w\) be its maximum prefix/suffix span-intersection dimension. All these dimensions and the deletion certificate can be checked by binary elimination and planarity testing. [Planar loss histogram](planar-pair-histograms-for-the-cold-clause-readout.md) · [Character trellis](sampling-verified-words-across-residual-character-cuts.md)

**Theorem.** All native loss counts can be calculated in
\[
       \bigl(2^b+2^{\min(r,b+w)}\bigr)\operatorname{poly}(\text{input length})
\]
bit operations. The same bound, with polynomial overhead, applies under arbitrary pins on retained *term* parities and residual parities. The histogram gives exact rational partitions, cold draws and uniform draws below the strict verifier cutoff, for any requested law of positive mass. Drawing uses expected polynomially many additional fair bits in this parameter regime.

Fix a basis of \(I\) and write \(\sigma\) for its values. Let \(A_{\sigma,a}\) count linear functionals on \(U\) with retained cost \(a\) and common values \(\sigma\). Define \(B_{\sigma,c}\) on \(R\) the same way. A pair of such functionals agreeing on \(I\) extends uniquely to \(U+R\), and this joint functional has \(2^{n-u-r+b}\) old-word lifts. Therefore the exact native histogram is
\[
       N_j=2^{n-u-r+b}\sum_{\sigma}\ \sum_{a+c=8j}A_{\sigma,a}B_{\sigma,c}.
\]
This identity also holds with pins on each side. Distinct character words count once on that side even when many old words realize them. The common constant belongs to \(A\) throughout. [Gluing linear observations across a cut](affine-overlap-cuts.md)

For a basis combination \(v\in I\), evaluate the signed integer
\[
          M_v(a)=\sum_{x:A(x)=a}(-1)^{v\cdot x}
\]
with any supplied pins on retained edges. There is one *positive* planar dimer evaluation for all levels \(a\) of this mark. Retain the old compiler's triangulated spin graph, integer radix \(D_0=2^{\max(1,h)}\) on \(h\) active vertices, lift count and cost degree \(d(x)=(L-A(x))/g\). Write \(D=\max_{\rm possible}d\) for a safe upper bound, for example \(2\sum|J_e|/g\). In a rooted spanning tree propagate the marked sites toward the root. The resulting edge set \(P\) changes sign once for each disagreeing edge on \(P\). A free marked site or odd surviving unanchored root gives zero by spin reversal. If the reference vertex is present its spin is fixed, so a residual mark there contributes \(+1\).

Multiply the weight of a disagreement on each edge of \(P\) by \(D_0^{D+1}\). A difference word with \(l\) disagreements on \(P\) contributes \(D_0^{d(x)+(D+1)l}\). There are fewer than \(D_0\) difference words per occupied digit. Extract the digits and sum them at fixed \(d\) with signs \((-1)^l\). Restore the free old-word lifts, including a possible global orientation. This computes the sign through integer addition after the positive determinant, so zero and negative spin sums are both exact. The new largest exponent is \(O(mh)\), since \(l\le h-1\). Polynomial bit bounds survive. Marking a spin product of a planar Ising model and using Walsh inversion for marginals were available previously. The packed calculation here keeps the correlation separately at every retained loss level and under tree pins. [Earlier spin-moment construction](cyclic-guarded-source.md#an-explicit-constructor-on-planar-signed-pair-graphs) · [Even-subgraph formula for prescribed spin supports](surface-charts-for-one-distant-spin-pair.md#two-evaluations-on-the-same-surface)

Take the Walsh transform of the \(2^b\) numbers \(M_v(a)\) for each \(a\). Dividing by \(2^{b+n-u}\) gives \(A_{\sigma,a}\). The factor \(2^{n-u}\) removes the lifts already counted in the full old cube. Pins on actual retained edges depend only on \(U\), preserving this factor.

On the residual side one option enumerates the \(2^r\) values of independent residual directions, computes all dependent bits, and bins by \(\sigma,c\). A second option uses the binary syndrome trellis of the ordered residual directions. Every layer has at most \(2^w\) states. Carry both the residual cost and a \(b\)-bit running value of the common characters. Express each common direction as a combination of independent residual coordinates. Reading a one at a selected coordinate flips the corresponding common bits. Reading either value adds \(c_v(-1)^{v\cdot x}\) to the residual cost. At most \(16m+1\) cost values occur, and a pin simply forbids its other write. At the terminal zero syndrome these are the desired \(B_{\sigma,c}\). Choose the cheaper of the two exponents. More generally the same gluing identity works with any residual procedure returning these counts.

For original-site evidence \(x_i=z_i\) one can insert the singleton direction of \(i\) on the residual side with coefficient zero and require its bit. If it already occurs there, preserve its coefficient. This admits sites arbitrarily far apart in the planar embedding. Compute the dimensions for the enlarged directions. Adding \(k\) such sites increases \(b,r,w\) by at most \(k\) apiece when the new directions are placed last. For the width bound, an old cut gains at most \(k\) suffix dimensions, and a new cut has at most \(k\) directions after it.

Evaluate \(\sum_j f(j)N_j\) with \(f(j)=\eta^j\), a verifier cutoff, or their product, using exact rationals. Write independent retained edge parities with their conditional mass ratios, followed by independent residual parities. Every queried pin is in its existing span. Given all these values, elimination returns an affine system of dimension \(n-u-r+b\). Choosing its free bits uniformly gives every original coordinate. A zero-mass prefix is detectable exactly, even on an infeasible verifier cutoff. Rare positive prefixes use the same deterministic counts. Substituting the resulting cold \(Z\) into \(2^{-p}+2^pZ\) gives the reference odds and the established physical interval for the neutral path. The full microscopic physical draw remains a separate operation. [Physical odds comparison](finite-clause-penalties-on-neutral-path-parities.md#the-statistic-that-replaces-the-satisfying-assignment-count)

Toroidal grids give another exact count. Deleting one complete seam produces a planar body, but its intersection with the discarded pairs has rank equal to the seam length. Four signed Pfaffians on the supplied surface recover the periodic sector directly. [Periodic winding counts and draws](cold-clause-histograms-in-the-periodic-winding-sector.md)

## A grid with extensive residual rank and extensive residual nullity

Start with the field-free grid having \(s\ge3\) squares per side and \(E=2s(s+1)\) edges. The \(12E\) core rows have literal loss \(3D\) on YES and \(E+D\) on NO, where \(D\) counts disagreeing neighbors. For each edge use its black endpoint \(u_i\) and a private cyclic sequence \(z_i\), and print the four clauses enforcing odd parity of \(u_i,z_i,z_{i+1}\). Each failed packet costs exactly one row. The \(E\) residual directions are independent, and the only nonzero combination that lies in the grid span is their total, supported on the black grid vertices of odd degree. It is nonempty and even. Thus the two parts have one common bit. At any fixed grid word the number of private fillings with \(j\) failed packets is \(2\binom Ej\) for the permitted parity of \(j\) and zero on the other parity. Dropping all mandatory cubic coefficients costs more than \(6m\) bits of actual log partition on both signings, already at \(m=16E\). [Independent printer, proof of the marked parity and literal controls](a-private-xor-cycle-over-the-planar-loss-histogram.md)

Now attach a four-packet Pasch configuration to every private cycle site \(z\). Use five fresh bits \(p,q,r,t,v\) and the scopes
\[
 (z,p,q),\quad (z,r,t),\quad (v,p,r),\quad (v,q,t).
\]
Enforce odd parity in all four on YES and reverse the last charge on NO. The four direction vectors sum to zero. In any combination with zero projection on the five fresh sites, the columns \(p,q,r,t\) force all four coefficients equal. Both the empty combination and their total give zero on \(z\) as well. The four directions therefore have rank three and also have rank three when \(z\) is fixed. Their span is independent of every other cell's span and of the existing directions. The augmented residual has \(5E\) distinct cubic terms, rank \(4E\) and nullity \(E\). With the original \(E\) terms first and the four terms of each configuration consecutive, the residual width is one. Inside a four-element circuit the intersection of a nonempty prefix and suffix has dimension one. Between circuits it is zero. Its intersection with the entire planar span still has dimension one.

At fixed \(z\), the failure vector is any four-bit word of even parity on YES or odd parity on NO, each with exactly four private completions. Each new cell can thus attain loss zero on YES and one on NO at every exterior. The grid with its original cycle attains zero on YES and \(E\) on NO. Altogether the two connected formulas have \(m=32E\) proper clauses on identical unsigned scopes, maximum occurrence at most 64, and minima \(0\) and \(2E=m/16\). Arbitrary site gauges preserve these facts. The original grid directions continue to supply the \(\Omega(\sqrt m)\) all-order lower bound on the width of the **full** term list. The marked determinant and the residual trellis use \(b=w=1\) at all sizes.

Write \(P_c(y)=\sum_{0\le j\le4,\ j\bmod2=c}\binom4j y^j\). The full partition is the original cycle-and-grid partition multiplied by \([4P_c(\eta)]^E\), with \(c=0\) on YES and \(c=1\) on NO. Any deletion leaving only field and pair terms must remove cubic mass \(20E\). The planar estimate keeping every constant assigns each new cell \(32\eta^2\) after summing its five sites. At \(\eta=2^{-256}\) the true multiplier divided by this estimate is at least \(2^{509}\) on YES and \(2^{255}\) on NO. The known cycle correction already exceeds one, so retaining the pair terms alone misses the actual \(6m=192E\) log tolerance on both.

There is a separate low-total-rank example with growing reuse. Repeat one four-clause XOR packet on a grid vertex and two fresh bits \(E\) times. The \(16E\) printed rows again have minima \(0,E\). The single cubic has coefficient magnitude \(4E\). Every grid word now has two completions at zero additional loss and two at additional loss \(E\). Its exact private factor \(2(1+\eta^E)\) divided by the retained factor \(4\eta^{E/2}\) exceeds \(2^{6m}\) for \(E\ge1\) at the stated penalty. On proper formulas of bounded occurrence \(\Delta\), a rank-\(r\) residual has total coefficient mass at most \(7\Delta r/3\). Thus logarithmic total rank already suffices for the previous exact rejection sampler at bounded occurrence. The histogram and the bounded-occurrence example with linear rank and nullity give additional coverage. [Pivot-column proof of the reuse bound](a-private-xor-cycle-over-the-planar-loss-histogram.md#when-low-total-rank-already-limits-coefficient-mass)

## The conditional marginal product still has exponential cost

Consider proposals that choose the grid and the cycle variables by any law, and fill the five fresh bits of each attached cell independently using their true conditional one-site marginals given this exterior. Even after revealing the whole failure vector of that cell, its four private completions differ by the two free flips
\[
            (\alpha,\alpha,\beta,\beta,\alpha\oplus\beta).
\]
Every one-site marginal is fair. If the proposals use independent writes across cells, their failure vectors are independent uniform words of the prescribed parity. The same statement holds if each cell receives a product of fair writes conditional on the previously generated cells. The target's projected failure vectors are independent with weights \(\eta^{|y|}/P_c(\eta)\), since this conditional law is identical at both values of every exterior bit \(z\). Projecting the second moment to these \(E\) vectors gives
\[
      C(P,Q)\ \ge\
      \left[\frac{8P_c(\eta^2)}{P_c(\eta)^2}\right]^E .
\]
At the specified cold penalty the base exceeds 7 on YES and \(19/10\) on NO, by substitution in \(P_0=1+6\eta^2+\eta^4\) and \(P_1=4\eta(1+\eta^2)\). The conclusion permits any completion of unexamined variables.

The simpler private cycle also obstructs the proposal drawing its exact planar core then filling its cycle fairly. Under this proposal the conditional mean of \(\eta^{jL}\) at a grid word, for residual loss \(L\) and \(j=1,2\), equals
\[
 \left(\frac{1+\eta^j}{2}\right)^E
 \left[1+(-1)^\sigma
       \left(\frac{1-\eta^j}{1+\eta^j}\right)^E\right].
\]
The core mean of \((-1)^\sigma\) is nonnegative. In the ungauged variables each edge is ferromagnetic and its spin expansion, up to a positive scalar, is \(1+\lambda s_us_v\) with \(\lambda\ge0\). Summing the marked numerator preserves only terms of the indicated boundary, all with nonnegative coefficients. This argument covers the ratio on both original signings and transports under the gauge. The \(j=2\) bracket therefore averages to at least one and the \(j=1\) bracket to at most two. The full second moment is at least \(\frac14[2(1+\eta^2)/(1+\eta)^2]^E\).

## Reproduction

The checker compares 3,072 signed and pinned planar histograms with literal enumeration, including 2,848 exact cancellations. It checks both residual methods, 189 joint pin patterns, 249 occupied cells, 126 complete conditional draws and 63 empty supports. With \(E=24\) the two 768-clause fixtures have residual rank 96, nullity 24, and 185 and 95 distinct loss levels. Direct enumeration of all \(2^{16}\) grid words, the conditional cycle binomial and the independently counted four-packet fillings reproduce both histograms. Mixed pins also force the rare odd-mark cycle sector, and the checker tests the coordinates of a full draw in that sector. Run with Python 3 and NetworkX. [Marked planar evaluator](../experiments/planar_cold_clause_partition.py) · [Ranked compiler and sampler](../experiments/ranked_planar_clause_loss.py) · [Exact checks](../experiments/check_ranked_planar_clause_loss.py)

    python3 -B experiments/check_ranked_planar_clause_loss.py
