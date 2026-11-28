# Exact sampling of the matching-weighted interiors on two joined Margulis regions

On the indexed pair of Margulis regions joined by a linear matching, the **joint** homogeneous law of the two interior words modulo regional complementation has an exact expected-polynomial sampler at every original permitted compiler strength. The four regional orientations also give an exact expected-polynomial sampler for the full physical law on the contiguous packet ordering, together with one passive chart. The two charts whose reference words violate all matching edges must be included. The estimate that makes them samplable pays for every matching edge a raw defect could repair. [Original source and weighted-interior question](sampler-counterexamples.md#sampling-the-relative-orientation-of-two-regions) · [Physical packet expansion](perfect-passive-sampling-on-the-signed-expander.md)

## A cut estimate for the actual matching endpoints

Write \(s\in8\mathbb N\), \(m=s^2\), and index the vertices of each region by \(xs+y\) for \(0\le x,y<s\). In the Margulis multigraph print one undirected edge per vertex for each of the four forward permutations
\[
 H_j(x,y)=(x+2y+j,y),\qquad V_j(x,y)=(x,y+2x+j),\qquad j=0,1,
\]
modulo \(s\). Drop loops and retain repeated edges. The matching joins the identical indices in \(B=\{(x,y):xs+y\equiv0\bmod64\}\), so \(|B|=m/64\). Both regions and the matching carry equality tests. For a single region write \(D\) for a set, \(d=|D|\) and \(e=|\partial D|\), counting multiplicities. Then
\[
          e-|D\cap B|\ \ge\ (2/5)d,\qquad 0\le d\le m/2 .       \tag{1}
\]

Indeed let \(\alpha=d/m>0\) and \(G=8-5\sqrt2>37/40\). The degree-eight adjacency bound on the mean-zero subspace applied to the centered indicator gives \(e\ge Gd(1-\alpha)\). Loops contribute zero to its Dirichlet form. For \(1/16\le\alpha\le1/2\), the left side of (1) divided by \(d\) is at least \(G(1-\alpha)-1/(64\alpha)\). Concavity reduces the check to the two endpoints. The lower estimates \((37/40)(15/16)-1/4\) and \(37/80-1/32\) both exceed \(2/5\). [Formalized Margulis–Gabber–Galil spectral bound](https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html)

For the smaller sets let \(g=\gcd(s,64)\), \(q=64/g\). Both \(g\) and \(q\) divide \(s\), since \(g\ge8\) and \(q\) divides 8. Every endpoint has \(y=0\bmod g\). On a cycle of \(V_1\) the \(y\) coordinates advance by the odd step \(2x+1\). Modulo \(g\), each consecutive \(g\) steps visit every residue once. Hence a whole cycle has at most a fraction \(1/g\) of its sites in \(B\). A proper run of \(a\) consecutive sites of \(D\) in the cycle contains at most \(a/g+1\) endpoints. Write \(e_V\) for the boundary restricted to the edges printed by \(V_1\). There are \(e_V/2\) proper runs across all cycles, since each has one entering and one leaving edge. This gives \(|D\cap B|\le d/g+e_V/2\).

For a horizontal cycle at fixed \(y\), an endpoint requires \(g\mid y\) and
\((s/g)x\equiv-y/g\bmod q\). On an eligible row this selects exactly one class modulo \(q\), since \(s/g\) is invertible modulo \(q\) (the congruence is vacuous for \(q=1\)). The step \(2y+1\) of \(H_1\) is odd. The same whole-cycle and proper-run argument yields \(|D\cap B|\le d/q+e_H/2\). Here \(e_H+e_V\le e\), including when different generators print parallel edges.

Now use \(\alpha\le1/16\). When \(g=8,16\), average the two run bounds to obtain
\[
 \frac{e-|D\cap B|}{d}\ge\frac34\,G\,\frac{15}{16}
                           -\frac{1/g+1/q}{2}
                 \ge\frac34\,\frac{37}{40}\,\frac{15}{16}-\frac5{32}>\frac25 .
\]
When \(g=32,64\), use only the vertical bound. The corresponding lower estimate is
\((37/40)(15/16)/2-1/32=103/256>2/5\).
This proves (1), with the empty set immediate.

## Four homogeneous references

Take a word \(c\) constant within each region, with either orientation chosen in each. Let \(E(x)\) count failed raw equalities with multiplicity. Flipping \(D_A,D_B\) relative to \(c\) increases the internal failures by \(e_A+e_B\). The number of matching failures it repairs is at most \(|D_A\cap B|+|D_B\cap B|\), even when the reference has all \(m/64\) matching edges wrong. Thus (1) gives
\[
   E(c\oplus{\bf1}_{D_A\cup D_B})-E(c)
          \ge\tfrac25(|D_A|+|D_B|),\qquad |D_A|,|D_B|\le m/2 .  \tag{2}
\]
The single-region inequality also holds when the opposite end of every matching edge has an arbitrary prescribed spin.

In the isolated active law a raw word has relative weight \(t^{E(x)}\), with \(t=2\lambda/(1+\lambda^2)\le2^{-95}\). For reference \(c\), decompose a defect support into connected components in the raw graph. The change in energy adds across these components because no edge joins distinct components. Give a connected \(C\) weight \(t^{E(c\oplus{\bf1}_C)-E(c)}\), with zero weight if it has more than \(m/2\) sites in either region. By (2) each allowed activity is at most \(2^{-38|C|}\). Choose among the four gas charts with their exact weights, using prefactors \(t^{E(c)}\), and draw the selected gas exactly. Retain a draw only when both regional majorities select \(c\), using a fixed tie convention and restarting chart choice after rejection. Every word has one retained representation.

For a direct uniform acceptance bound, in any chart of maximum degree 64 and activity at most \(r^{|C|}\), \(r=2^{-17}\), a named site has occupancy probability at most \(\sum_{k\ge1}64^{2(k-1)}r^k=r/(1-64^2 r)=1/126976\). Removing a prescribed polymer gives an injection bounding its inclusion probability by its activity. The sum counts possible connected sets containing the site by rooted traversal. Markov's inequality therefore bounds the probability of at least half the sites occupied in *any* specified nonempty subset by \(2/126976\). Summing this over the two regions proves constant acceptance independently of how rarely the two mixed reference words occur. The same procedure with two references gives the homogeneous sampler for one region at arbitrary fixed matching spins. [Exact choice of chart weights](exact-chart-choice-from-small-insertion-ratios.md) · [Perfect gas draw](perfect-passive-sampling-on-the-signed-expander.md#an-exact-draw-without-a-partition-estimate)

To return the matching-weighted interior words, take the exact joint homogeneous sample just constructed and complement each region to place zero at its named site. For representatives with \(j\) matching failures the four preimages have total weight \(2t^{e_A+e_B}(t^j+t^{m/64-j})\), where now \(e_A,e_B\) count internal failures of the two representatives. Thus projection gives the required tilted law on both interiors. The orientation conditional from the original proposal can be drawn afterwards if needed. The cut calculation concerns the indexed matching above.

## Contiguous full physical packets

Keep the original fixed strengths, placing both padded equality gadgets of each raw edge together and both directions and all repetitions of each selector edge together as in the contiguous packet construction. Add the passive reference to the four active references. For a fixed active chart, a host component has raw defect sets \(D_A,D_B\), selector flips \(S\) and opened interpacket boundaries \(T\). Cap the number of raw defects in each region by \(m/2\) per component, and selector flips by \(N/2\) per component, where \(N\) is the number of selectors. Impose only the selector cap in the passive chart. The empty-term transfer at each actual reference supplies that chart's prefactor, so the two mixed words retain their physical matching penalties.

With packet boundaries closed, changing \(j\) raw sites at homogeneous selectors disturbs at most \(j\) pins and \(18j\) five-clause gates since the raw degree is at most nine. Removing the incident internal bridges while comparing the two words costs at most \(\rho^{182aj}<32^j\) under the original constraints. Apply (2) in the isolated gate ratio. Then change the selectors at that actual raw word, gaining at most \((6\lambda^5)^{|S|}\) including the selector cut and affected packet bridges. Each opened boundary costs at most \(\kappa=3/(1024^K-1)\). This bounds the full active component weight by
\[
       (32t^{2/5})^{|D_A|+|D_B|}(6\lambda^5)^{|S|}\kappa^{|T|}.
\]
The passive raw bound is \(32\lambda\) per site. The packet host has degree at most 48 and the original constraints force \(\kappa<2^{-28}\). All activities meet the exact chart-choice hypothesis. The closed-boundary factorization and the completion by full transfer apply at every reference. Rejection for a misplaced total majority, including a tie assigned elsewhere, now costs at most \(6/126976\) by the preceding site estimate on the two regions and the selector set. This proves exact expected-polynomial sampling of the full physical law on this ordering. It also provides a separate sampler for a source where the specified single-sweep proposals have exponential second moment. [Packet comparison and completion](perfect-passive-sampling-on-the-signed-expander.md#the-original-strengths-suffice) · [Single-sweep lower bound](sampler-counterexamples.md#one-color-sweep-misses-opposite-phases-in-two-connected-regions)

On eight square tori representing all four possible gcd values, the finite control checks the printed multiedges and matching, 1,440 permutation orbits, 775,936 proper cyclic intervals, 128 raw cuts and 512 energy comparisons across regional references. It checks the scalar bounds using rationals and separately enumerates 64 orientation sums on coupled triangles. Run `python3 -B experiments/matching_weighted_expander_interiors.py`. [Finite control](../experiments/matching_weighted_expander_interiors.py)
