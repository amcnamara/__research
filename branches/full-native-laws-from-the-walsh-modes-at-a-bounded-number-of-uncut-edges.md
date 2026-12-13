# Full native laws from the Walsh modes at a bounded number of uncut edges

**Theorem 24, version 1.0, November 29, 2026 UTC.** Fix a positive integer \(F\) and rational \(0<t<1\). On every original zero-pin projective MaxCut input with a connected recovered graph whose minimum number of uncut edges is \(1\le f\le F\), there is an exact expected-polynomial sampler of the complete microscopic word, a deterministic FPTAS for its absolute partition and an exact polynomial-time count of its microscopic minimizers. The graph may have unbounded order, degree and treewidth. The received input supplies the graph, actual spin frames, \(f\), the Walsh factors and all completion weights. Both the single-quartet geometry and the dependent three-port join work with either native printer. Complexity is polynomial for each fixed \(F,t\). The unrestricted old graph can encode arbitrary MaxCut. [Input recovery, Theorem 22](https://github.com/amcnamara/__research/blob/df038484/branches/reading-the-hidden-cut-graph-from-unpinned-projective-signs.md) · [Bipartite case and the isolated-vertex obstruction, Theorem 23](https://github.com/amcnamara/__research/blob/312264a9/branches/full-native-sampling-on-the-recovered-bipartite-cut-graphs.md) · [Sampler, count and original ground multiplicities](../experiments/full_projective_gibbs_sampling_at_bounded_cut_frustration.py)

## Two nonnegative contributions to the energy

There are \(q\) recovered old vertices, \(m\) old edges and \(L\ge2q\) weak copy spins per cluster. There are no isolated vertices under the connected positive-frustration hypothesis. The weak law after holding the strong ports at the reconstructed section has mass proportional to \(R^V\), for the actual microscopic odds \(R\) and wrong-line count \(V\). Enumerate sets of at most \(F\) old edges and solve the Boolean differences which leave exactly those edges uncut. Stop at the first feasible size \(f\). This costs polynomial time for fixed \(F\), including failure on input beyond the budget. A coherent optimum has measured port loss \(B_*=B_0-L^2(m-f)\). Theorem 22 proves this is the global minimum even for incoherent copy spins.

For a weak word let \(\mu_i\) be the cluster mean in the recovered frame. If \(ij\) is a nonedge, write its rank-one sign block as the product of two balanced vectors and call the normalized spin projections \(a_{ij}\) and \(a_{ji}\). They are oriented so their product gives the actual nonedge score divided by \(L^2\). Different nonedge factors incident with a cluster are orthogonal. Draw independent old signs of means \(\mu_i\) and put
```math
 D={\mathbb E}[\#\text{ uncut old edges}]-f,\qquad
 S=\sum_i\left(1-\mu_i^2-\sum_{j:\,ij\ {\rm nonedge}}a_{ij}^2\right)
             +\sum_{\{i,j\}\ {\rm nonedge}}(a_{ij}-a_{ji})^2 ,
```
where nonedges always join distinct vertices. Every displayed summand in \(S\) is nonnegative by Bessel's inequality. Every old realization has at least \(f\) uncut edges, so \(D\ge0\). Expanding the actual internal score \((L^2\mu_i^2-L)/2\), edge score \(-L^2\mu_i\mu_j\) and nonedge score \(L^2a_{ij}a_{ji}\) gives the exact identity
\[
                           G=\frac{V-B_*}{L^2}=D+S/4.
\]
The proof needs the terms discarded in the earlier coherent rounding inequality.

## The points where a majority pattern needs refinement

Take each cluster majority \(\tau_i\) with ties plus. Its old cut has uncut set \(U\) of size \(w\ge f\). Put \(d_i=1-|\mu_i|\) and \(p_i=d_i/2\), the probability the independent sign differs from its majority.

When \(w>f\), fix the majority values at the endpoints of any \(f+1\) edges of \(U\). With probability at least \(\gamma=2^{-\min(q,2f+2)}\) these edges all remain uncut. Hence \(D\ge\gamma\). On any edge the uncut probability is at least \((d_i+d_j)/4\), and on an edge of \(U\) it is at least \(1/2\). Therefore \(\sum_i d_i\le4(D+f)\) and \(w\le2(D+f)\). Use the ordinary coherent majority template, at distance \(j=L\sum_i d_i/2\) copies from the weak word. This gives
\[
               j/L+(w-f)\ \le\ 6(1+f/\gamma)G .
\]

When \(w=f\), let \(B\) be the at most \(2f\) endpoints of \(U\), and \(O\) the other old vertices. Condition on all of \(B\) retaining their majority under independent rounding. The probability is at least \(2^{-|B|}\). All \(f\) originally uncut edges remain uncut. On an edge from \(i\in O\) to \(B\), the extra uncut probability equals \(p_i\). On an edge within \(O\) it is \(p_i+p_j-2p_ip_j\ge(p_i+p_j)/2\). The unconditional excess is nonnegative on the complementary event. Thus
\[
             A_O=\sum_{i\in O}d_i\le4\,2^{|B|}D .
\]
This proof allows leaves, and needs no lower bound on expansion or on the number of distinct maximizing cuts.

For each \(i\in B\), partition its actual \(L\) copies by their joint signs on the nonedge factors toward the other vertices of \(B\). One observed column of each rank-one block suffices. There are at most \(2^{|B|-1}\) cells per cluster. Replace the spins on each cell by its majority, with ties plus. On \(O\) keep the single cluster majority. Let \(j\) be the total number of copies changed by this replacement. The normalized space of functions constant on those cells contains the constant and all retained orthogonal nonedge factors. The fraction changed inside a cell with mean \(s\) is \((1-|s|)/2\le(1-s^2)/2\). For a projection toward an exterior nonedge use \(a_{ij}^2\le2(a_{ij}-a_{ji})^2+2a_{ji}^2\). Summing gives
\[
 \sum_{i\in B}\left(1-\mu_i^2-\sum_{j\in B:\,ij\ {\rm nonedge}}a_{ij}^2\right)
      \le 2S+2\sum_{j\in O}(1-\mu_j^2)\le 2S+4A_O .
\]
The exterior copy distance is \(LA_O/2\). Combining both parts yields \(j/L\le S+5A_O/2\le(4+10\,2^{|B|})G\). In particular every exact minimizer has \(w=f\) and is constant on these measured cells, although a cluster can have different signs on different cells.

Both cases give the same usable marked loss bound, with
\[
 C=\max\{6(1+f/\gamma),\ 4+12\,2^{\min(q,2f)}\},\qquad
                 V-B_*\ge \frac{L}{C}j+\frac{L^2}{C}(w-f).
\]
All groups and tests in the definition of \(j\) depend only on the majority cut and the signed print.

## An exact proposal and absolute counting

Order the \(m\) old edges. Choose a uniform set \(U_0\) of \(f\) edges. Propose each of the \(m-f\) other edges at dyadic odds \(z\ge R^{L^2/C}\), producing extras \(E\). Keep only cases where \(U_0\) is the first \(f\) edges of \(U=U_0\cup E\) and the cut differences for this exact \(U\) are feasible. As the old graph is connected, one fair root chooses between its two majority sign words.

At \(E=\varnothing\), enumerate sign templates on the cells inside \(B\), keeping the prescribed cluster sign for a cluster with only one cell. At \(E\ne\varnothing\) use one coherent template. To make the simple proposal uniform, use a common slot range of size \(H\) equal to the maximum number of templates at any feasible optimum edge set. Reject excess indices. The logarithm of \(H\) is at most \(2f\,2^{2f-1}\). Propose each of the \(k=qL\) flipped copies independently at dyadic odds \(v\ge R^{L/C}\). Test that the resulting word has precisely the prescribed cluster majorities and, when required, the prescribed cell majorities. The dyadic exponents round down with a cap \(\max(32,k+m-f)\).

Each weak word has precisely one description passing these ownership checks. Its original majority determines \(U\), then the ordered \(U_0\), root, cell-majority template and flipped copies are forced. Accept a valid word with probability \(R^{V-B_*}/(v^jz^{|E|})\). Its accepted mass is exactly
\[
                 \frac{R^{V-B_*}}
                  {2\binom mf H(1+v)^k(1+z)^{m-f}} .
\]
At least one minimizing description has zero edits. For fixed \(f,R\), \(k+m=O(L^2)\) and \(\max(v,z)=\exp(-\Omega_{f,R}(L))\) on growing inputs. The expected number of trials is polynomial. The actual program accelerates very cold inputs by precomputing the admissible zero-edit templates. It samples the minimum zero-edit words uniformly, prices all other zero-edit words by their measured first gap, and gives the positive-edit class envelope \(2\binom mf H[(1+v)^k(1+z)^{m-f}-1]\). Within the latter class the first edit at position \(i\) has weight \(o_i\prod_{h>i}(1+o_h)\), where \(o_h\) is its copy or edge odds. Later edits use the original independent coins. All three classes therefore have the same accepted weight \(R^{V-B_*}\) per word, up to one common normalization. This avoids waiting for a rare edit merely to sample its conditional law.

For counting, enumerate canonical descriptions through total edit count \(b=j+|E|\le d\). Group by the actual integer \(V-B_*\). With \(M=k+m-f\) and \(v_0=\max(v,z)\), the omitted sum relative to one minimum word is at most
\[
                 2\binom mf H\,\frac{(Mv_0)^{d+1}}{1-Mv_0}.
\]
When \(M^2v_0\le1\), \(d=O_f(1+\log_M(1/\epsilon))\) suffices. The enumeration, including all slots and bases, costs \(\operatorname{poly}_f(M,1/\epsilon)\). At the finitely many smaller \(L\) failing this test at fixed \(F,t\), use a full weak census. The remaining strong-port correction is exactly Theorem 20 with \(\lambda\ge N/24\). It restores the full additive phase, every original private variable and the common anchor. Its separate outer cutoff supplies the absolute FPTAS after multiplication by \(2N W_0^{(N-1)(N-2)/6}R^{B_*}\). For a certificate at small width the implementation can also test all fillings of a logarithmic weak set to find a positive outside price while preserving the solved strong section.

Let \(g_*\) be the number of true minimum zero-edit templates. These are all weak ground words. If \(c_0,c_1\) are the lowest nonzero coefficients of the two fixed-anchor conditional line masses \(W_0,W_1\), the number of full microscopic minimizing words is exactly
\[
                      2N g_*\,c_0^{\,l-B_*}c_1^{\,B_*},\qquad l=(N-1)(N-2)/6 .
\]
For a single quartet \(c_0,c_1\) are its degree-zero and degree-one coefficients. On a join the even fixed triple has four loss-zero fillings, and the odd fixed triple has twelve fillings at its minimum seven. Thus the two joined coefficients in terms of the single ones are \(4c_0^{35}\) and \(12c_0^{28}c_1^7\). The checker derives the single coefficients from literal private truth tables and the two filling counts from all \(2^{12}\) words at each fixed triple.

## Positive frustration and noncoherent minima

In the original five-vertex bowtie, the two triangles \((0,1,2)\) and \((0,3,4)\) share vertex zero. The minimum uncut count is two. At majority bits \((0,0,1,0,1)\), vertices 1 and 3 are mutually nonadjacent and can both be flipped without changing the optimized cut. Replacing both coherent \(L=16\) clusters by their common signed frequency \(1+3\) changes sixteen individual copies. It leaves the true original core loss exactly at its minimum 20,928. The two internal-score decreases cancel the one nonedge-score increase. A bound charging distance from coherent optimal words would fail on this positive-frustration input.

Now attach an arbitrary path to the shared vertex and apply the original zero-pin encoder. This gives a growing connected family with \(f=2\). It has exactly 18 coherent and 16 noncoherent weak minimizers at every length. To see completeness, let \(I\) consist of clusters with \(|\mu_i|<1\). At \(D=0\), every independent sign choice on \(I\) has optimal old cut size. A mixed second difference of the uncut count on an adjacent pair is nonzero, so \(I\) is independent. Every path edge must cross in every choice, since each triangle already contributes one uncut edge. Its endpoints are therefore deterministic. The central vertex, even when the attached path is empty, can only be flexible alone. If \(I\) is a singleton, all its nonedge partners are constant. At \(S=0\) all its projections would then vanish and Bessel equality would force \(|\mu_i|=1\). The only possible nonempty \(I\) has one outer vertex from each triangle. Each remaining outer sign must oppose the center to allow arbitrary choices on its flexible neighbor. At each flexible cluster the entire spin function lies in the span of the constant and the balanced nonedge factor toward the other flexible vertex. A nonconstant Boolean function on those two factor cells is the factor or its negative. The square in \(S\) forces compatible signs at the two ends. All four choices of flexible pair, both central signs and both matched factor signs attain the minimum. For coherent words each triangle has three choices of the missed edge and the center has two signs.

Consequently exactly \(8/17\) of the complete microscopic minimizers have a noncoherent port representative. The two private-completion factors above agree word by word at fixed port loss. The same fraction holds up to \(\exp(-\Omega_t(L))\) for the observable under the **complete finite-temperature law** on this growing family. Use the canonically closest additive representative of the received ports and test whether it is one of the noncoherent weak minima. On any zero-edit template, the nonconstant clusters depend on at most three original Walsh signs apiece, since at most four vertices are endpoints of the two missed edges. Each cell is a joint character fiber under uniform copy index. Its mass is an integer multiple of \(1/8\). Characters outside the span average to zero on every fiber. The mean and every character coefficient are therefore multiples of \(1/8\). The energy identity thus places every positive zero-edit gap at least \(L^2/256\). The number of such templates is at most \(18H\). The mass with at least one edit relative to one minimum is bounded by \(2\binom m2H[(1+v)^k(1+z)^{m-2}-1]=\exp(-\Omega_t(L))\). Strong-port deviations have relative mass at most \((1+\exp(-\Omega_t(N)))^{N-1}-1\) by Theorem 20. Each of the 34 remaining weak words has the same weight after summation of all private states and additive phases.

On the compact 20-copy bowtie table, the independent \(2^{20}\) raw census also gives 34 minimizing words on nine old optimum edge sets. A run of 96 exact cold weak draws returned 46 noncoherent words. On the real 2,047-port zero-pin triangle a separate census across \(2^{24}\) original weak fillings confirms the normalized count around its six coherent minima. Twelve corrected port draws reached 12,144 at \(R=2^{-512}\). A smaller complete signed triangle exercises the physical fills and both ground-coefficient tables on both geometries and both printers. Its eight complete drawn or minimizing words scored 33,796,224 ordinary clauses. The original growing bowties are checked separately against the literal core syndrome. The unrestricted graph at growing frustration and the general conditional implication remain open. [Checks and input constructors](../experiments/check_full_projective_gibbs_sampling_at_bounded_cut_frustration.py)
