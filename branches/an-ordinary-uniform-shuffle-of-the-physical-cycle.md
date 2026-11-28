# An ordinary uniform shuffle typically defeats physical cycle histograms

Fix the cycle's legal pin and clause selector roles, the probe and all originally permitted fixed strengths \(a,J,K\). Permute its \(M\) **individually labeled private body edges uniformly**, leaving the probe and its shifted outgoing bridge at the end. With probability at least \(1-e^{-\alpha n}\) over this ordinary shuffle, the resulting fixed physical target has full relative importance second moment \(C\ge e^{\beta n}\) against every proposal uniform at fixed wall and ones counts. The constants \(\alpha,\beta>0\) depend only on the strengths. The histogram weights can depend on the complete returned order, and the proposal can use exact physical completion.

The same order event gives exponential cost for every fixed cyclic-pattern length and \(C\ge\exp(\Omega(\sqrt n/\log n))\) simultaneously through \(\ell\le \ln n/[12\ln(1/e_0)]\), with \(e_0=[1+(342/341)^{21a}]^{-1}\). In particular this covers the short original spacers outside the earlier all-order bulk criterion. The algorithm can check the structural certificate in an individual permutation. The argument uses the normalized physical law of that particular order throughout the local comparison. [Deterministic order with the given roles](adverse-cycle-orders-with-prescribed-selector-roles.md) · [Earlier partition-weighted random generator](generating-adverse-orders-on-the-physical-cycle.md)

## A patch can occur in scattered positions

First run the supplied-role packing independently of the shuffle. It selects triples of raw sites in three distant intervals. Each pair of pin sites in the first two intervals is joined by a selector path of length at most 256. Its seed includes the path and all remaining supplied gate hosts of those raw sites. The third site has its own seed. Let \(V_i\) be the distance-\(r\) neighborhood of each seed, where \(r\) is the fixed shielding radius of the supplied-role theorem. All these neighborhoods have disjoint one-step outer layers and avoid the probe. Their sizes are at most \(bB_r\), where \(b=265\) and \(B_r=1+8+\cdots+8^r\). The packing is deterministic and gives linearly many triples for all sufficiently large \(n\). [Punctured expansion and packing constants](adverse-cycle-orders-with-prescribed-selector-roles.md#packing-all-preassigned-roles-and-available-donors)

Retain only a prefix of the packing, if necessary, to leave at least \(d_0\ge n/4\) raw sites in the final half of the raw cycle whose supplied pin selectors lie outside **every** retained interior. These sites form a pool of safe donor bits. The pin allocation is injective and each triple removes at most \(2bB_r\) sites from the pool, so \(m_0\ge\nu n\) triples remain for a fixed computable \(\nu>0\) and large \(n\). For instance the first \(\lfloor c n\rfloor\) triples from the cited packing fit this cutoff by its explicit choice of \(c\), and one may use \(\nu=c/2\). Each donor supplies all \(a\) labeled copies of its raw pin. Those copies have true control at both selector values whenever that raw bit is zero.

For each retained triple mark as focal every original private copy of a pin, reward or clause gate hosted in its two interiors, and of each selector equality touching either interior. Include each private gate's selector-free tail and all copies of crossing and parallel edges. The \(t\) focal labels of one triple are distinct from all other triples' focal labels and from all safe pin copies. They satisfy \(1\le t\le t_*=2D\) with \(D=a(7+16J)bB_r\).

Let \(L\) be one larger than the certified donor run length in the supplied-role proof. Call a triple successful in an order if all its focal positions are at least \(L\) positions from either end of the linear body, consecutive focal positions of this triple differ by at least \(2L+1\), and the \(L\) preceding and following labels at **each** focal position are safe pins of \(2Lt\) distinct raw bits. The focal positions can otherwise occur anywhere, with arbitrary intervening body words, including the focal factors of other triples. These conditions depend only on the printed order and the given roles.

For a fixed successful triple, reveal the raw exterior with both immediate neighbors of every tested center one and its observed donor bits zero. The \(2t\) runs of true private transfers are disjoint. Write \(u,v\) for the right and left Perron vectors of the ordinary true transfer \(T\), normalized by \(v^\top u=1\), with \(\Pi=uv^\top\). Replace these runs \(T^L\) by \(\Lambda^L\Pi\). The entrywise relative error of a single replacement is at most \(10\,2^{-L}\). Between its two projections each focal letter \(P_c\) becomes its scalar \(v^\top P_c u\) times a projection. More explicitly, after extracting the known powers of \(\Lambda\), the trace of the replaced ring is
\[
       \left(\prod_{i=1}^t v^\top P_{c_i}u\right)
       \left(\prod_{i=1}^t v^\top A_i u\right),
\]
where \(A_i\) is the intervening exterior matrix product and contains the probe if that exterior segment crosses it. An empty intervening segment contributes one. The exterior product depends on none of the local raw centers, interior selectors, or their hosted auxiliaries, since **every** body copy whose truth can depend on these variables was marked. The external selector values at crossing equalities occur only as arguments of the marked local factors and in the exterior law. Donor labels in the replaced runs are true under the observation. No adjacency between successive focal positions of the same patch is needed.

The first product is exactly the scalar patch law at \(k=(v^\top P_0u/\Lambda)^a\in[\lambda/2,2\lambda]\), with \(\lambda=(2559/2560)^a\). With \(\Gamma\) the wired pair covariance lower bound, the earlier certified width obeys \(10\,2^{-(L-1)}<\Gamma/[10000(D+1)]\). Applying the entrywise errors of the \(2t\le4D\) replacements gives total logarithmic weight error at most \(\Gamma/2500\). The remaining ring can be arbitrarily coupled outside the two neighborhoods. The same component exchanges, majority comparison and all-ones wired reference as in the supplied-role proof therefore apply at *this fixed order*, including when any other triples have already been observed. The physical active-majority conditional triple then satisfies
\[
         \operatorname{Cov}(X,Y)-\operatorname{Cov}(X,Z)\ge\Gamma/2 .
 \tag{1}
\]
The comparison replaces only the two neighborhoods of the triple whose conditional is being evaluated. This is crucial because replacing all successful tests at once would accumulate a linear number of local errors. [Wired covariance and exchange of scattered gate hosts](adverse-cycle-orders-with-prescribed-selector-roles.md#why-every-component-of-a-seed-is-exchanged)

## The exact finite probability and concentration under ordinary shuffling

Put \(h=2Lt\). The exact success probability for a specified test is
\[
        p_t=\frac{\binom{M-h}{t}}{\binom Mt}
               \frac{(d_0)_h a^h}{(M-t)_h},                    \tag{2}
\]
with zero if the positions or distinct donors do not fit. Here \((s)_h\) is a falling factorial. The focal positions form an ordinary uniform \(t\)-subset. For sorted positions indexed from one, subtract \(L+2L(i-1)\) from the \(i\)th. The valid subsets become all \(t\)-subsets of \(\{1,\ldots,M-h\}\). Conditional on any such positions, there are \(h\) distinct required neighboring positions. They see a uniform ordered sample of the other \(M-t\) labels. Assign them \(h\) distinct donor bits, then choose one of each bit's \(a\) copies. This gives (2) and accounts for the body endpoints next to the probe.

For all sufficiently large \(n\) the first ratio is at least \(1/2\) uniformly over the bounded values of \(t\). We have \(M\le C_0 n\) with \(C_0=a(15+32J)\), from \(M=a(11n+N+2J|E_{\rm sel}|)\), \(N\le4n\), and selector degree at most eight. As \(d_0\ge n/4\), every donor draw in (2) has conditional probability at least \(a/(8C_0)\) of drawing from the remaining unused safe bits. Hence
\[
             p_t\ge p_*=\tfrac12[a/(8C_0)]^{2Lt_*}>0.           \tag{3}
\]
Let \(H\) be the number of successful tests. Its mean is the computable sum of (2) and is at least \(\nu p_*n\). Transposing two labeled positions changes \(H\) by at most \(B=4L+4\). Only the owners of the two moved focal labels can have their spacing conditions changed. All other affected tests must have a focal position within distance \(L\) of one of the two changed positions. Every such focal position has a single owner.

Reveal the permutation one label at a time. Completions for any two choices of the next label are in bijection by one transposition, so the conditional expectations differ by at most \(B\). The resulting bounded-difference martingale gives
\[
  \Pr[H<\nu p_* n/2]\ \le\
       \exp[-\alpha n],\qquad
       \alpha=\frac{\nu^2 p_*^2}{8C_0B^2}>0 .                   \tag{4}
\]
This concerns uniform labeled permutations themselves. No partition functions occur in the probability measure used in (2)–(4). [Azuma's martingale inequality](https://www.jstage.jst.go.jp/article/tmj1949/19/3/19_3_357/_article/-char/en)

Different successful tests can request the same raw donor. One donor's \(a\) pin copies are within distance \(L\) of at most \(2La\) focal positions in total. Each test uses at most \(2Lt_*\) donor bits. Greedily retaining tests and discarding their donor conflicts leaves at least \(H/(1+4aL^2t_*)\) tests whose exterior donor requirements are pairwise disjoint. Their centers are still in the three fixed lanes and every donor is in the last half of the raw cycle. The successful retained tests, their surrounding labels, and their disjoint donor sets form a polynomial-time checkable certificate for the individual order.

## The full moment at a certified order

Let \(m\) be the number retained after donor conflicts. For wall/ones retain all of them and set \(s=1\). For cyclic windows of length \(\ell\) take \(s=\max(1,\ell-1)\) and thin once more until the centers of different triples are at raw distance greater than \(2s\). Greedy thinning keeps at least \(m_s\ge m/[3(4s+1)]\), since raw locations are distinct. Every triple spans three macroscopically separated lanes. Require all \(6s\) raw collar bits to be one and all its used donor bits zero. Each such pattern has conditional probability at least \(b_s=e_0^{6s+2Lt_*}\) given previously exposed disjoint patterns under the physical active-majority law. Thus the probability of fewer than \(b_s m_s/2\) eligible triples is at most \(e^{-b_s m_s/8}\).

At a fixed exterior each eligible triple is permutation invariant under any allowed histogram proposal. Changing the three values by permutation leaves the walls and ones unchanged. For \(\ell\)-windows the surrounding ones give the same three windows at each center offset as a multiset. Both statements continue to hold when conditioning on an arbitrary previous triple prefix and summing future triples. By (1) the physical conditional triple has total variation at least \(\Gamma/12\) from that proposal, so their affinity is at most \(u=\sqrt{1-(\Gamma/12)^2}\). The conditional affinities multiply upon backwards summation. The low-count exterior contributes at most \(e^{-b_s m_s/16}\), by Cauchy–Schwarz. Using the physical active-majority mass at least \(31/32\) and projecting from arbitrary full completions then gives
\[
     C_{\rm full}\ \ge\ \frac{(31/32)^2}{4}
         \exp\!\left[\,2\min\{1/16,-(\ln u)/2\}\, b_s m_s\right]. \tag{5}
\]
Equation (4) makes \(m\ge\nu p_* n/[2(1+4aL^2t_*)]\) with the claimed high probability. Equation (5) gives a positive exponential rate at fixed \(s\). In the stated logarithmic range \(e_0^{6s}\ge n^{-1/2}\), giving the simultaneous stretched-exponential guarantee. The constants can be extremely small. The same certified event gives exponential cost through \(\lfloor\log_2 n\rfloor-B\) by comparing the physical cross-arc pairs with a conditional-product envelope for all histogram calibrations. [Logarithmic threshold under ordinary shuffling](the-logarithmic-histogram-threshold-under-uniform-shuffling.md)

The rational control checks 126,000 complete labeled permutations, 105,840 transpositions, 13,700 exposed-prefix expectations and 480 donor-conflict cases. Scattered projections satisfy 216 fixed-order transfer identities including a shifted probe. In a full 155,058-label example the verifier recognizes a test with 330 scattered focal factors. An ordinary seeded shuffle at this finite size certifies zero tests. These finite controls check the combinatorics and the physical factorization, while (3) and (4) give the large-\(n\) frequency. [Uniform order and certificate](../experiments/uniform_cycle_shuffle.py) · [Exact checker](../experiments/check_uniform_cycle_shuffle.py)

    python3 -B experiments/check_uniform_cycle_shuffle.py
