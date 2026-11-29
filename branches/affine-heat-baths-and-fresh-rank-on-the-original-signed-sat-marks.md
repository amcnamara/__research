# Affine heat baths on the signed four-site SAT marks

November 29, 2026. A single sweep on the actual signed marks is exactly samplable by retaining satisfied equations and doing one binary affine solve. On the original regular lift, a sweep from **any** current word has linearly many fresh independent measured bits with exponentially high probability. The complete pattern requires changing at least \(0.497P\) bits of an independently refreshed proposal with the same probability. On arbitrary measured directions, a complementary coupling bounds this correction by the codimension of the attainable group patterns. It gives a finite-time certificate for reaching a marked-error threshold from a fair start. [Original ideal concentration and erasure experiment](recovering-the-fourier-labels-still-misses-the-marked-sat-gibbs-word.md) · [Exact implementation on received printers](../experiments/affine_heat_bath_on_received_signed_marks.py)

## Joint law and rank accounting

Write \(a_i\ne0\) for the measured coefficient masks, \(b_i\) for their targets, \(P\) for their count, \(N\) for the number of exterior bits and \(W(x)\) for the number of failures. Put \(u=(98303/98305)^2\), or allow any fixed rational \(0<u<1\). The joint unnormalized weight of the exterior and its set of retained literal indices is
\[
      u^{P-|F|}(1-u)^{|F|}\,{\bf1}[a_i x=b_i\ \text{for every }i\in F].
\]
Summing over \(F\) gives \(u^{W(x)}\). Given \(x\), each satisfied mark opens independently with probability \(1-u\). Given \(F\), the exterior is uniform on the retained affine system. It has \(2^{N-r_F}\) points, where \(r_F\) is the rank of the retained masks. These two conditionals prove reversibility. From a fair raw exterior \(v\), add any fixed linear section solving \(A_F z=A_F(v+x)\). This draws the entire conditional, including its kernel bits. If \(r\) is the rank of all masks, the measured pattern itself has precisely \(r-r_F\) fresh independent fair bits. The empty retained set has positive probability from every starting word. This is the Edwards–Sokal construction applied to signed affine tests. The earlier native pair implementation used connected components for unsigned edges. [Edwards and Sokal, Phys. Rev. D, 1988](https://doi.org/10.1103/PhysRevD.38.2009) · [Earlier ferromagnetic native sections](preparing-biased-sections-through-random-cluster-bonds.md)

There is also an exact normalization check connecting the two acquisitions. Put \(q=(1-u)/(1+u)\), take each literal index in an independent set \(B\) with probability \(q\), and let \({\cal C}(B)\) say its equations are consistent. Direct summation of the joint weight gives
\[
 \frac{\sum_x u^{W(x)}}{2^N((1+u)/2)^P}
      ={\mathbb E}\left[2^{|B|-r_B}{\bf1}_{{\cal C}(B)}\right].
\]
Indeed a consistent set has \(2^{N-r_B}\) witnesses and \(q/(1-q)=(1-u)/(2u)\). At the original amplitude \(t=1/98304\) this is precisely the squared norm of the signed Fourier fiber sum, since \((1+t)^2/(1+t^2)=2/(1+u)\). It exceeds \(\exp(P/120000)\) on the published YES outputs. The affine heat bath draws its retention set conditional on its present exterior, so its implementation uses neither this normalizer nor an independent-\(B\) rejection step. [Original norm lower bound](recovering-the-fourier-labels-still-misses-the-marked-sat-gibbs-word.md)

## Comparing the genuine sweep with independent group updates

Group identical masks into \(k\) directions with \(R_j\) copies, \(m_j\le R_j/2\) minority signs and majority bit \(b_j^*\). Let \(d_j=R_j-2m_j\), let \(C\) be the binary linear space of attainable evaluations on the distinct directions, and put \(c=k-\dim C\). Every complete pattern \(y\) has score
\[
       W(y)=\sum_j m_j+\sum_jd_j{\bf1}[y_j\ne b_j^*].
\]
A group freezes its current evaluation if at least one satisfied copy opened. Its chance to remain free is \(u^{R_j-m_j}\) when correct and \(u^{m_j}\) when wrong. The unconstrained group bath keeps a frozen bit and replaces each free bit independently by a fair coin. With wrong-state probability \(p\) initially, its wrong probability after \(T\) sweeps is
\[
  e_j+(p-e_j)(1-\gamma_j)^T,\qquad
  e_j=\frac{u^{d_j}}{1+u^{d_j}},\qquad
  \gamma_j=\frac{u^{m_j}+u^{R_j-m_j}}2 .
\]
This follows by writing both off-diagonal transition probabilities, even when the two sign counts tie.

Given the genuine frozen groups \(J\), start with the same independent free coins. Extend a basis of the frozen masks by free masks in any fixed order. Keep the proposed values on these new basis rows and compute the other free values by linear substitution. Frozen values come from the previous exterior, so they are consistent. The result is uniform on every feasible group pattern extending the frozen values. Among the free coordinates precisely
\[
             h_J=c-|J|+r_J
\]
are recomputed. Conditional on the frozen set and old word, the number of **changed** bits has the exact distribution \(\operatorname{Bin}(h_J,1/2)\), independent of the values on the extended basis. Prior to substitution the recomputed positions had independent fair bits. In particular one can couple the genuine run to the unconstrained per-coordinate Markov chains using the same freeze and refresh coins at coordinates where their current values agree. Start these chains from the same genuine pattern. At each step existing disagreements occupy at most their previous positions before substitution. After \(T\) steps the two vectors differ at at most \(Tc\) positions, or at most the sum of the actual changed counts along the genuine run. This is a coupling proof; the implementation samples the genuine raw exterior in each sweep.

From a fair exterior the initial evaluations of distinct nonzero masks are fair and pairwise independent. Independent group transitions preserve pairwise independence. Consequently the comparator score has the mean given by the preceding formula at \(p=1/2\), and variance at most \(\sum_jd_j^2/4\). A deterministic allowance is the sum of the largest \(\min(k,Tc)\) weights \(d_j\). Adding this allowance to an upper tail bound for the comparator yields a first-passage bound for the declared heat bath. For bounded group weights and bounded site incidence there is an exponential tail for any fixed positive fraction of \(P\) above the mean. Use one independent random tape per group and the independent initial site bits. Changing a group tape affects one final comparator coordinate, while a site affects only its incident directions. McDiarmid's bounded differences inequality applies directly. Conditional on an arbitrary fixed starting pattern, group comparators are fully independent and the same argument uses their individual initial values.

## What an affine solve changes on the genuine lift

Here \(D=3571320\), \(N=60P/D\) and each site appears in at most \(D\) measured masks. The compiler's four-site marks on sufficiently large successful high-girth outputs are distinct, since sharing all four sites would give a bounded ordinary incidence cycle. Greedily select at least \(P/(4D)\) site-disjoint measured directions, and designate one site of each. Pre-toss a coin with opening probability \(1-u\) at every literal, allowing it to retain only a currently satisfied equation. If every opportunity at a designated site is closed, its selected mark has a pivot there unavailable to the retained span and to all the other selected marks. Thus \(r-r_F\) dominates the number of these untouched sites. Its expected lower bound is \(u^D P/(4D)\) for every input word. One opportunity changes the untouched count by at most four. Bounded differences gives, except with probability \(\exp[-\Omega_D(P)]\),
\[
                    r-r_F\ \ge\ u^D P/(8D)>2^{-210}P/(8D).
\]
This also gives an upper bound \(2^{-u^D P/(8D)}\) on each complete measured atom conditional on such a retained set.

There is a separate lower bound on coordinating independent proposals. Except with probability \(e^{-P/200000}\), at most \(P/10000\) marks freeze, uniformly in the old word. Apply Markov to \(2^{|F|}\) and use \(1-u<41\cdot10^{-6}\). Conditional on \(F\), put independent fair proposals on every free literal. For a specified attainable vector, the Hamming distance on the free bits has a fair binomial law with at least \(0.9999P\) trials. Its mean exceeds \(0.497P\) by at least \(0.00295P\). Hoeffding and a union over at most \(2^N\) attainable patterns give a probability below \(e^{-P/200000}\) that *any* such pattern is within \(0.497P\), since \(2(0.00295)^2-(60/D)\log 2>1/200000\). Thus linear repair is genuinely performed by the solve. These two rank estimates apply after any chosen history. Neither estimates the probability of obtaining a low-error pattern on every reduced YES. That first-passage problem is open.

The signed checker verifies both conditionals, all 26,496 word-pair reversibility identities, 480 literal bond sums and 4,248 conditioned fibers. Another 7,027 proposed free vectors reproduce the binomial correction laws. The implementation folds parallel copies exactly, using outward integer powers for the probability that all their literal coins close. Ninety-six original-scale updates and 45 outward-power controls passed. [Reproducer](../experiments/check_affine_mark_bonds_and_rank_repairs.py)
