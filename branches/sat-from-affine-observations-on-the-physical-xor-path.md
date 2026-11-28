# SAT from sparse affine observations on the physical XOR path

At each length use one unsigned path with 24 repeated XOR outputs per edge. The physical instance, all parent freedoms and its private-edge order can be chosen independently of the formula. Only the affine observations on its outputs encode the formula. Write \(z_i\) for the XOR of the 24 output bits on edge \(i\).

On a \(k\)-edge path, estimating the base-two logarithm of the probability of consistent observations to additive **\(k\) bits** is SAT-hard even when every observation involves at most three edge parities and each edge parity occurs at most three times. If either of these two limits falls to two, a deterministic polynomial-time algorithm achieves this accuracy. The conclusions hold at every original fixed compiler strength and every legal order. For the hard evidence, a sample of the conditional syndromes yields a verifiably low-loss old word on YES with probability at least \(1-2^{-19m}\), where \(m=k/7\) counts the old clauses. Every produced evidence system is consistent on both promises. Its feasibility can be checked by elimination on binary equations.

The derived hardness is for inference after observations that can join different edges of the path. Individual edge parity observations already allow exact full sampling at every order, even when their probability is exponentially small. [Individual-edge theorem](observing-the-parity-of-the-physical-xor-outputs.md)

## Physical weights of complete syndromes

Use the two isolated homogeneous selector masses \(E_0,E_1\), in the same units, with all parents free. These are explicit products of rational packet and parent sums. The two homogeneous output error probabilities are \(p_0=\lambda/(1+\lambda)\) and \(p_1=2\lambda/(1+\lambda)^2\), with \(0<\lambda\le2^{-96}\). Conditional on the parents, each block consists of independent errors around the preferred bit. In the active phase that bit can change across the path. Complementing 24 bits preserves their parity, so the syndrome bits in reference \(b\) are independent with common odd probability \(s_b=[1-(1-2p_b)^{24}]/2\), even after forgetting the parents. The odds \(r_b=s_b/(1-s_b)\le96\lambda\le2^{-89}\) follow from \(s_b\le24p_b\le48\lambda<1/2\). Define the reference probability of **one specified syndrome** of weight \(j\) by
\[
     G(j)=\sum_{b=0}^1 \frac{E_b}{E_0+E_1}(1-s_b)^k r_b^j .
\]
This quantity, without a binomial coefficient, is rational and exactly computable in polynomial bit time. [Homogeneous references and endpoint integration](observing-the-parity-of-the-physical-xor-outputs.md#why-the-reference-parents-stay-independent)

For an arbitrary set \(A\) of syndromes let \(G(A)=\sum_{z\in A}G(|z|)\). In common physical units its unnormalized mass lies between \((E_0+E_1)G(A)\) and \(F(E_0+E_1)G(A)\), with
\[
 F=(1+\lambda)^N(1+\theta)^M < 2^{k/200}.
\]
Here \(N=\lceil\sqrt{121k+1}\rceil^2\le144k\), \(M\) counts the private pairs, and \(\theta=3/(1024^{K+1}-1)<\kappa/1024\) is the right-endpoint spacer correction at strength \(K\). Both homogeneous empty terms are present. Classify each selector word by majority. Flipping its minority set \(S\) from that background costs at most \(\lambda^{|S|}\) in the isolated, color-summed weight at fixed free Boolean assignment. Every restored spacer factor is at most \(1+\theta\). Summing minority sets then bounding all spacers gives \(F\), uniformly under the syndrome restriction. In the compiler \(M\le D_0N\), \((1+\kappa)^{D_0}\le1.01\), so \(D_0\kappa\le.01\) by Bernoulli's inequality. It follows that \(\ln F\le144k(2^{-96}+.01/1024)<k\ln(2)/200\). In particular the **normalized** physical probability is between \(G(A)/F\) and \(F G(A)\). For two unnormalized restricted masses compared to each other, only the numerator needs the upper factor \(F\). [Uniform boolean-event comparison](physical-xor-output-pins-between-parent-resets.md#an-exponentially-rare-observation-separates-parent-sampling-laws) · [Original strength bounds](physical-xor-tables-with-the-parents-supplied.md#weighted-incidence-at-the-original-strengths)

## Seven syndromes encode one clause

Use Håstad's perfect-completeness E3-SAT reduction with a fixed promise of zero violations on YES and at least \(m/16\) on NO. Delete unused variables. For each clause, let \(t_1,t_2,t_3\) be its literal truth values, with one denoting true. Allocate a separate path edge to each nonempty \(S\subseteq\{1,2,3\}\), intended to have
\[
                 z_S=1\oplus\bigoplus_{i\in S}t_i .
\]
Impose the four affine equations \(z_{12}\oplus z_{13}\oplus z_{23}=1\) and \(z_i\oplus z_{jk}\oplus z_{123}=1\) for the three complementary singleton/pair choices. The equations are independent because each singleton has its own pivot, followed by the nonzero pair equation. All eight intended words solve them and have different singleton vectors. In the occurrence list of each variable join consecutive singletons by a binary equation whose right side is the XOR of the two signs. These chains enforce a single decoded variable value even with arbitrarily high original occurrence. Every singleton has at most three checks, each pair two, and the triple three. A physical check reads at most 72 named bits. Each of those output bits occurs in at most three checks. [Håstad, JACM 2001, Theorem 6.5](https://johanhastad.se/optimalinap.pdf)

The evidence words are in bijection with the old assignments. When the clause is false all seven syndrome bits equal one. Otherwise the nonzero linear functional \(S\mapsto\bigoplus_{i\in S}t_i\) is one on four of the seven nonzero subsets. Consequently
\[
                       |z(x)|=3m+4V(x),
\]
where \(V(x)\) counts violations. An explicit feasible evidence word is obtained by encoding \(x=0\) on either promise. The physical ring gives it positive mass.

Put \(B=G(3m)\), \(k=7m\), and let \(A\) be the evidence. On YES, \(\pi(A)\ge B/F\). For the high-loss subset \(A_{\rm bad}\) with \(V\ge m/16\),
\[
 G(A_{\rm bad})\le 2^{3m} B\,(2^{-89})^{m/4}.
\]
On NO the upper bound applies to all of \(A\), so \(\pi(A)\le 2^{-19m}B\). On YES, dividing its upper **unnormalized** physical mass by the lower mass of one satisfying word gives \(\pi(A_{\rm bad}\mid A)\le2^{-19m}\). These estimates use \(\log_2 F<7m/200\). An estimate of \(\log_2\pi(A)\) within \(k=7m\) distinguishes the two cases by comparison to \(\log_2 B-9m\). Approximating \(\log_2 B\) to a tenth of a bit leaves strict slack for \(m\ge1\).

Verifying \(V<m/16\) also turns any uniform polynomial-time conditional syndrome sampler of polynomial reverse second moment on every YES into a SAT decision by repetition. Indeed its chance to pass is at least \((1-2^{-19m})^2/C\), by Cauchy–Schwarz. Count malformed or incompatible words as failed attempts. On NO no decoded assignment can pass. Exact expected-polynomial-time full physical sampling therefore gives SAT in BQP for a quantum procedure, or SAT in RP for a randomized classical one, by a polynomial time cutoff. Conversely the corresponding SAT decision supplies perfect expected-polynomial sampling under this evidence by adding its binary verifier to the positive rational weighted-witness construction. Thus the exact conditional sampling problem on these compatible inputs characterizes the corresponding SAT inclusion. [Exact sampling from bounded-error SAT decision](exact-physical-sampling-from-a-bounded-error-sat-decision.md)

The random information-set decoder for these unguarded equations has exponentially small chance of passing on a connected bounded-degree YES family even though its output law has full support. Every satisfying assignment is realizable by some choice of column order. [Basis support and native loss](random-column-bases-on-the-sparse-affine-sat-evidence.md)

## Either incidence limit of two gives a coarse score

For consistent affine observations with at most two syndromes per check, propagate binary offsets in each connected component. Each unpinned component has two orientations, and a pinned component has one. In homogeneous chart \(b\), sum the product probabilities of the allowed orientations of each component, then multiply over components. Isolated coordinates are included. Combining both charts gives \(G(A)\) exactly in polynomial bit time. Thus \(\log_2 G(A)\) has error less than \(k/200\) for the physical log probability. A supplied set of \(h\) coordinates hitting every ternary check also gives this accuracy by splitting into \(2^h\) disjoint pin assignments and summing their reference probabilities.

For a different restriction, allow arbitrary check width but put each syndrome coordinate in at most two checks. Make the checks vertices of a multigraph. A coordinate incident to two checks is their unit edge. Connect a singly incident coordinate to a dummy vertex whose demand is the XOR of all original demands. Leave zero-incidence coordinates at zero in a minimum-weight solution. A compatible word of minimum weight is a minimum \(T\)-join, where \(T\) consists of the odd-demand vertices including the dummy if required. In each component pair its demand vertices by minimum-weight perfect matching in the shortest-path metric. Adding the paths modulo two gives an optimal join, since every join can be decomposed into paths pairing the demands and cycles. This works with parallel edges and checks in separate components. [Edmonds and Johnson, Mathematical Programming 1973](https://research.ibm.com/publications/matching-euler-tours-and-the-chinese-postman)

Let \(j\) be the minimum weight and \(d\) the nullity of the evidence matrix, obtainable by binary elimination. Then \(G(j)\le G(A)\le 2^dG(j)\) by monotonicity of both chart weights. Reporting \(\log_2 G(j)+d/2\) has physical error at most \(d/2+k/200\le0.505k\), before rounding the logarithm. These algorithms give finite scores for consistent evidence. Inconsistent evidence can be detected exactly and has probability zero. The logarithmic precision here is extensive; exact conditional generation with two-coordinate joins is a separate question.

## Finite controls

Run `python3 -B experiments/check_affine_xor_path_evidence.py`. The checker enumerates 68,608 syndrome candidates over 28 formulas, verifies the loss identity and both incidence bounds, and expands the rows onto a dispersed printed fixture with 336 actual outputs. It also compares odd/even syndrome atoms with an independent signed transfer calculation on a two-copy miniature. [Reduction and finite controls](../experiments/check_affine_xor_path_evidence.py)

The signed-component and minimum-join scorer accepts rational chart weights, odd probabilities and the binary evidence matrix. Its controls compare 338 component scores and 115 join bounds against 57,538 enumerated words. Run `python3 -B experiments/scoring_sparse_xor_path_evidence.py` with NetworkX available for matching. [Scorer and controls](../experiments/scoring_sparse_xor_path_evidence.py)

## One fixed edge reads the SAT answer

The affine observations can also put the answer into the parity of the **first** edge, with every individual parent and output still free of pins. Take a gap formula with \(m\) clauses, duplicating the list 32 times if necessary so that \(m\) is divisible by 32. Put \(r=m/32\). Add a switch \(y\) and one free helper \(d_c\) for each old clause \(c=(u,v,w)\). For each such clause print two triples
\[
                 (\neg y\vee u\vee d_c),\qquad(\neg d_c\vee v\vee w).
\]
Include \(r\) additional copies of \((y,y,y)\), with one of these clauses first. At \(y=0\), all helper pairs can pass by choosing \(d_c=0\) and the \(r\) additional clauses all fail. At \(y=1\), minimizing each pair over its helper gives exactly the original clause loss, and all the additional clauses pass. The resulting list has \(M'=2m+r\) triples and at most \(4m+1\) variables. Repeated literal positions have distinct syndrome sites and the previous occurrence chains identify their decoded values. Apply the seven-syndrome construction to this list. The first edge is the first singleton for \(y\), so \(z_1=1-y\). Every constraint still has width at most three and every coordinate still has degree at most three.

On YES the desired switch value \(y=1\) has a configuration with loss zero and \(y=0\) always loses at least \(r\). On NO the desired \(y=0\) attains loss \(r\) and \(y=1\) always loses at least \(m/16=2r\). Thus in each case every wrong switch costs at least \(4r\) extra odd syndromes compared with **one** correct configuration. Each homogeneous chart pays this penalty relative to that same word. Summing before applying the uniform physical upper bound gives
\[
  \Pr_\pi(\text{wrong switch}\mid A)
      \le F\,2^{4m+1}(2^{-89})^{4r}
      < 2^{-6m},\qquad k=7(2m+r),\quad m\ge32 .
\]
Here \(F<2^{k/200}\) and all hidden variables and actual printed colors are summed in the physical measure. The first 24-bit parity is therefore zero on YES and one on NO with the indicated error. A uniform bounded-error estimator to additive \(1/4\) of this *one* conditional marginal, or a procedure that returns the bit within total variation \(1/4\), decides SAT. The fixed-edge statistic uses guarantees on both promises. A verifier for a complete below-threshold word can instead use a YES-only guarantee. Computing the fixed-edge response efficiently on these coupled observations remains open.

The switch checker enumerates the signed helper controls and sums the 32 distinct helpers analytically on two exact examples, one on either promise. The evidence matrices have 455 syndromes and rank 419. It also checks their incidence bounds using the actual 10,920 output positions per example. Run `python3 -B experiments/reading_one_affine_path_syndrome.py`. [Switch controls](../experiments/reading_one_affine_path_syndrome.py)
