# Exact private completion from rounded cubic cores

Let \(G\) be a connected bridgeless loopless cubic graph on \(k\) vertices, allowing parallel edges. Use the original 21-row signed NAE block at each vertex, with the three incident edge bits as shared cores. Allow site switches throughout, whole-row reversals, and arbitrary row and literal order. Count monochromatic incident triples \(M(c)\) in the unswitched core coordinates. At **every** original fixed compiler strength and every legal physical layout,
\[
             \pi\{2^{-37}k\le M(c)<k/8\}=1-e^{-\Omega(k)}.             \tag{1}
\]
For cyclically joined Petersen copies the sharper interval \(0.0013<M(c)/k<0.0015\) has physical probability \(1-e^{-\Omega(k)}\).

Consider \(T\) attempts. On each, after any previous outcomes, draw either the edge cores of a tie-free hyperplane on any optimal Gram or fresh independent fair core bits. Grant the **exact physical conditional on every other variable** given the chosen cores. A reported trial selected using its complete physical output still has
\[
 C(\pi,Q)\ \ge\ (1-o(1))^2 e^{\kappa k}/T,\qquad
 \kappa=\tfrac12 D_{\rm Ber}(1/8\Vert1/4)>0.024 .
                                                                    \tag{2}
\]
On the Petersen ring one can take \(\kappa=\tfrac12D_{\rm Ber}(0.0015\Vert1/4)>0.139\). In fact any conditional completion retaining the sampled cores obeys (2). The test uses only the cores. The native Gram search still gives a perfect word with inverse-polynomial probability and a deterministic matching direction gives one with certainty. [Cubic source, Gram identities and search](hyperplane-words-on-cubic-nae-contacts.md)

## The core marginal from counting perfect extensions

At a vertex each of its three core pairs \(i,j\) has one private \(z\), a primary \(\operatorname{NAE}(i,j,z)\), and three \(\operatorname{NAE}(i,-z,w)\) and three \(\operatorname{NAE}(j,-z,w)\) with distinct private \(w\)'s. Count its \(2^7\) private fillings with weight \(v\) per failed native row. For equal and unequal cores respectively the generating polynomials are
\[
       A(v)=64v+(1+v)^6,\qquad B(v)=16(1+v)^3.
\]
For equal cores, matching them with \(z\) costs one primary and leaves all helpers free. The other \(z\) makes each of the six helper bits contribute \(1+v\). For unequal cores either \(z\) leaves three helper bits free and three subject to a single possible failure. Variables are private across pairs. With \(M=M(c)\) the generating polynomial for fixed shared core word \(c\) is
\[
  F_c(v)=A(v)^{k+2M}B(v)^{2k-2M},\qquad F_c(0)=256^{k-M}.
\]
Define \(\nu(c)=F_c(0)/\sum_dF_d(0)\), the core marginal of the uniform distribution on perfect native fillings. Switches preserve this count. This ideal law is itself a pairwise antiferromagnet on the line graph. For core signs (sigma_ein{-1,1}), the monochromatic indicator on a star is ((1+sum_{e<f}sigma_esigma_f)/4), with the sum over its three incident pairs. Thus each local pair contributes (-log(4),sigma_esigma_f) to the ideal log-density, counting repeated pairs by incidence.

## A physical comparison that charges each failed clause

Write \(N=\lceil\sqrt{129k/2}\rceil^2\) for the number of selectors. There are \(3k/2\) shared cores, \(21k\) private source variables and \(42k\) ordinary OR clauses. Let \(P_{\mathrm a}\) be the physical core marginal given the active selector majority. With \(\lambda=(2559/2560)^a\le2^{-96}\), we have the pointwise comparison
\[
 e^{-\delta k}\nu(c)\le P_{\mathrm a}(c)\le e^{\delta k}\nu(c),
 \qquad \delta=1100\lambda<2^{-85}.                                  \tag{3}
\]
It holds uniformly over all printed orders, including the exceptional connector.

For a proof, first set all selectors to one. Take as reference the integrated ternary trace with all body and probe controls true, on this very same ring; denote it by \(H\). All \(N\) rewards are free. For a Boolean word with \(V\) body violations exactly \(aV\) private letters change relative to this trace. The isolated normalization ratio is \(\lambda^V\). Removing the bridges incident to those changed letters leaves identical expectations in the two product pair laws. Reinstating them costs at most \(\rho^{2aV}\), \(\rho=(1024^K+2)/(1024^K-1)\). Hence its trace is bounded above by \(H d^V,\ d=\lambda\rho^{2a}\le2\lambda\). Every fully satisfying Boolean word has exactly trace \(H\). This compares individual minority controls with the all-true reference regardless of the number of untouched ring letters. [Local bridge comparison and original compiler strengths](interior-selector-marginal.md#is-bridge-controlled-edges-on-a-single-positive-ring)

For a true ordinary OR clause, summing its gate bit gives at most \(1+d\) in this scalar upper estimate. The correct gate has zero violations and the wrong gate violates a row. For a false OR either gate choice violates at least one of its five guarded clauses, giving at most \(2d\). A failed NAE row has exactly one false ordinary OR. Every perfect native filling has a unique perfect gate assignment. Thus the homogeneous active weight at fixed core word lies between \(2^N H F_c(0)\) and \(2^N H(1+d)^{42k} F_c(2d)\). Including every active-majority selector word multiplies the upper bound by at most \((1+\zeta)^N\), \(\zeta=\lambda^{Jh-5}\rho^{2D_1}\le2\lambda\). This component estimate holds at each fixed word of all nonselector Booleans and therefore survives the sum over them at fixed cores. [Full minority comparison](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

For \(v\ge0\), \(A(v)\le e^{70v}\) and \(B(v)/16\le e^{3v}\). There are \(3k\) pair factors and \(N\le80k\) for \(k\ge2\). The log overhead above \(2^NHF_c(0)\) is at most
\[
 N\zeta+42kd+210k(2d)\le1084\lambda k .
\]
The normalized comparison (3) follows. This family is satisfiable for every core word. Its passive probability is at most \(0.6^N\) by the original exponential phase estimate. Also \(\min_c\nu(c)\ge2^{-3k/2}256^{-k}\), directly from its explicit weights. Consequently the **full** core marginal satisfies
\[
 (1-0.6^N)e^{-\delta k}\nu(c)
      \le \pi_C(c)\le\big(e^{\delta k}+2^{-36k}\big)\nu(c).             \tag{4}
\]
Here \(N\ge64k\) and \(0.6^{64}2^{10}<2^{-36}\). In particular taking the ideal core law \(\nu\) followed by exact physical completion costs at most \(e^{\delta k}+2^{-36k}\). This upper bound has a small fixed exponential rate. If the strengths instead vary with size subject to the original inequalities and \(k\lambda=O(\log k)\), it supplies polynomial second moment with the stipulated completion.

## Star counts under the physical target and the two proposals

At fixed exterior cores, changing an incident triple can change \(M\) at most at its own vertex and the at most three opposite endpoints. The ratio of any two of its eight masses under \(\nu\) is at most \(256^4\). Among eight configurations two are monochromatic. At any such exterior, and therefore after any subset of its coordinates is summed, the probability of a monochromatic triple is at least
\[
                         b=(1+3\cdot256^4)^{-1}.
\]
Choose an independent vertex set of size at least \(k/4\) by greedy deletion. The corresponding edge triples are disjoint. On exposing them successively each conditional probability is at least \(b\). The binomial lower-tail estimate gives \(\nu\{M<bk/8\}\le e^{-bk/32}\). Here \(b/8>2^{-37}\) and \(b/32-\delta>2^{-40}\). Thus (3) transfers a linear lower density to the full physical target.

For the upper density, a perfect matching exists since the graph is bridgeless and cubic. Equivalently \(1/3\) on each edge is in the perfect-matching polytope by the odd-cut inequalities. Set its edges to one. The complementary 2-factor is a union of cycles of lengths \(\ell\ge2\), including parallel two-cycles. On each choose any subset of pairwise nonincident edges to be one, setting the rest zero. Every star then has both values. A cycle has \(L_\ell\) such subsets, where \(L_2=3,\ L_3=4,\ L_\ell=L_{\ell-1}+L_{\ell-2}\) for \(\ell\ge4\). Thus \(L_\ell\ge2^{2\ell/3}\), by induction using \(2^{4/3}\le2^{2/3}+1\). There are at least \(2^{2k/3}\) all-mixed words. Comparing their ideal mass with that of all \(2^{3k/2}\) words having \(M\ge k/8\) yields \(\nu\{M\ge k/8\}\le2^{-k/6}\). [Edmonds, *Maximum Matching and a Polyhedron with 0,1-Vertices*, 1965](https://www.math.u-szeged.hu/~hajnal/courses/MSc_Optimalizalas/Edmonds.pdf)

By (3) and the passive bound, the physical mass of the event \(E=\{2^{-37}k\le M<k/8\}\) is at least
\[
                1-e^{\delta k}(e^{-bk/32}+2^{-k/6})-0.6^N .
\]
At every optimal Gram the three incident signed unit core vectors sum to zero, by the attained sum-of-squares identity. A tie-free linear functional cannot have the same strict sign on all three. Every such proposal gives \(M=0\), even with a data-dependent direction or a different optimal Gram on each attempt.

Under fair independent cores, a fixed star is monochromatic with probability \(1/4\), and each bit is read at two stars. For \(t>0\) write \(f_v=e^{-t\,1_{\{v\ {\rm monochromatic}\}}}\). Integrate each edge bit in turn. Cauchy–Schwarz replaces the two incident functions by their respective root mean squares in that bit. Repeating the operation computes their full \(L^2\) norms, since successive squared norms sum the squared initial function. Consequently
\[
   \mathbb E_{\rm fair}e^{-tM}\le\prod_v(\mathbb E f_v^2)^{1/2}
                         =[(3+e^{-2t})/4]^{k/2}.
\]
Optimization gives \(\Pr_{\rm fair}(M\le uk)\le e^{-kD_{\rm Ber}(u\Vert1/4)/2}\) for \(0<u<1/4\), with \(D_{\rm Ber}\) the binary relative entropy in nats. This estimate holds at every fresh fair attempt conditional on the history. A union bound gives \(Q(E)\le Te^{-\kappa k}\) for any returned trial. Cauchy–Schwarz on \(E\) proves (2).

## A quantitative interval on the growing Petersen ring

Remove the same edge from each of \(r\) Petersen copies and cyclically join its two sides to the neighboring copies as in the cubic construction, so \(k=10r\). For the ideal law let \(\tau=1/256\) and count monomials \(z^{M}\). In a cut copy fix its incoming join bit to zero. Let \(d_j,o_j\) count its \(2^{14}\) internal edge words at \(M=j\) with outgoing bit zero or one. Direct enumeration gives the following exact arrays in increasing order of \(j=0,\ldots,10\).

| End bits | Coefficients |
| --- | --- |
| Equal | 891, 3160, 4605, 3960, 2470, 1032, 210, 40, 15, 0, 1 |
| Different | 910, 3114, 4592, 4064, 2428, 964, 256, 48, 6, 2, 0 |

Write \(d(z),o(z)\) for these polynomials and \(L(z)=d(z)+o(z)\). Complementing all bits supplies both rows of the two-state transfer. Its cyclic count is exactly \(Z_r(z)=L(z)^r+[d(z)-o(z)]^r\). For one Petersen graph, closing the cut gives 1,782 all-mixed words out of 32,768, and ideal mean fraction \(0.001381978844\ldots\). On the growing Petersen ring the ideal limiting fraction is
\[
 \frac{\tau L'(\tau)}{10L(\tau)}
   =\frac{11661158295744177976321}{8587835652590322291310849}
   =0.001357869289\ldots .
\]
The limit follows by differentiating the trace formula, using \(|d(\tau)-o(\tau)|<L(\tau)/2\). To transfer an interval at the *original fixed strengths*, use two rational tail certificates. For \((s,j)=(31/32,13),(33/32,15)\) the displayed integer arrays give
\[
 \left(\frac{L(s\tau)}{L(\tau)}\right)^{1000}
             \le s^j(99999/100000)^{1000}.
\]
For the lower endpoint use \(s<1\) in Markov's inequality, for the upper endpoint use \(s>1\). The expectations equal \(Z_r(s\tau)/Z_r(\tau)\le4[L(s\tau)/L(\tau)]^r\). Each unwanted ideal tail at fraction \(j/10000\) is therefore at most \(4e^{-10^{-5}r}\). By (3) the physical probability outside the specified open interval is at most
\[
                 8e^{-(10^{-6}-\delta)k}+0.6^N .
\]
This proves the stated physical interval and gives the larger fair-branch exponent in (2). The asserted limit above concerns the known ideal law.

The same two-state transfer samples and scores ideal cores exactly. Start the incoming bit uniformly. At each copy, weight the outgoing choice by its transfer entry times the entry of the remaining matrix power returning to the initial bit. Enumerate the finitely many internal words at the chosen endpoints with weights \(256^{10-M}\). The resulting atom is \(\tau^{M}/Z_r(\tau)\). Integer weights have \(O(k)\) bits and this exact draw takes expected polynomial bit time. This gives an executable core law and the quantitative comparison (4) alongside the obstruction to Gram and fair core draws.

The checker enumerates 1,536 private native fillings and 384 literal ternary gate traces with permuted private copies and a shifted probe. It verifies 41,378 fully conditioned eight-entry ideal star tables on four cubic multigraphs, both rational Petersen tail certificates, 31 polynomial trace identities and 68 exact draw probabilities on cyclic joins. [Reproducer](../experiments/cubic_gram_core_completion.py)
