# Scoring a capped sampler on every physical path word

On the same signed equality path, layout and fixed compiler strengths as the positive-erasure construction, an expected-polynomial-time generator can leave **at least \(\lceil pn\rceil\) true signs unread on every source draw**, where \(p=2\lambda/(1+\lambda)^2\). For all sufficiently large \(n\), its raw proposal \(Q_h\) satisfies
\[
       \sup_x\frac{\pi_{h,X}(x)}{Q_h(x)}
          \le \frac{8}{1-2e^{-\alpha n}}
\]
for an explicit fixed \(\alpha>0\). Given all signs after emission, there is a **deterministic fully polynomial-time relative approximation scheme** for \(Q_h(x)\) at every specified raw word. Exact physical conditional completion preserves the likelihood ratio and gives bounded full relative second moment. Its joint proposal score also admits relative approximation by the fixed-word physical count. [Layout, strengths and local gas sampler](skipping-signs-on-a-physical-path.md) · [Clamped physical conditional and weight](completing-raw-words-on-the-full-spin-reduction.md)

The proof controls the probability of exceeding the query budget conditional on *each* output of an uncapped simulation. This lets a known point mass replace the previous randomly guessed-sign branch.

## Clamping the actual source word

Retain the preceding construction's \(J=B\), \(\varepsilon=2p\), \(U=[10^6(a+1)(J+1)(B+1)]^{12}\), \(r=\varepsilon/(10^5U^4)\), and its choice of \(K\). Write \(A=U^{1/3}\). The nominal degree bound \(U\) remains the code alphabet. The host size is at most \(An\), and a size-\(m\) trial can read at most \(Am\) signs. Indeed there are at most \(16n\) selectors, \(n\) blocks and \(16n[a(7+8J)+1]\) bridges. Each vertex lists fewer than 100 packages or raw inputs, with fewer than \(2B\) signs in each package and at most a constant number of additional signed literals per changing work row or bridge endpoint. Marked runs use only packages on the component and its listed predecessor. These estimates are below \(A\), and \(2B\le A\). All implementation choices, including root and vacancy orders, are independent of the sign cache. The cache counts distinct reads and freezes the capped procedure before an excessive read.

Fix one unfiltered selector chart \(b\) and a word \(x\). In the homogeneous active reference, a transition producing an error must have refreshed. A correct transition refreshed with probability
\[
                        s=\frac{p}{1-p}.
\]
Conditioned on the word, the posterior flags are independent from edge to edge, as follows by factoring its transition likelihood. In the passive reference the flags remain independent of the word with refresh probability \(2p\ge s\). Write \(u_j(x)\) for the resulting probability of no refresh in block \(j\). In the active chart it is zero on a block containing an error, and otherwise it is \([(1-2p)/(1-p)]^{L_j}\). In the passive chart it is \((1-2p)^{L_j}\). Since \((1-2p)/(1-p)\le\sqrt{1-2p}\) and \((1-2p)^B\le r\), in either chart
\[
          u_j(x)\le\sqrt r,\qquad z_j(x)=u_j(x)/(1-u_j(x))\le2\sqrt r.
\]

The gas conditional on \(x\) uses **the original host, compatibility and per-component selector cap**. Replace each marked block's weight by \(z_j(x)\). The chart prefactor becomes \(E_b(x)=H_b(x)\prod_j(1-u_j(x))\), where \(H_b(x)\) is the homogeneous unbridged raw weight with the gates and rewards summed. To verify this, generate the original independent flags first and condition on the realized word. Specifying which blocks had no refresh has probability \(\prod_{j\in D}u_j(x)\prod_{j\notin D}(1-u_j(x))\). Given the word, homogeneous private gate laws and the isolated actual endpoint maps depend on it and the selector settings. Their remaining seeds are independent of the flag histories. Consequently the selector energy difference and the bridge weight factor over the original components as before, and each clamped pointwise weight has bound
\[
             R_{C,x}\le (2\sqrt r)^{|C|}.
\]
The nonempty flag histories of the unmarked blocks stay independent conditional on both \(x\) and the component configuration. Keeping the original compatibility matters since connections through marked blocks can affect the selector cap.

## Failed searches conditional on a particular output

Let \(\Gamma\) denote the accepted components, \(V=\sum_{C\in\Gamma}|C|\), and \(M\) the sum of sizes of **all** nonempty trial codes in the uncapped sampler. For a single root request, consecutive independent trials stop at the first success. Its list of failed trials is independent of the successful trial, including the latter's component, marks and vacancy subroutine records. This follows by factoring the probability of any list of failures followed by any successful event, or summing the geometric series. The exponential moment of the cost of that failed list is at most \(1+20r\): it is a subcost of the unconditioned root request, whose branching-tree estimate is uniform over residual hosts. Independence gives the same bound after fixing the successful event. Discarded trial seeds are never reused.

There are at most \(H\le An\) outer requests. A final occupied answer \(C\) costs \(|C|\) units for its own code. Its successful vacancy test asks at most \((U+1)|C|\) additional roots, all of which return empty. A successful empty trial has zero code cost and no children. At each of these roots all work preceding the final successful trial has just the failed-list law. The residual host is determined by the outer selections or the already verified vacancies. Conditioning on the final component choices, their retained marks and the independent fill-in seeds therefore gives
\[
 \mathbb E[e^M\mid\Gamma,\text{retained data}]
 \le e^V(1+20r)^{H+(U+1)V}\le e^{20rH}6^V .                          \tag{1}
\]
The retained data determine \(x\). Virtual tests inside discarded trials have already been charged to their failed lists. This treats the algorithm's actual rejected sign queries even on a rare output.

In the clamped gas, the probability a specified compatible collection is present is at most the product of its activities, since the remaining partition is on a smaller induced host. Expand \(6^V=\prod_C[1+(6^{|C|}-1)\mathbf1\{C\in\Gamma\}]\). At most \(HU^{2(m-1)}\) connected sets of size \(m\) can occur. Thus
\[
 \log \mathbb E[6^V\mid b,x]\le
 \frac{12H\sqrt r}{1-12U^2\sqrt r}\le24H\sqrt r .
\]
In particular (1) gives \(\mathbb E[e^M\mid b,x]\le\exp(44An\sqrt r)\).

In each unmarked block, the posterior flags conditioned nonempty dominate the count of independent Bernoulli-\(s\) flags there. This follows by coupling the edge probabilities first and redrawing an all-zero block. Marked blocks can erase at most \(2BV\) edges. Conditional on \(\Gamma,b,x\), the actual final refresh count therefore dominates \(Z-2BV\) where \(Z\sim\operatorname{Bin}(n,s)\). A final refreshed edge needs no sign in decoding, although its sign might have been inspected in a trial. The number of signs still unread is at least \(Z-2AM\) in this coupling since \(V\le M\). No independence between \(Z\) and \(M\) is necessary.

The constants give \(800A^2\sqrt r\le p^2\). For example, setting \(P=U^{1/12}\) makes the left side \(800\sqrt{2p/10^5}/P^{16}\), and \((1-2p)^B\le r<1/2\) implies \(B\ge1/(4p)\) by Bernoulli's inequality. The stipulated \(P\ge10^6(B+1)\) implies the claim. Consequently Markov's inequality in (1) bounds \(\Pr\{M>p^2n/(4A)\mid b,x\}\) by \(e^{-p^2n/(8A)}\). Since \(s\ge p+p^2\) and \(s\le2p\), the binomial lower tail at \((p+p^2/2)n\) is at most \(e^{-p^3n/16}\). Except on these two events, the integer number of unread signs is at least \(\lceil pn\rceil\). With
\[
 \alpha=\min\{p^3/16,\ p^2/(8A)\},\qquad \delta_n=2e^{-\alpha n},
\]
the uncapped overflow probability conditioned on **any** \(b,x,h\) is at most \(\delta_n\).

## A proposal whose rare atoms can be scored

Take \(n\ge n_0=\max\{B,\lceil4/\alpha\rceil\}\). With probability one half output the all-zero raw word. Otherwise choose one enlarged chart uniformly and run the previous exact component sampler with a hard cap of \(n-\lceil pn\rceil\) distinct true reads. If it attempts another read, emit the all-zero word immediately. For \(n<n_0\) use a uniform raw word and read no signs. These bounded lengths affect only the fixed constant in the full-moment statement. Complete the emitted word using the true physical conditional.

Let \(Q^0\) be the uncapped fair-chart raw law for \(n\ge n_0\), \(e_x\) its conditional overflow probability, \(\bar e=\sum Q^0(x)e_x\), and \(D\) the all-zero point mass. The exact density, integrating out the trial histories, satisfies
\[
 Q_h(x)=\tfrac12(1-e_x)Q^0(x)+\tfrac12(1+\bar e)D(x),\quad
 (1-\delta_n)\widetilde Q_h(x)\le Q_h(x)\le(1+\delta_n)\widetilde Q_h(x),
 \qquad \widetilde Q_h=(Q^0+D)/2.                                     \tag{2}
\]
The independent zero branch makes the upper bound hold also at the recipient of every overflow. The chart comparison \(Q^0\ge\pi_{h,X}/4\) now gives the stated pointwise domination. In particular the hard cap no longer needs a guessed-sign contribution. There is no assumption that the uncapped or capped simulator visits every history equally often.

For scoring, let \(Z_b,Z_{b,x}\) be the unrestricted gas partitions with the original per-component cap before and after clamping, and \(E_b=H_b\prod_j[1-(1-2p)^{L_j}]\) the unpinned prefactor. With all signs available the homogeneous factors and the flag products are explicit rationals. Marginalizing the marked seeds gives exactly
\[
               Q^0(x)=\tfrac12\sum_{b=0,1}
                    \frac{E_b(x)Z_{b,x}}{E_b Z_b}.                    \tag{3}
\]
Neither count enforces a global-majority test, since the source simulator samples the enlarged charts.

Here is a direct deterministic relative counting algorithm for all four partitions in (3). Its proof also gives a finite-history evaluator at very high precision. In the clamped root routine use a rational code envelope \(t\in[2\sqrt r,4\sqrt r]\), found by rounding up to a power of two. Use \(r\) itself for the unpinned routine. For either envelope \(t'\), the same finite-branching-tree proof gives \(\mathbb E e^{M_1}\le1+20t'\) for a single root's total code mass \(M_1\) measured in size units. In fact \(U^2t'\le4/\sqrt{10^5}\), \((1+20t')^{U+1}\le2\), and \(6U^2t'<1/2\). The base weights and local mark probabilities are exactly evaluable rationals. During deterministic enumeration, treat each finite categorical draw and each rational accept/reject decision as a single weighted symbol.

Truncate a root history when its total nonempty code size would exceed \(j\). Its missing probability is at most \((1+20t')e^{-j}\). All remaining histories can be enumerated in \(\operatorname{poly}(n)\exp(O(j+1))\) bit time at these fixed parameters. A size-\(m\) code uses \(2(m-1)\) ports and can schedule at most \(1+(U+1)m\) more trial requests. Each product seed scope has \(O(m)\) symbols in a fixed alphabet, and every site address and recursive return order is determined by the preceding choices. A unary encoding of each nonempty size thus gives a fixed alphabet description of length \(O(j+1)\). Overlong sizes are discarded as a single uncounted tail. The rational weight of a particular recorded history has polynomial bit length in \(n+j\). Even a common denominator obtained by multiplying all enumerated denominators has at most \(\operatorname{poly}(n+j)\exp(O(j+1))\) bits.

Sum the recorded probabilities of an empty answer to approximate \(a_G(v)=Z_{G-v}/Z_G\). It is at least \(1/(1+\theta_{t'})\), the probability of an immediate empty trial, for \(\theta_{t'}=t'/(1-U^2t')\). On a sequence of \(H\) successive single-vertex deletions, \(Z_G\) is the product of the \(H\) inverse vacancy probabilities. Set \(j=O(\log[(H+1)/\eta])\) so that the relative error at each root is at most \(\eta/[20(H+1)]\). The product gives a deterministic relative approximation to \(Z_G\) within \(\eta/5\) for \(0<\eta\le1/2\). This uses the actual local seed integrand and accounts for all long shapes in the error bound. A more general connected-polymer counting theorem also applies in this decay regime. [Mann and Waite, Theorem 1, v1, December 10, 2025](https://arxiv.org/html/2512.10134v1#S3)

For requested relative accuracy \(0<\eta\le1/2\), if \(\delta_n\le\eta/8\), use (3) to compute \(\widetilde Q_h(x)\) within \(\eta/8\) relative error. Equation (2) then gives the requested accuracy for the actual capped marginal. The numerical regime can be chosen with rational conservative bounds for the exponential. For example the sufficient cutoff \(n\ge \lceil\log_2(16/\eta)\rceil/\alpha\) suffices and its complement has \(n=O(\log(1/\eta))\).

For that complementary regime, truncate the entire capped computation at total code size \(j\). The capped run is a prefix of its uncapped coupling. The unconditional missing mass is at most \((1+20r)^H e^{-j}\), including failed recursive searches. There is a known atom lower bound \(Q_h(x)\ge e^{-Dn}\) for a fixed computable \(D\). In the active chart the homogeneous word has probability at least \(p^n/2\). Its clamped empty gas term has weight one, \(\prod_j(1-u_j(x))\ge2^{-n}\), and \(Z_1\le\exp[Hr/(1-U^2r)]\le e^{2rAn}\) by summing all candidate activities. Equations (2) and (3) imply \(Q_h(x)\ge(p/2)^n e^{-2rAn}/16\) for \(n\ge n_0\). One can use \(D=\lceil\log(32/p)+2rA+2\rceil\); the uniform small-length case has an exact score already.

Use \(j=\lceil(D+20rA)n+\log(2/\eta)\rceil\), increasing to a conservative integer if necessary. Enumerate the recorded paths emitting \(x\), including forced zero outputs from overflow, with their true rational probabilities. Their total misses at most \(\eta Q_h(x)/2\). The same coding argument now has \(O(n)\) outer roots and \(O(n)\) additional fill-in seed symbols, giving cost \(\operatorname{poly}(n+j)\exp(O(n+j))\). In this regime \(n+j=O(\log(1/\eta))\), hence the cost is polynomial in \(1/\eta\). The two branches cover arbitrary precision, including rare raw words whose likelihood is exponentially small. With all signs available, multiply this score by the known joint unnormalized physical weight divided by the clamped physical normalizer to score the completed proposal.

The construction provides an unread fraction of order \(p\) at the earlier fixed strengths. The largest such fraction on the full physical path with only a second-moment requirement is still unknown. [Physical necessary fraction](sign-queries-on-the-fixed-physical-path.md)

An exact check compares flag-history summation with clamped component counts at 256 signed chart atoms, including components whose admissibility depends on a block mark. A truncated vacancy scorer agrees with independently enumerated gas probabilities to its certified accuracy in 140 cases. The hard-cap mixture was checked at 2,048 source atoms on a five-edge path. Its unconditional overflow was \(11/243\) and the largest conditional overflow was \(3/16\). [Exact controls and truncated scorer](../experiments/scoring_capped_physical_path.py)

    python3 -B experiments/scoring_capped_physical_path.py
