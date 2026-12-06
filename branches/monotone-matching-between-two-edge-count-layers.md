# Monotone matching circuits between sparse and dense edge-count layers

**Theorem.** Let a public residue modulo \(M\) select a separate monotone Boolean circuit for perfect matching on an \(n\)-by-\(n\) bipartite graph. Each circuit may share any AND or OR gate arbitrarily and need only be correct on its assigned inputs. For every fixed \(c>0\), throughout \(1\le M\le(1-c)n^2\) some circuit has size \(2^{n^{1/3-o(1)}}\). For each fixed \(\epsilon>0\), the size is superpolynomial even throughout \(M\le n^2-n(\log n)^{3+\epsilon}\), for sufficiently large \(n\). When \(M\ge n^2-O(n)\) there are polynomial-size monotone circuits for every residue. The bounds also apply to the earlier matching-permission encoding by its exact Boolean feasibility correspondence. [Earlier constant-residue projection](monotone-pin-feasibility-with-a-public-edge-count.md)

The lower bound uses the ordinary adjacency matrix. Positive and negative comparison graphs need only agree on the **advice**. Their edge counts can differ. For example, on a five-by-five input, one circuit promised either five or seventeen edges already forces all three-by-three matching decisions on the identity-block embedding. Its gates receive no promise on that embedded cube.

## Exactly which weights force matching on an embedded cube?

Write \(E(X)=\operatorname{diag}(X,I_{n-k})\) for an arbitrary \(k\)-by-\(k\) Boolean matrix \(X\), with \(1\le k\le n\). Let \(W\subseteq\{0,\ldots,n^2\}\) be the set of visible edge counts. For each \(1\le u\le h=\lfloor(k+1)/2\rfloor\), put
\[
 L_u=n-k+k^2-u(k+1-u),\qquad U_u=n^2-u(n+1-u).
\]
Every monotone function \(C\) agreeing with perfect matching on all the visible layers satisfies \(C(E(X))=\mathrm{MATCH}_k(X)\) for **all** \(X\) if and only if
\[
 n\in W\quad\text{and}\quad W\cap[L_u,U_u]\ne\varnothing
 \quad (1\le u\le h).
\]

A minimal positive graph is a permutation matrix. Its embedding has exactly \(n\) edges and sits below every embedded positive graph containing that permutation. If \(n\) is invisible, one may remove the down-set of one embedded permutation from the ordinary positive set, obtaining a monotone extension that misclassifies it.

Every maximal nonmatching core is complete outside an empty rectangle \(A\times B\) with \(a=|A|\), \(b=|B|\), \(a+b=k+1\). Indeed Hall's theorem supplies such a missing rectangle in every negative graph, and filling all edges outside it preserves the obstruction. Conversely adding even one edge inside this rectangle permits a perfect matching. Its embedded graph has \(L_u\) edges for \(u=\min(a,b)\). [Hall, *On Representatives of Subsets*, 1935](https://doi.org/10.1112/jlms/s1-10.37.26)

The only deficient left subset in the maximal core is \(A\). A proper subset of \(A\) fits among its \(a-1\) neighbors. A subset containing any other row touches every column. Thus a deficient subset of the embedded graph consists of \(A\) together with \(t\) dummy rows, for some \(0\le t\le n-k\). Any negative supergraph must retain a missing rectangle of area at least \((a+t)(b+n-k-t)\). The minimum is at an endpoint by concavity, and filling all edges outside that endpoint rectangle attains \(U_u\). Explicitly, extend the larger side of the core rectangle by all dummy indices. Keeping the zeros there never removes a dummy diagonal. Adding available edges one at a time attains every integer weight from \(L_u\) to \(U_u\).

If each interval meets \(W\), the visible comparable negative forces the embedded maximal negative to zero by monotonicity. This suffices for every negative core. If an interval misses \(W\), take a maximal negative core of that shape. Adjoining the entire up-set of its embedding to the ordinary matching positives changes no visible answer, and the wrong extension is monotone. This proves necessity for this embedding. Other reductions are possible when an interval is missed. The supervisor independently derived the sharp upper endpoint from the same Hall rectangles.

## The size lower bound

For a modulus take \(W=\{w:w\equiv n\bmod M\}\). In the exact test the interval condition becomes \(L_u+((n-L_u)\bmod M)\le U_u\). A convenient sufficient bound, \((n-k)(n-1)\ge M-1\), follows either from the intervals or by holding the core and dummy diagonal fixed and freely filling columns belonging to the dummy block. Leave all edges from dummy rows to core columns zero. Every extension remains negative on a negative core because all core columns must be matched from core rows. There are \((n-k)(n-1)\) free entries. Minimal positives already lie on the required residue.

A circuit for that one residue, restricted by constants and wires to the embedded cube, therefore computes ordinary \(\mathrm{MATCH}_k\) at the same size. The external circuit lower bound is \(2^{k^{1/3-o(1)}}\). Choosing \(k=\Theta_c(n)\) works in the fixed-fraction regime. In the near-quadratic regime one may take \(k=\lfloor(\log n)^{3+\epsilon}/2\rfloor\), which gives the stated superpolynomial size. For a distribution of monotone circuits with per-input success at least two thirds, acceptance probability is monotone too. Amplify the restricted circuit with \(O(k^2)\) independent copies and a monotone majority, then fix the coins by a union bound on its \(2^{k^2}\) inputs. The polynomial overhead preserves both conclusions. [Cavalar, Göös, Riazanov, Sofronova and Sokolov, Theorem 1, arXiv v2, November 2025](https://arxiv.org/html/2507.16105v2#S1) · [Published STOC 2026 paper](https://doi.org/10.1145/3798129.3800824)

**Stronger external bound.** Rao's spread-matching theorem, ECCC TR26-129 revision 5 of September 3, 2026, gives \(\exp(\Omega(\sqrt{k}))\) gates for perfect matching on two shores of size \(k\). Its gap lower bound in Corollary 2 already suffices. Substitution into the same reduction gives \(\exp(\Omega(\sqrt n))\) in the fixed-fraction regime. More generally, writing \(s=n^2-M\), taking \(k=\lfloor(s-n+1)/(n-1)\rfloor\) gives superpolynomial size whenever \(s/(n(\log n)^2)\to\infty\). We use revision 5 as an external preprint. The published STOC bound above is an independent basis for the weaker exponent. [Rao, Corollary 2](https://eccc.weizmann.ac.il/report/2026/129/revision/5/download/)

For \(M>n^2/2\) and \(k\ge3\), every \(L_u>n\). The only possible greater visible weight is \(n+M\). The exact test reduces to
\[
 k(k-2)\le M,\qquad h(n+1-h)\le n^2-n-M.
\]
Here the maximum lower endpoint is \(L_1=n+k(k-2)\) and the minimum upper endpoint is \(U_h\). On the five-by-five example these inequalities hold at \(k=3,M=12\) and fail at \(M=13\).

**A single shared NOT gate.** Take even \(n\) and \(M=3n^2/4\). Every residue has at most two possible weights and the zero-NOT lower bound above is \(2^{n^{1/3-o(1)}}\). On a residue with weights \(a<b\), take the single inverted wire \(z=\neg[|X|\ge b]\). For every input position \(i\),
\[
      \neg x_i=\big(z\wedge[|X_{\setminus i}|\ge a]\big)
                  \ \vee\ [|X_{\setminus i}|\ge b]
\]
on both promised layers. All \(n^2\) uses share \(z\). With both polarities of every input available, the ordinary polynomial-size bipartite matching circuit can propagate both polarities of every gate using AND and OR. A single-layer residue needs zero inversions. Thus the minimum worst-residue NOT allowance for polynomial-size circuits on this particular decision is exactly one for this sequence, in the asymptotic sense that allowance zero requires superpolynomial size. The prior promise inverter gives the upper, and the new partial-domain lower applies to the scalar output itself. [Shared inversion on unions of Hamming layers](the-price-of-a-public-count-for-shared-negations-on-clique-permissions.md)

## A polynomial upper near the exact count

Assume \(M>n^2/2\), so a residue has at most two possible weights. At a single known weight \(a\), the threshold “at least \(a\)” on all inputs other than \(x_i\) equals \(1-x_i\). Thresholds use polynomial-size AND/OR circuits. A deterministic polynomial-time bipartite matching algorithm supplies a polynomial-size Boolean circuit. Propagating each gate together with its complement computes the low-layer answer \(S_a\) using only monotone gates on the original inputs. All subsequent uses may share these gates.

For two possible weights \(a,b=a+M\), set \(d\) to the largest integer \(j\le\lfloor(n+1)/2\rfloor\) such that \(j(n+1-j)\le n^2-b\), or zero when no positive \(j\) qualifies. Define \(H_d\) to assert that every subset of size \(1\) through \(d\) on either shore has at least as many distinct neighbors as its size. This is monotone and true on every positive input. Every negative input at weight \(b\) has a missing Hall rectangle of area at most \(n^2-b\). Its smaller side has size \(j\le d\) and violates one of these tests. Hence the monotone circuit
\[
                  H_d\ \wedge\ \big(S_a\ \vee\ [\,|X|\ge b\,]\big)
\]
is correct on both layers. For each tested subset, OR its incident bits at each opposite vertex and apply a monotone threshold to these neighborhood bits. This yields size \(n^{O(1+d)}\), with \(d\le 2(n^2-M)/n\). When \(a<n\) the low layer is identically negative and the exact circuit for weight \(b\) can instead be gated by \([|X|\ge b]\). Moduli above \(n^2\) have at most one layer per residue. In particular the polynomial upper covers every fixed linear deficit from \(n^2\), including pairs of layers with both answers possible.

## Verification and remaining scope

The independent checker enumerates all matching decisions through side four by permutations and propagates the sets of attainable comparable weights over the Boolean cube. It compared the interval criterion on 527,428 choices of visible layer sets and embedded core sizes, including empty sets and single layers. The dense upper passed 155,790 comparisons, allowing either possible value of the low-layer circuit away from its promise. Direct edge-by-edge completion at sides \(2\to4,\ 3\to5,\ 3\to6\) also verified the actual witness or absence of every permutation at the selected lower or upper layer. [Exact checker](../experiments/check_monotone_matching_between_two_edge_count_layers.py)

The construction extends the model allowing arbitrary sharing of monotone gates and a public residue. Ordinary Boolean circuits already decide this language in polynomial time. A circuit-size proof of \(\mathrm{P}\ne\mathrm{NP}\) via this route still needs a language in NP and a lower bound for its unrestricted deciders. The complexity of all residual moduli between the stated polynomial and superpolynomial regimes remains open here. Catalogue family 040.
