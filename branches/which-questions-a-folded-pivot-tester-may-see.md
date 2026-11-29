# Which questions a folded pivot tester may see

In Håstad's three-query test, let \(R\) be the clause prover's ordered question, \(U\) the variable prover's ordered question, \(e\) the noise level and \(f\) the fresh signed truth table on \(U\). Write \(v\) for the classical value of the repeated game conditioned on clauses from distinct copies. Let \(J\) be an observation drawn using \((R,U,e)\) and randomness independent of the inner test. For **every single assignment of the shared right proof bits**, put
\[
 \chi(J)=\mathbb E\left|\mathbb E[B_R(g_1)B_R(g_2)\mid U,f,e,J]\right|.
\]
For the published \(F3S^\delta(u)\) noise schedule, \(0<\delta\le1/8\), and any finite alphabet of size \(L\), we prove
\[
 \chi(J)\le M_\delta+
       3\mathbb E_e (Lv/e)^{1/37},\qquad M_\delta\le 2\delta/3.       \tag{1}
\]
At \(Lv\le e_{\min}(\delta^2/64)^{36}\) we obtain \(\chi(J)<\delta\). Taking \(J\) constant and averaging out \(e\) independently verifies the signed-query estimate needed by the unequal-star and whole-word theorems. The same reduction controls the complete exterior word jointly with observations made before its inner queries. [Unequal-star theorem](unequal-pivot-stars-from-the-folded-three-query-test.md) · [Whole exterior word](the-whole-signed-exterior-word-in-a-pivot-star.md)

At fixed small \(\delta\), attaining a prescribed correlation above \(M_\delta\) costs \(\Omega(u)\) bits of conditional mutual information about the clause question on the repeated gap family. Revealing \(u\) bits suffices for a shared right proof. Allowing \(J\) to depend on \(f\) reduces that example to one bit. On an explicit legal three-round source, the optimizing unconstrained left test for a genuine shared proof has squared Fourier mass \(31/1024\) on **nonempty even sets**.

## Questions, addresses and the source estimate

Feige's source has three distinct variables in each clause and five occurrences per variable. Use more than \(u(u-1)\) disjoint equal copies and condition on drawing the \(u\) clauses from different copies. The retained probability is at least \(1/2\) by a union bound. The \(u\) designated variables remain independently uniform within their respective clauses conditional on \(R\). A clause prover can recover the whole scope \(W\) and the conjunction \(H\) from \(R\). The variable prover receives only the ordered names \(U\). Giving either prover its order also covers proof tables indexed by unordered sets. A strategy in this conditioned game extends to all original questions, and its retained winning mass is a lower bound on its unconditioned winning mass. Hence on a fixed-gap NO source \(v\le 2c_0^u\) for a constant \(c_0<1\) independent of the number of copies. [Håstad, *Some Optimal Inapproximability Results*, JACM 48 (2001), §3, Lemmas 3.1–3.2](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=18) · [Feige, Proposition 2.1.2](https://doi.org/10.1145/285055.285059)

The \(u\) selected variables have \(2^u\) possible assignments. The \(3u\) variables of \(W\) have \(2^{3u}\), of which \(7^u\) satisfy \(H\). On that satisfying set \(D_R\), represent a right truth table by its true set \(G\). Read the lesser full bit mask of \(G\) and \(D_R\setminus G\) at the common address with scope \(W\), reversing the sign for the second mask. This defines \(B_R(-g)=-B_R(g)\) using one raw table across all conjunctions sharing an address. Its Fourier coefficients use characters indexed by subsets \(\beta\subseteq D_R\). The squared coefficients sum to one and vanish at even sizes. A draw of \(\beta\) from these squares is determined by \(R\) and private randomness. [Literal-address audit](independent-soundness-audit-of-the-balanced-pivot-reduction.md)

The original theorem supplies the noise channel and one estimate on the projection \(\pi_U y=y|_U\). For fixed \(R,\beta\) let \(s_x=|\{y\in\beta:\pi_Uy=x\}|\) and \(A=\sum_x\min(1,es_x)\). For \(e|\beta|\ge1\), the disjoint-clause estimate gives \(\mathbb E_{U\mid R}(1/A)\le(e|\beta|)^{-c}\) with \(c=1/35\). We derive the remaining tester bounds below without applying a folded-left soundness theorem to an unfolded function. [Håstad, Lemma 6.9](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=40)

## The channel at a fixed right Fourier set

Let \(T_{U,J,e}(f)\) be the sign of the inner expectation defining \(\chi(J)\), with a fixed tie convention. The signed \(f\) is uniform on all truth tables at the indicated names even after fixing \(U,R,e,J\). On the entries \(y\) with \(f(\pi_Uy)=+1\), the test forces \(g_2(y)=-g_1(y)\). On the other entries it independently flips \(g_1(y)\) with probability \(e\). The right functions have uniform \(g_1\). In the expansion of their product, every pair of different Fourier sets has a coordinate of \(g_1\) with mean zero. The diagonal with index \(\beta\) gives the function
\[
 K_\beta(f)=\prod_{x:s_x>0}
 \begin{cases}
 (-1)^{s_x},& f(x)=+1,\\
 (1-2e)^{s_x},& f(x)=-1.
 \end{cases}
\]
Thus \(\chi(J)\) is the expectation over \((e,R,U,J,\beta)\) of \(\langle T,K_\beta\rangle\), taking the right spectral draw independently of the mark conditional on \(R\). The left Fourier coordinates of \(K_\beta\) lie on subsets of \(\pi_U\beta\). Its constant coefficient is the product of the averages of the two displayed factors. Its absolute value is at most \(\min(1/2,e|\beta|)\) because at least one fiber has odd size. These computations agree with the primary fixed-question expansion. [Håstad, (41)–(44)](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=41)

Independence of the entries of \(f\) gives
\[
 \|K_\beta\|_2^2=\prod_x \frac{1+(1-2e)^{2s_x}}2,\qquad
 \|K_\beta\|_2\le\exp(-A/5).
\]
Indeed \((1-2e)^{2s}\le \exp(-4es)\), and \(1-\exp(-4z)\ge(1-\exp(-4))\min(1,z)\ge(4/5)\min(1,z)\). Taking the square root and using \(\log(1-y)\le-y\) proves the bound. Since \(z\exp(-z/5)\le 5/\exp(1)<2\), the source estimate yields
\[
 \mathbb E_{U\mid R}\|K_\beta\|_2\le 2(e|\beta|)^{-c}
 \quad(e|\beta|\ge1).                                                   \tag{2}
\]

Write \(t=\lceil1/\delta\rceil,\ e_i=\delta\theta^{i-1}\), \(\theta=\delta^{1+2/c}2^{-1/c}\). The verifier chooses \(i\) uniformly and independently of the outer questions. At fixed \(R,\beta\), the half-open intervals \([\delta/e_i,(2\delta^{-2})^{1/c}/e_i)\) are consecutive and disjoint. There is at most one middle level, costing \(1/2\) for the constant coefficient. The low levels with \(e_i|\beta|<\delta\) cost at most \(\delta/(1-\theta)\) in sum. The high levels cost at most \(\delta^2/(1-\theta^c)\) by (2), summing from their smallest \(e_i\) towards larger noise. Multiplication by any constant Fourier coefficient of \(T\), even one depending on \(U,J,e\), preserves this absolute estimate. Hence
\[
 M_\delta=\frac{1/2+\delta/(1-\theta)+\delta^2/(1-\theta^c)}{t}
 \le 2\delta/3,
\]
since \(\theta\le\theta^c\le1/128\). [Håstad, \(F3S^\delta(u)\) and Lemma 6.13](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=43)

## A decoder using just the two private questions

Fix \(e\) and a real cutoff \(S\ge1/e\). On \(|\beta|\ge S\) the absolute nonempty Fourier inner product is at most \(\|K_\beta\|_2\), since \(\|T\|_2=1\). Averaging first over \(U,J\) at each \(R,\beta\) bounds its contribution by \(2(eS)^{-c}\). For the remaining sets define
\[
 \Phi(R,U,J,e)=\sum_{|\beta|<S}\widehat B_R(\beta)^2
     \sum_{\varnothing\ne\alpha\subseteq\pi_U\beta}\widehat T_{U,J,e}(\alpha)^2
 \quad\text{and}\quad P_e=\mathbb E[\Phi\mid e].
\]
The absolute low nonempty contribution is at most \(\sqrt{P_e}\). This follows by Cauchy–Schwarz over both Fourier indices and the questions, using \(\sum_\alpha\widehat K_\beta(\alpha)^2\le1\). At each individual tuple it is bounded by \(\sqrt{\Phi}\le1\).

Both provers preagree on this \(e\), on the labeling of the \(L\) marks, and on the tester tables. The variable prover draws a uniform mark label \(j'\) without seeing \(R\). Given \(U,j',e\), it draws a nonempty \(\alpha\) with probability \(\widehat T(\alpha)^2\) and returns a uniform \(x\in\alpha\). The leftover constant mass returns a fixed assignment on \(U\). The clause prover uses only \(R\), sampling \(\beta\) from \(\widehat B_R^2\) and a uniform \(y\in\beta\). Every such \(y\) satisfies \(H\). For every nonempty \(\alpha\subseteq\pi_U\beta\), each \(x\) has at least one matching \(y\) so the consistency probability is at least \(1/|\beta|\). In the success calculation only, draw an independent virtual true mark from its law given \(R,U,e\). The guessed label agrees with it with probability \(1/L\). These local strategies therefore win with probability at least \(P_e/(LS)\). Neither prover receives \(f\), the other's question, or the virtual mark. The left tester can have arbitrary even Fourier mass. The Fourier distributions serve as existence proofs of strategies in a game with unrestricted local computation.

The two estimates give \(2(eS)^{-c}+\sqrt{LSv}\) for the fixed-level nonempty contribution. When \(Lv\le e\), set \(S=e^{-1}(e/(Lv))^{1/(1+2c)}\). When \(Lv>e\), the nonempty inner product is already at most one. This proves (1), with the zero-value case following by a limit. Instead choosing \(S=(64\delta^{-2})^{1/c}/e\) under the displayed threshold in the introduction bounds the two terms by \(\delta^2/32\) and \(\delta/8\). Adding \(M_\delta\) proves the stated strict bound. This verifies the role of the nonempty terms of Lemma 6.11 after removing the original left folding assumption. [Håstad, Lemma 6.11 and its two-prover strategy](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=42)

## Information about the clause question

The alphabet bound permits \(L=2^{\gamma u}\) for any fixed \(\gamma<-\log_2 c_0\) and sufficiently large \(u\). An intrinsic bound also holds with arbitrary countable marks. Measure \(I=I(J;R\mid U,e)\) in nats. Compare the actual joint distribution \(P\) with the distribution \(Q\) that keeps \((U,R,e)\) and redraws \(J\) from its law given only \(U,e\). Then \(D(P\Vert Q)=I\). Under \(Q\), the variable prover can actually sample this mark locally. Replacing the uniform guess in the decoder by that sample gives \(\mathbb E_Q\Phi\le Sv\) for a common cutoff \(S\ge1/e_{\min}\).

Let \(A_\ell=\{dP/dQ>\exp(\ell)\}\) with \(\ell>1\). If \(p=P(A_\ell)\), then \(Q(A_\ell)\le p\exp(-\ell)\). Binary data processing gives \(I\ge p\ell+(1-p)\log(1-p)\ge p(\ell-1)\). On the complement, the low nonempty contribution has absolute expectation at most \(\sqrt{\exp(\ell)Sv}\) by Cauchy–Schwarz and the change of measure. On \(A_\ell\) it costs at most \(p\). Consequently
\[
 \chi(J)\le M_\delta+2(e_{\min}S)^{-c}
              +\sqrt{\exp(\ell)Sv}+\frac{I}{\ell-1}.                  \tag{3}
\]
For \(v\to0\) take \(\omega=\sqrt{\log(1/v)}\), \(S=\exp(\omega)/e_{\min}\), and \(\ell=\log(e_{\min}/v)-3\omega\). The two error terms preceding the information term are at most \(2\exp(-c\omega)+\exp(-\omega)\). Thus \(\chi(J)\ge M_\delta+\eta\) for fixed \(\eta>0\) requires at least \((\eta-o(1))\log(1/v)\) nats, hence \(\Omega(u)\) on the NO family.

For the converse set every raw shared right bit to \(+1\). The canonical smaller full mask always omits the largest satisfying label \(y^*(R)\). The folded right answer is therefore a dictator on that label, up to the convention for truth signs. This is a single legal raw word for the whole source. The prequery mark \(x^*=\pi_U y^*(R)\) takes \(u\) bits. Conditional on \(f(x^*)=+1\), the product equals \(-1\). At the other sign its expectation is \(1-2e\). Thus \(\chi(J)=1-\mathbb E e\), on both promises. The same value follows if the mark reports the **one bit** \(f(x^*)\) after seeing \(f\). The linear information requirement applies to observations preceding the fresh test. For fixed \(\delta\) and a fixed target correlation in \((M_\delta,1-\mathbb E e]\), these upper and lower bounds give order \(u\) among prequery disclosures on the growing repeated gap games. The polynomial reductions use fixed \(u\) for fixed accuracy.

## A maximizing even component that cannot be discarded

In each copy take three variables, with five proper clauses whose forbidden labels are \(7,7,6,5,4\) in binary order. With \(u=3\), condition on three different copies and on the variable prover receiving the least significant bit from each. The clause question still has \(5^3=125\) equally weighted choices. On the same constant raw proof the three projected dictator bits are independent with one probability \(3/5\). Their eight label multiplicities in order are \(8,12,12,18,12,18,18,27\). For \(\delta=1/8\) write \(\bar e=\mathbb E e>1/64\). The signed correlation after averaging over the clause question and noise is \(-\bar e-(1-\bar e)\mathbb E f(x^*)\).

Take \(f=+1\) on labels \(0,3,5,6\), of total multiplicity \(62\). Both \(f\) and \(-f\) have strictly negative correlation because \(\bar e>1/126\). The two constant truth tables have opposite signs of correlation. Hence the even part of the maximizing tester is nonconstant, even with the noise level hidden as in the original claim. In fact \((1-\bar e)^{-1}\bar e\) lies strictly between \(1/125\) and \(3/125\), using the geometric schedule. All truth-table means have odd numerator over 125, so there are no ties. The Walsh transform of the 256 actual maximizing signs gives squared mass \(31/1024\) on even nonempty sets. This legal finite source tests the folding claim. The small-\(v\) estimate uses repeated gap instances.

The same projected-set decoder permits a unit vector at each actual shared right address. Its weights are the squared norms of the vector Fourier coefficients. On the complete 15+15 print, a deterministic rounding produces an ordinary passing assignment from rational vectors at active mean equality cost at most $2/7$. [Shared-vector proof](shared-right-vectors-in-the-folded-pivot-test.md) · [Passing-word construction](rounding-shared-vectors-on-the-complete-pivot-print.md)

## Complete signed exterior words

Retain the original printer's multiplicities, deleting collisions and trimming surplus in whole simultaneous exterior-complement pairs. Let \(r\) be the original mass removed. The collision and balancing argument gives \(r\le4(3/4)^{2^u}\). At fixed \(U,R,f,e,J\), simultaneously negating \(g_1,g_2\) preserves their probability and folded names and reverses both literal signs. Copy the same mark on both partners. For coincident printed rows keep the selected number of underlying partner pairs, with their own test records, before discarding duplicates' identities. Each retained pair of printed row types can be lifted this way since the raw complement bijection pairs their entire multisets. Abstract random marks can equivalently be drawn on the retained test record. Exact additional printed labels use a finite rational, enumerable mark channel at the fixed parameters. [Proper-row construction](unequal-pivot-stars-from-the-folded-three-query-test.md)

For a coherent right assignment, the total absolute mass of the signed measure that records the two-answer product on \((U,f,e,J)\) is at most \(\chi(J)\). Removing \(r\) mass increases its norm by at most \(r\). Merging observations into signed old pivot names can only decrease it. The renormalized bound is \((\chi(J)+r)/(1-r)\), uniformly over coherent assignments, retaining the mark and noise level. On an arbitrary clone word choose a uniform copy independently per old name and use it coherently everywhere. Each surviving row has different names at its two positions, so its independent slot expectations equal this coherent average. Convexity gives the same absolute bound for the clone word whenever the bound on \(\chi(J)\) is uniform over the raw words.

Conditional on the old pivot, its sign and the observed row mark, reversal gives two fair signed bits with correlation \(C\). Their four-atom law has TV distance \(|C|/2\) from uniform. At each old pivot sample \(a\) positive and \(b\) negative rows independently with replacement and use independent clone indices. Conditional also on their marks the \(a+b\) pairs are independent. The two signs have equal weight in the retained single-row law. Coupling each pair to two independent fair bits therefore costs at most \(\max(a,b)(\sup_B\chi(J)+r)/(1-r)\) averaged over the old pivots. Conditioning the \(2(a+b)\) indices to be distinct costs at most \(\binom{2(a+b)}2/K\); the index event has constant probability across all marks and pivots. The integer repetitions weight the old pivots by a normalized density at most \(1+\tau\). The printed joint law of the old pivot, vector of marks (optionally including noise), and exterior word consequently differs from its **actual observed marginal times independent fair bits** by at most
\[
 (1+\tau)\max(a,b)\frac{\sup_B\chi(J)+r}{1-r}
          +\binom{2(a+b)}2/K.
\]
On a satisfiable source the usual coherent honest word still has an entire sign group with opposite right answers at each star. Thus every fixed split keeps the sharp binomial threshold and complete-word guarantee. The accuracy is averaged over the displayed observations. A fresh printed pivot can identify a full sampled word. No quantum witness constructor follows from this audit.

The independent checker reconstructs common addresses, sums the literal flip masks, plays the decoded game with separate local answer tables, and enumerates the marked draws on unequal clone banks. It also computes the optimizing tester across all ordered choices of one site per copy. [Exact checker](../experiments/check_visible_questions_in_the_folded_pivot_test.py)
