# Shared right vectors in the folded pivot test

Håstad's signed pair test permits a single unit vector at each right proof address. On the repeated gap instances, every such assignment obeys the same conditional correlation bound as a shared binary word. This includes two sequential binary projective measurements on a fixed state. Nevertheless, on five proper clauses a signed score of the original conditional products exceeds the optimum over shared binary words by more than \(1/25\). This score averages over both right queries and the complete noise schedule. The clause questions share physical addresses. [Scalar theorem](which-questions-a-folded-pivot-tester-may-see.md) · [Finite control](../experiments/check_folded_right_vector_correlations.py)

## The clause prover's spectral sample

Use the independent-copy version of Håstad's repeated clause-variable game, of classical value \(v\). The clause question \(R\) determines the scope \(W\), conjunction \(H\), and its satisfying domain \(D_R\). The other prover receives the variable question \(U\). Let \(V_{W,m}\) be an arbitrary unit vector in a real Hilbert space at each actual canonical raw address \(m\). A complex space with the real part of its inner product gives the same model. Given a right query with true set \(G\subset D_R\), use the vector at \(\min(G,D_R\setminus G)\), with the usual minus sign when the complement supplies that address. Denote the resulting odd vector function by \(B_R(g)\). This rule identifies every occurrence of one physical address, including across different conjunctions. [Literal folding convention](independent-soundness-audit-of-the-balanced-pivot-reduction.md) · [Håstad, JACM 48 (2001), §§3 and 6](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=37)

**Theorem 1.** Let \(J\) be any classical mark drawn from \((R,U,e)\) before the fresh inner queries, with at most \(L\) values. For the original noise schedule with \(0<\delta\le1/8\), write
\[
 \chi=\mathbb E\left|\mathbb E[\langle B_R(g_1),B_R(g_2)\rangle\mid U,f,e,J]\right|.
\]
Then \(\chi\le M_\delta+3\mathbb E_e(Lv/e)^{1/37}\), with \(M_\delta\le2\delta/3\). The conditional mutual information bound for countable marks and the bounds for a separately supplied left quantum message also hold with the same constants.

**Proof.** The coefficients \(\widehat B_R(\beta)\) are vectors. Orthogonality gives
\[
 w_{R,\beta}=\|\widehat B_R(\beta)\|^2,\qquad
 \sum_\beta w_{R,\beta}=1,\qquad w_{R,\beta}=0\quad (|\beta|\text{ even}).
\]
These are norms of averages of vectors. For a fixed \((R,U,e,f)\), expand the inner product in the two Fourier indices. Averaging over the uniform \(g_1\) cancels the cross terms. For \(s_x=|\{y\in\beta:y|_U=x\}|\), the conditional product is exactly \(\sum_\beta w_{R,\beta}K_\beta(f)\), with
\[
 K_\beta(f)=\prod_{x:s_x>0}
 \begin{cases}(-1)^{s_x},& f(x)=+1,\\ (1-2e)^{s_x},& f(x)=-1.\end{cases}
\]
In particular the clause prover can draw \(\beta\) given \(R\) alone, followed by a uniform label in \(\beta\). This law is independent of \(U,f,e,J\) given \(R\). Its independence of \(e\) permits the noise-schedule average of the constant coefficient. Its independence of \(U\) permits the disjoint-clause projection estimate. For a cutoff \(S\ge1/e\), large sets give nonconstant contribution at most \(2(eS)^{-1/35}\). On small sets put \(T(f)=\operatorname{sgn}\mathbb E[\langle B_R(g_1),B_R(g_2)\rangle\mid U,f,e,J]\). The low contribution is at most the square root of
\[
 P_e=\mathbb E\!\sum_{|\beta|<S}w_{R,\beta}
             \sum_{\varnothing\ne\alpha\subseteq\pi_U\beta}\widehat T(\alpha)^2 .
\]
The inner coefficients use the tester at \(U,e,J\). The variable prover guesses one of the \(L\) marks, draws from the tester's squared coefficients, and returns a uniform label of its draw when nonempty. The two private strategies agree with probability at least \(P_e/(LS)\). Thus \(P_e\le LSv\). Combining the bounds with the scalar choice of \(S\) proves the displayed inequality. The scalar change of measure for a countable mark uses only these probabilities. For a separate quantum message, the reference-state decoder uses the positive effects \(\widehat A_\alpha^2\) at the left and exactly \(w_{R,\beta}\) at the right. All its operator inequalities and information estimates therefore apply. [Scalar estimates and decoder](which-questions-a-folded-pivot-tester-may-see.md#the-channel-at-a-fixed-right-fourier-set) · [Left quantum message](quantum-clause-information-before-a-folded-pivot-query.md)

Equivalently, at each *fixed* \(R\), the averaged profile of products is simulated exactly by drawing the scalar character \(\chi_\beta\) with probability \(w_{R,\beta}\). This is enough to play the classical clause-variable game. It raises a separate compatibility question when two such distributions refer to some of the same raw names.

## A separating score on five clauses

Take five proper clauses on the same three variables. Their forbidden assignments in binary indexing are \(0,1,2,3,4\), respectively. Each variable occurs exactly five times. This finite source is satisfiable. Use one outer round and fix the left table \(f(0)=+1,\ f(1)=-1\). Average four signed conditional right products with equal weights.

| Forbidden assignment | Selected coordinate, zero-based from the low bit | Score sign | Translation at zero noise |
| --- | --- | --- | --- |
| 0 | 0 | \(-1\) | 84 |
| 0 | 1 | \(+1\) | 50 |
| 1 | 0 | \(+1\) | 85 |
| 2 | 1 | \(+1\) | 51 |

All four cells have the same positive probability. An observable of the full experiment can return zero outside them and use the indicated sign times the product inside. Its expectation is the displayed conditional score divided by 15, since there are fifteen equally likely outer pairs and four equally likely left tables. A three-valued mark determined by \((R,U)\) suffices. There is no selection on the two random right queries.

At zero noise, the test flips every satisfying label with selected bit zero. The top label is 7 and stays unflipped. Canonical masks live on the seven lower coordinates, with the forbidden coordinate also absent. The four moves in the table are XOR translations on these faces. Their common signed graph has sixteen isomorphic seven-vertex components, each with eight edges, and sixteen unused masks. To see the copies, take the eight-element translation group generated by \(1,50,84\). Its projection to the three lowest bits is bijective, and a shift with those three bits zero preserves all four faces. In the group itself, 103 is isolated. The other seven vertices have endpoints \(50,84\) and three intermediate vertices \(0,1,102\), each joined to both endpoints. The two extra edges join \(0\) to its leaves \(51,85\). The products of the two edge signs through the respective intermediate vertices are \(-1,+1,-1\). The checker constructs these edges directly from the literal flips.

For endpoint unit vectors with inner product \(c\), the optimal sum on a component is
\[
                    2+2\sqrt{2-2c}+\sqrt{2+2c}.
\]
Each intermediate vector aligns with its signed endpoint sum and both leaves can match. Scalar signs allow \(c=\pm1\) and attain 6. All unit vectors allow \(c=-3/5\) and attain \(2+2\sqrt5\), by Cauchy–Schwarz. Dividing by eight gives the exact zero-noise optima \(3/4\) and \((1+\sqrt5)/4\). For rational planar directions use \((1,0),(-3/5,4/5)\) at the endpoints. With the incident edge sign at the first endpoint included, use \((5,12)/13\) for like signs and \((12,-5)/13\) for opposite signs. The score is \(21/26\).

The four cells have \(4,4,3,3\) optional flip sites. Coupling a noisy query to the same noiseless one moves any score in \([-1,1]\) by at most \(7e\) in the four-cell average. With \(\delta=1/32\) the thirty-two levels have mean \(\bar e<1/1000\). Thus the same rational vector assignment exceeds every scalar assignment, including any mixture, by at least \(3/52-14\bar e>1/25\). The zero-noise value is used only to prove the bound for the original positive noise levels. This separates the achievable marked product profiles and disproves simultaneous scalar simulation across these conjunctions. Theorem 1 concerns a different regime in which the repeated game has small \(v\).

For an observer initially entangled with the right register, the squared operator Fourier coefficients form a measurement on that register. Its induced states on the observer replace the scalar weights. On a guarded NP-hard image one entangled pair of row registers already crosses the ordinary cutoff on occurrence records. [Spectator bound](prior-entanglement-in-the-folded-right-pair-test.md) · [Complete-star construction](one-entangled-row-pair-passes-the-folded-pivot-cutoff.md)

## Projective readout and a one-bit change of state

Give each raw address a fixed Hermitian involution \(A_m\), with the folded sign applied to the observable. Make two successive projective measurements with the Lüders update, always starting the pair in the same state \(\rho\). Its product expectation at two addresses equals \(\operatorname{Tr}\rho(A_iA_j+A_jA_i)/2\). This follows by expanding the two signed projectors of the first measurement. The resulting Gram vectors are \(A_i\sqrt\rho\) in the real Hilbert space of Hilbert–Schmidt operators. They have unit norm. A planar direction \((x,z)\) is implemented by \(xX+zZ\), so the rational separation above already works on a single qubit. [Fritz, New Journal of Physics 12 (2010), corrected version, equation (3)](https://arxiv.org/pdf/1005.3421#page=4)

One context bit can change the right state enough to give a constant bias even on the repeated NO instances. For every ternary scope, at most five distinct local assignments are forbidden among all signed clauses on that scope. The at least three remaining cube vertices include two, \(y_0,y_1\), at Hamming distance at least two. Fix these choices by the scope alone. With one clause per distinct source copy, the names in \(W\) specify the contributing scopes. Concatenating their first or second choices gives two labels satisfying every eligible conjunction on \(W\). Evaluating a raw mask at the chosen label defines two genuine global scalar right words, with correct folding even when several conjunctions share the same name.

Let \(x_j\) be the projection of the \(j\)-th label to \(U\). Independently uniform designated sites in the \(u\) scopes give \(\Pr(x_0=x_1)\le3^{-u}\). After seeing \(R,U,f\), select word zero if \(f(x_0)=+1\), and word one otherwise. No right-query realization enters this selection. If the projections differ, the chosen entry is \(+1\) with probability \(3/4\), and otherwise with probability \(1/2\). The two conditional product means there are \(-1\) for \(+1\) and \(1-2e\) for \(-1\). Hence the negative of the unconditional product mean is at least
\[
              \bar e+\tfrac12(1-\bar e)(1-3^{-u}).
\]
Each address has one fixed diagonal observable whose two entries are the answers of the two words. One bit selects the initial basis state. Here the state selection uses the fresh table, whereas the vectors in Theorem 1 are fixed before the inner experiment.

## Reproduction

    python3 -B experiments/check_folded_right_vector_correlations.py

The exact checker builds the canonical masks, solves all sixteen signed components, tests 5,120 full-mask autocorrelations and reconstructs 480 conditional products from the clause-side spectral laws. It reruns the separate two-prover decoder on those weights, checks 75 sequential projective laws, all 218 nonempty scope sign sets of size at most five, and 7,068 contextual choices on complete fresh left tables. [Executable checks](../experiments/check_folded_right_vector_correlations.py)
