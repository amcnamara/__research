# When the effective eigenvalue labels of quantum SAT sources can be used together

On a signed SAT layout with at most one shared observer per pair of sources, each individual pivot law is a classical mixture of independent binary outputs. The spectral mixture uses the eigenvalues of its effective measurement at each observer. **Those eigenvalue labels can fail to reproduce even two observed pivot marginals simultaneously.** The four-qubit example below keeps both source states independent and all three observed bits fair. A different classical protocol on exactly the same two sources reproduces the entire output law.

The verified starting point is the whole-star measurement reduction at `be55a502`, including its sufficient commutation condition for using the spectral labels together. The covariance decomposition of Beigi and Renou concerns second moments. The question here concerns the full distributions seen at each pivot and the nonlinear minimum over its two banks. [Parent proof and earlier tensor controls](independent-entangled-pivot-sources-at-the-registered-sat-degree.md) · [Beigi and Renou, Theorem 3](https://arxiv.org/abs/2103.14840)

## Keeping a specified classical message at each incidence

Let source \(p\) independently sample the vector of spectral labels of the effective effects on its state. It sends observer \(v\) only its own label \(J_{vp}\). The components within this vector can be correlated. At \(v\), labels from different sources are independent. Suppose the response to a tuple \(j\) is a bit with probability \(f_v(j)\). For prescribed conditional means \(b_{vp}(i)\), the exact test at this observer is the finite system
\[
 0\le f_v(j)\le1,\qquad
 \sum_{j_{-p}}\left(\prod_{q\ne p}\pi_{vq}(j_q)\right)
 f_v(i,j_{-p})=b_{vp}(i).
\]
Here \(\pi_{vq}\) is the corresponding one-site label marginal, and each product is over the other incident sources. Equivalently, for every real choice of functions \(u_p\) on the labels,
\[
 \sum_p \mathbb E[b_{vp}(J_{vp})u_p(J_{vp})]
 \ \le\ \mathbb E\big[(\textstyle\sum_p u_p(J_{vp}))_+\big].
\]
Indeed the left vector of weighted conditional means must belong to the linear image of the box of responses. Its support function is the expected positive part on the right, obtained by optimizing each response independently. Zero-probability labels can be discarded.

For all observed star laws with this specified message interface, let the \(b_{vp}\) vary. At each star require that its supplied joint label distribution, followed by independent binary draws with probabilities \(b_{vp}(J_{vp})\), gives all the desired observed atoms. These equations and the local box systems are necessary and sufficient together. Conditional on the focal source vector, all other sources reaching different members of its star are distinct. This proves necessity by averaging the local responses and sufficiency by using each \(f_v\) with its own private uniform coin. The parent's commutation hypothesis supplies a feasible assignment with \(b_{vp}(i)\) equal to the measured eigenvalue for every incidence. Other classical message alphabets give a different feasibility problem.

If independent classical sources may send arbitrary messages, one can apply Rosset, Gisin and Wolfe's finite-cardinality argument directly to the observed moments. Let \(\mathcal A\) contain each distinct nonempty subset of a measured star once. For source \(q\), put \(B_q=1+|\{A\in\mathcal A:A\cap S_q\ne\varnothing\}|\). There is a classical realization of all these laws precisely when there are independent discrete labels \(z_q\) with probabilities \(w_q\) on at most \(B_q\) points and response tables \(0\le f_v\le1\) satisfying
\[
 \mathbb E\prod_{v\in A}X_v
 = \sum_{z}\prod_{q:\,A\cap S_q\ne\varnothing}w_q(z_q)
       \prod_{v\in A} f_v((z_q)_{q\ni v})\qquad (A\in\mathcal A).
\]
The sum indexes only the sources appearing on the right. Binary moments determine every star probability by inclusion-exclusion. Holding one source fixed and varying its value changes only the moments indexed by sets meeting that source. Applying the cited convex-hull reduction there uses at most \(B_q\) values, and each successive source reduction preserves all the moments. Sufficiency follows by sampling the tables. For a linear layout this gives \(B_q=2^{|S_q|}+\sum_{p\ne q:\,S_p\cap S_q\ne\varnothing}(2^{|S_p|-1}-1)\), since the shared singleton has already been counted. At fixed maximum arity and degree the bound is independent of the number of pivots. This finite polynomial feasibility test permits richer messages than the prescribed spectral labels. [Rosset, Gisin and Wolfe, Propositions 1–2](https://arxiv.org/abs/1709.00707)

## A sharp obstruction on singular input states

Supply one pure \(|0\rangle\) qubit to an observer from each of \(d\) independent sources. Let the local outcome-one effect be the rank-one projector of a unit vector \(\phi\). Write \(m=|\langle0^d|\phi\rangle|^2>0\) and \(s_i=|\langle e_i|\phi\rangle|^2\), where \(e_i\) has its only one at \(i\). The effective effect on share \(i\) is rank one with nonzero eigenvalue \(m+s_i\). Its high label has probability \(p_i=m/(m+s_i)\). A response reproducing the specified conditional eigenvalues must be zero if any low label of positive probability occurs. On the all-high event its value must be
\[
                 t=\frac{m}{\prod_i p_i}=m\prod_i(1+s_i/m).
\]
Conversely, those two response values deliver every conditional mean whenever \(t\le1\). The maximum required value over all such rank-one effects is \(m(1+(1-m)/(dm))^d\). The squared single-excitation amplitudes sum to at most \(1-m\), and equality in the arithmetic-geometric mean bound is attained by spreading that mass equally over them. At mean \(1/2\) the maximum already equals \(9/8\) for two inputs and tends to \(e/2\) as their number grows. For two inputs the all-high event has probability \(4/9\), too small to contain the entire fair positive event. These singular inputs give a sharp conditional-label obstruction even though the actual observed outputs with product sources are easy to sample.

## Two observable marginals that exclude every response on the retained labels

Use two independent entangled pairs, each in \(\sqrt{7/8}|00\rangle+\sqrt{1/8}|11\rangle\). Give one end of each to a common observer and the other to its own leaf. Each leaf measures \(X\). At the common observer take the projector on
\[
             \phi=(a,b,b,0),\qquad a=5/\sqrt{42},\quad b=\sqrt{17/84}.
\]
The checker applies a matching phase \(i\) to the second leaf's state and measurement to test complex contractions. Each of the three output bits is fair. Writing \(t=7/8\), the common observer's effective matrix on either share is
\[
 A=t\begin{pmatrix}a^2&ab\\ab&b^2\end{pmatrix}
       +(1-t)\begin{pmatrix}b^2&0\\0&0\end{pmatrix}.
\]
It does not commute with the full-rank one-site marginal \(\operatorname{diag}(t,1-t)\). Write \(\ell<h\) for its eigenvalues and \(p\) for the high-label probability. Exact two-by-two determinants give \(0<\ell<1/140\), \(2/3<p<7/10\) and \((1-p)\ell+ph=1/2\). The joint table of each leaf's measured label and its source's central label is invertible. Equivalently, measuring \(X\) on the leaf steers the central qubit to states with opposite off-diagonal entries, and the high spectral projector also has a nonzero off-diagonal entry.

Allow arbitrary response tables at all three observers receiving only their own eigenvalue labels. Write \(f_i(j)\) for the central output mean conditional on source \(i\)'s central label \(j\), and let \(q=1-p\). Since the true leaf label and the required leaf output are both fair and binary, leaf postprocessing multiplies its centered bit by a factor \(\alpha_i\in[-1,1]\) in conditional expectation. The observed leaf–central covariance is nonzero, so \(\alpha_i\ne0\). The invertible joint table, central fairness and equality of that covariance force
\[
       f_i(j)-1/2=(\lambda_j-1/2)/\alpha_i.
\]
For example, fixing the fair mean leaves a single degree of freedom in the function of a binary label. Covariance with the leaf is a nonzero linear functional of that degree of freedom. Thus on its low label the central bit is within probability \(\ell\) of a prescribed bit, determined by the sign of \(\alpha_i\).

If the two prescribed bits agree, the opposite central outcome has probability at most \(p^2+2q\ell<49/100+1/210<1/2\). If they differ, the low/low event has probability \(q^2\), but at least one prescription must fail there, which would require \(q^2\le2q\ell\). This also contradicts the exact bounds. Even the two observed leaf–central distributions therefore exclude every independent-source protocol using only these local eigenlabels and private coins.

For comparison, let each source draw its actual leaf bit, return it to the leaf and send it to the common observer. The two leaf bits are independent and fair. Conditional on leaves \(x,y\in\{0,1\}\), return the central bit with probability \(\big(at+(2x+2y-2)b\sqrt{t(1-t)}\big)^2\). The checker contracts the full four-qubit operator for all eight atoms and obtains exactly this law. More generally, on a network with a single observer shared by sources and disjoint leaves everywhere else, each source can draw its entire leaf vector independently. The common observer evaluates its original effect on the tensor product of the corresponding normalized steered states. The Born rule proves equality of the full distribution, including mixed source states and general leaf measurements. A zero-mass leaf vector never needs a conditional state.

In a separate tracial control, use maximally entangled pairs, \(X\) at both leaves and the central effect \( [I+(Z\otimes I+I\otimes Z+X\otimes X)/4]/2\). Both effective central eigenbases measure \(Z\), so every retained leaf label is independent of the central label from the same source. The canonical spectral protocol reproduces both pair laws exactly. Its independent fair triple has total variation distance \(1/8\) from the real triple, whose three-spin correlation is \(1/4\). The leaf-conditional construction again reproduces all eight atoms. [Exact matrix and probability checks](../experiments/check_local_eigenvalue_labels_for_independent_sat_sources.py)

## The registered nonlinear price and two original signed inputs

The spectral calculation on each individual star suffices to bound the sum of bank losses. Let \(G_p\) be the multilinear extension of the minimum number of critical rows across the two signed banks. Its least Hessian eigenvalue is at least \(-L_{15}\) everywhere, where \(L_{15}=29.0344813481\ldots\) comes from the signed classical curvature proof. Write \(m_v\) for the one-site mean. If \(\lambda_{vp}\) is the effective eigenvalue at the \(p\)-incidence, then \(\mathbb E[\lambda_{vp}]=m_v\). In the weighted inner product \(\operatorname{Tr}\tau_v B^\dagger A\), each centered effective measurement is the projection of \(A_v-m_v I\) onto its single-factor subspace. Distinct factors have orthogonal centered subspaces because the incoming state at the site is a product. Thus \(\sum_p\operatorname{Var}(\lambda_{vp})\le m_v(1-m_v)\), including singular \(\tau_v\). The projection identity follows by expanding elementary tensors and requires no inverse of \(\tau_v\). Taylor's inequality on each star now bounds the mean loss below by \(\sum_p G_p(m)-\tfrac12 L_{15}\sum_v m_v(1-m_v)\). This uses linearity of expectation across stars. [Signed curvature theorem](pricing-colliding-pivot-seeds-in-the-signed-sat-banks.md#sharp-second-derivative-bounds-at-a-pivot) · [Parent's single-star Born identity](independent-entangled-pivot-sources-at-the-registered-sat-degree.md#reducing-the-measurements-in-one-star)

For fair bits, regular degree \(D\), sixty distinct sites per pivot and a linear incidence graph, the pure quantum lower per pivot is \(\mu-15L_{15}/(2D)\), where \(\mu\) is the independent-fair price. At registered \(D=3{,}571{,}320\) this lies strictly between \(2.81705929268\) and \(2.81705929269\). The first integer degree at which this bound exceeds \(45/16\) is 47,132. The argument holds for each orientation. In the combined model, conditioning on the independent pair-neighbor seeds allows the same charge on the residual conditional variances. On the registered geometry the other endpoint of the resulting affine bound is still \(2.81413886177\ldots\). These registered-degree estimates use the compiler geometry analytically.

The two original numbered files implement the parent's separate degree-two control on 120 pivots. From each recovered signed input the verifier identifies sixty disjoint star rosters. On each selected star, a four-qubit GHZ sign controls the parity of the two endpoints of one positive row and the two endpoints of one negative row. The remaining bits are independent and fair. The two signs have identical distributions on every set of up to three exterior sites. Each unselected star meets each four-site group at most once, so its complete marginal is independent fair. Enumerating the eight parity-constrained tuples and convolving the other fourteen rows in each bank gives expected costs per pivot \(2.8225472882\ldots\) and \(2.8116932456\ldots\). This reuses the parent's signed four-site construction and its two numbered layouts.

Using the same pseudorandom tape for the two sectors changes exactly sixty exterior bits. Tape 167 was selected to exhibit the difference in both orientations. The even-sector word and its complement lost **340 and 338**. The odd-sector word and its complement lost **333 and 326**. The strict cutoff is **337.5**. These counts were identical on the 68,400-clause bare and 90,000-clause decorated inputs. The independent scorer verified all 633,600 literal clauses across the eight complete words. The expected costs above come from the distributional calculation. [Original-file replay, digests and rational bounds](../experiments/check_the_two_quantum_parities_on_numbered_sat_stars.py)

## The operator loss bound when pivot sources overlap repeatedly

The same measured intersection allowance applies to independent entangled sources, including noncommuting successive effective measurements at a site. Let \(G\) be any real multilinear polynomial on a cube, and evaluate it on local effects \(T_v\) acting on distinct tensor factors. Products over different sites commute. If the scalar Hessian on a set \(J\) of coordinates is bounded below by \(-aI\) throughout the cube, take two tuples of local effects \(M_v,N_v\) that coincide off \(J\). Write \(\Delta_v=N_v-M_v\), \(T_v(t)=M_v+t\Delta_v\). Then in operator order,
\[
 G(N)\ \succeq\ G(M)+\sum_{v\in J}\partial_vG(M)\Delta_v
                  -\tfrac12 a\sum_{v\in J}\Delta_v^2.                 \tag{1}
\]
For fixed \(t\), the \(T_v(t)\) on distinct sites admit joint functional calculus. The matrix of operators \(H=(\partial_{vw}G(T(t)))_{v,w\in J}\) on the direct sum of copies of the tensor product satisfies \(H\succeq-aI\) by the scalar bound. Set \(V\psi=(\Delta_v\psi)_{v\in J}\). Multilinearity gives zero diagonal and ensures each entry \(\partial_{vw}G\) for \(v\ne w\) acts on neither site \(v\) nor site \(w\). The second derivative of the operator polynomial along the segment is exactly \(V^\dagger H V\), hence bounded below by \(-a V^\dagger V\). Integration with weight \(1-t\) proves (1). The same proof gives an upper bound from a scalar upper Hessian bound. It requires only cross-site commutation. The two local operators at one site can fail to commute. Scalar one-dimensional factors already test the best universal second-derivative constant.

Fix a common order on the independent sources. Conditional on any independent classical seeds \(U\), let \(M_v^j\) be the site's actual effect after taking the product-state partial expectation over its shares from sources beyond \(j\), extended by identities on those shares. The sequence starts at \(m_v I\) and ends at the site's POVM effect \(A_v\). It consists of positive contractions. Write \(\Delta_v^q=M_v^q-M_v^{q-1}\); it vanishes if source \(q\) does not reach \(v\). Under the local product marginal \(\tau_v\), nested partial expectations give
\[
 \sum_q {\rm Tr}\,\tau_v(\Delta_v^q)^2
   ={\rm Tr}\,\tau_v(A_v-m_v I)^2 \ \le\ m_v(1-m_v).
\]
Indeed successive differences are orthogonal for the state-weighted inner product. This follows by tracing the last new tensor factor in each cross term. The assertion is valid with singular marginals.

At a source-exposure step, apply (1) at each pivot with \(J=S_p\cap S_q\). The expectation of each linear term in the **full** source state vanishes. The derivative at \(M^{q-1}\) acts as identity on every share from \(q\). The one remaining increment containing that source has zero partial expectation on its own incoming share. The entire source is independent of preceding sources, even when its state is entangled across observers. At the initial endpoint the price is the split-source mean, with independent copies of all one-site quantum margins conditional on \(U\). At the final endpoint it is the actual Born mean, because the cost polynomial is square-free and the local measurements are on distinct sites.

Put \(k_{pq}=|S_p\cap S_q|\), \(a(k)=\min(L_b,\max(0,k-1))\) for \(b\) disjoint pairs in each bank. The absolute mixed derivatives are at most one and the full Hessian floor is \(-L_b I\). The sum of (1) over all steps and pivots proves
\[
 \mathbb E L_{\rm true}\ \ge\ \mathbb E L_{\rm split}
 -\tfrac12 \sum_{p,q}a(k_{pq})\!
          \sum_{v\in S_p\cap S_q}\mathbb E_U{\rm Tr}\,\tau_v(\Delta_v^q)^2 .
\]
A state depending on \(U\) would require conditional independence and the indicated conditional margins at each step. The stated model takes source states independent of \(U\). All observer gauges can be included in \(G_p\).

For pure fair sampling on a regular degree-\(D\) layout define \(C_v=\max_{q\ni v}\sum_{p\ni v,\ p\ne q}a(k_{pq})\) and let \(\bar C\) be its exterior-site mean. The preceding energy sum bounds the mean per pivot by \(\mu-b(L_b+\bar C)/(2D)\) from below. At \(b=15,D=3{,}571{,}320\) every layout with **\(\bar C\le2,171\)** still has mean strictly above \(45/16\). This recovers the signed classical collision allowance for arbitrary independent finite-dimensional quantum sources and binary POVMs. It supplies no classical representation of the full measured word. On a damaged layout with shared classical pair-neighbor seeds, the comparison still uses its actual split-source mean. [Classical exposure formula and exact numerical allowance](pricing-colliding-pivot-seeds-in-the-signed-sat-banks.md#exposing-all-pivot-seeds-prices-collisions-on-the-received-incidence-graph)

The exact operator check uses three four-site pivots intersecting in one, two or three sites, rational entangled source amplitudes, nontracial local states and singular unused shares. It contracts all sixteen sign choices at each pivot for all six source orders. In 864 signed exposure steps, 432 strictly decrease the corresponding cost, 576 have a nonzero same-site commutator, and 160 decrease the cost at a different pivot while such a commutator is nonzero. The calculation also checks all 42 square-norm energy identities and the integrated curvature formula. [Exact colliding-source contractions](../experiments/check_quantum_source_exposure_on_colliding_sat_stars.py)

## Repeated source intersections on an original signed fallback

From either numbered format of the earlier fallback, the reader recovers 120 pivots and 120 exterior sites of degree sixty. Pivots 121 and 123 share 59 exterior sites. One row from each bank of pivot 121 gives signed sites \((-118,117,11,-102)\), all present in both pivots. Let each pivot supply an independent four-qubit GHZ state to these four sites. Fix the phase of the first state positive and vary the phase \((-1)^s\) of the second. Other shares may have dimension one. At the four selected sites measure the signed binary observable
\[
                     O=(3X\otimes I+4Z\otimes X)/5.
\]
It squares to the identity. Exposing source 121 first gives the partial observable \(3X\otimes I/5\), which does not commute with the increment \(4Z\otimes X/5\). All unmarked outputs are independent fair bits. The four-site distribution in its signed coordinates is \(2^{-4}(1+(-1)^{\sum_i x_i}\eta_s)\), with \(\eta_s=(81+(-1)^s256)/625\). Only the all-\(X\otimes I\) and all-\(Z\otimes X\) strings survive in the four-spin expectation. Every proper nonempty subcollection has zero spin moment. Contraction against all sixteen four-site projectors independently verifies this law for both phases.

For each affected pivot, condition on the sixteen four-site words and convolve the remaining independent row indicators in its two banks. On the full signed print, 29 pivots have a nonzero four-site coefficient. Their sum is \(2073733114909189/2^{57}\). Thus the split mean is \(338.0544320\ldots\), and the two actual means are \(338.0621908\ldots\) and \(338.0504030\ldots\). The second source changes the full expected loss even though the effective one-source reductions at the selected sites cannot see its GHZ phase.

On common tape 10, chosen to test strict passage, the two sector draws differ at one exterior site. The positive-sector costs were **338 and 334** and the negative-sector costs were **346 and 340**, at cutoff **337.5**. The complete words gave the same scores on the 68,400 bare and 90,000 decorated clauses, with another 633,600 literal evaluations. Both expected costs on this degree-sixty layout exceed the cutoff. The previously verified fallback constructor also returns perfect words on these same inputs. [Two-source projection, whole signed expectation and complete-word checker](../experiments/check_two_overlapping_quantum_sources_on_the_signed_sat_fallback.py)
