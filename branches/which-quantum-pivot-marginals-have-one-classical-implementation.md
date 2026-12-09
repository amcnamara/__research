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
