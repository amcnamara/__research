# The largest parity sector of a planar cubic SAT network

Let a cubic positive one-in-three instance have \(m\) variable vertices and \(m\) clause vertices. Prepare independent normalized equality and exact-one tensors at the vertices. Each occurrence permits its own complex unitary basis on the variable half and its conjugate on the clause half, preserving their bilinear contraction. Measure the parity of the three bits at every vertex. Over **all** these bases and **all** specified \(2m\)-bit parity words, the largest probability is exactly \(\lambda^m\), where
\[
 \lambda=\max_{0\le z\le1/2}
     \frac{(1+(1-z^2)^{3/2})(1+2z-3z^3)}4
     =0.715819338977\ldots .
\]
One real rotation on every occurrence attains this bound on every input. The result is independent of the incidence geometry and applies in particular to the planar NP-complete source with the \(76m\)-vertex native completion. It uses the logical equality and exact-one tensors. On a connected feasible instance the native pair count is the logical count multiplied by the known factor \(2^m256^{m/3}\). The earlier exact obstruction counts how many local tensors fail to be matchgates. The quantity above is the optimal squared overlap with a normalized product of local matchgate signatures after dual unitary changes of basis. [Exact local obstruction](one-in-three-matchgate-gauges.md) · [Planar SAT source and native completion](planar-hardness-of-pinned-even-factors-on-cubic-permissions.md)

A definite-parity projection on a normalized tensor of parity expectation \(q\) has maximum squared norm \((1+|q|)/2\). Its normalized output attains that squared overlap. Matchgate signatures have definite parity. Conversely every three-bit signature of a single parity is a matchgate over \(\mathbb C\). Flip a supported word to the vacuum and normalize its coefficient to one. Its three pair coefficients specify a skew matrix. At this arity there are no higher even coefficients to check. Thus projecting each vertex onto its best parity realizes the optimum in the stated product class. [Cai and Gorenstein, *Matchgates Revisited*, Theory of Computing 10 (2014)](https://theoryofcomputing.org/articles/v010a007/)

## Reduce the whole optimization to one clause

Write \(E=(|000\rangle+|111\rangle)/\sqrt2\) and \(W=(|100\rangle+|010\rangle+|001\rangle)/\sqrt3\). The single-wire parity axis has diagonal \(z,-z\) and off-diagonal entry \(u=s e^{i\phi}\), with \(z^2+s^2=1\). Its dual on the other side is its transpose. Changing the sign of an axis only relabels the two parities at its two vertices, so take \(z\ge0\). Direct matrix elements give
\[
 |q_E|\le s_1s_2s_3,\qquad
 q_W=-z_1z_2z_3+\frac23\sum_i z_i s_j s_k\cos(\phi_j-\phi_k),
\]
where \(j,k\) are the other indices. The equality expectation itself is the real part of \(u_1u_2u_3\). At each variable, Hölder's inequality gives \(1+s_1s_2s_3\le\prod_i(1+s_i^3)^{1/3}\). Allocate one resulting factor to the clause at the other end of each incidence. The whole probability is at most a product over clauses of the local quantities
\[
 L=\frac{1+|q_W|}{4}\prod_{i=1}^3 (1+s_i^3)^{1/3}.
\]
All these inequalities become equalities with a common real axis of the optimal tilt. It remains to maximize the displayed three-site expression.

Put \(a_i=z_i s_js_k\), \(Z=z_1z_2z_3\). The positive sign has sharp upper bound \(P=2\sum a_i/3-Z\) by taking equal azimuths. For the negative sign an upper bound is \(N=Z+2\sum a_i/3-\min_i a_i\). Indeed the sum of the three unweighted cosines is at least \(-3/2\) by expanding the squared norm of the sum of three unit complex numbers, and each cosine is at least \(-1\).

An exact integer certificate below proves two strict bounds. The expression with \(N\) in place of \(|q_W|\) is below \(5/7\) everywhere. The expression with \(P\) is below \(5/7\) wherever \(\max z_i>1/2\). A uniform axis \((z,s)=(44/125,117/125)\) already gives \(5461096000437/7629394531250>5/7\). Thus every maximizer uses the positive branch with all \(z_i\le1/2\).

## Average the angles inside the remaining cube

Write \(z_i=\sin\theta_i,\ s_i=\cos\theta_i\), with \(0\le\theta_i\le\pi/6\). For equal azimuths,
\[
  P=\tfrac23\sin(\theta_1+\theta_2+\theta_3)
                  -\tfrac13\sin\theta_1\sin\theta_2\sin\theta_3.
\]
It is nonnegative here since \(s_i\ge z_i\). Holding the third angle fixed, replacing an equal pair \(u,u\) by \(u+d,u-d\) raises \(P\) by \(z_3\sin^2(d)/3\). The corresponding increase in \(\log(1+P)\) is at most \(d^2/6\).

For \(h(\theta)=\log(1+\cos^3\theta)/3\), write \(c=\cos\theta\). Differentiating gives \(-h''=c(3c^2+c^3-2)/(1+c^3)^2>1/6\) throughout the interval. For example use \(c\ge\sqrt3/2>6/7\), \(3c^2\ge9/4\), and denominator at most four. Consequently \(h(u+d)+h(u-d)<2h(u)-d^2/6\) whenever \(d\ne0\). Every unequal pair can be averaged to increase \(L\) strictly. Compactness therefore forces all three angles equal at the maximum.

On the diagonal \(P=2z-3z^3\). Its second derivative in \(\theta\) is \(z(27z^2-20)\le0\), so the logarithm of the objective is strictly concave in \(\theta\). Its derivative is positive at zero and negative at \(\pi/6\). This proves uniqueness of the optimal tilt and the stated formula. Rational bisection on the derivative encloses the maximizing \(z\) strictly between 0.355248553489 and 0.355248553490, and \(\lambda\) between 0.715819338977 and 0.715819338978.

## Replaying the integer bound

Parameterize each axis by \(t\in[0,1]\) with \(z=2t/(1+t^2)\) increasing and \(s=(1-t^2)/(1+t^2)\) decreasing. Subdivide the cube by bisecting a longest interval. Symmetry allows excluding boxes disjoint from \(t_1\le t_2\le t_3\). Use floor and ceiling at both endpoints to bound \(z,s\) in units of \(2^{-20}\). Upper-bound each positive product by its upper endpoints and each subtracted product by its lower endpoints. In particular a lower bound on \(\min_i a_i\) is the minimum of the three lower products. A box passes a branch with upper bound \(Q\) exactly when the integer comparison obtained from
\[
                 7^3(1+Q)^3\prod_i(1+s_{i,\mathrm{upper}}^3)<20^3
\]
succeeds. The positive branch is also settled if the entire box lies in \(z_i\le1/2\). The root is the full cube and both closed children cover their parent. At scale \(2^{20}\) this checked 32,203 nodes, including 15,217 certified leaves and 885 outside the ordered chamber. Maximum bisection depth was 28. A second outward-rounded traversal at scale \(2^{18}\) also closed. The certificate uses only integer arithmetic and strict comparisons. [Full certificate and rational optimum bounds](../experiments/parity_weight_of_the_planar_cubic_sat_tensor_bank.py)

## What the probability prices

In any fixed set of dual bases, the sum of the squared norms in \(M\) orthogonal parity sectors is at most \(M\lambda^m\). With an informed edit of at most \(h\) measured bits to reach one of \(M\) specified words, multiply this bound by \(\sum_{j=0}^{h}\binom{2m}{j}\). For \(h\le m/16\) this gives at most \(M(24/25)^m\), since \(\lambda<18/25\), the binomial ball is at most \((32e)^{m/16}\), and \(96<(4/3)^{16}\). This also covers a polynomial menu of separate tests by the union bound when each trial has its stated marginal law. At the identity bases a single overall parity has probability \(1/2\) for either sign, since the equality tensors have fair individual parities.

The measurement above acts on the open product of all local tensors. The closed contraction sums amplitudes over the linked wires. On the six-variable prism, all three satisfying assignments lifted to distinct verified cubic colorings and the complete native print passed. Both easy and hard incidence descriptions obey the same open-sector law. A lower bound on a full quantum SAT solver would require controlling other preparations and joint operations. A polynomial-time quantum procedure that returns a verified perfect pair with inverse-polynomial probability on every YES input would still place this NP-complete language in BQP.

The checker also verified 13,600 independently transformed amplitudes, 1,700 parity identities, 34,816 full outcomes and the ball and menu bounds, with 40 choices of network and frame. It compared every occurrence bundle in each reconstructed six-variable coloring and scored an entire side-456 native word. [Independent amplitude, graph and native checks](../experiments/check_parity_weight_of_the_planar_cubic_sat_tensor_bank.py)
