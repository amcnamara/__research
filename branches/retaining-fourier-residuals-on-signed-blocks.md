# Parity signals with the decoding residual retained

On the [annotated signed Not-2 source](switching-expander-covers-for-sat.md), write \(A\) for the binary site-by-block incidence matrix. Each column has one left site and two right sites. Let \(v_e\) be the preferred parity bit of block \(e\). A word with mean signed parity correlation above \(16\alpha\) beats the original NO threshold. Indeed its preferred error fraction is less than \(1/2-8\alpha\) and its raw failure fraction is at most one quarter of that error plus \(\alpha\).

Here a Fourier preparation can retain errors in identifying the edge labels, without postselection. Its local performance depends on how a syndrome decoder changes under one edge toggle. We give an input-sign-dependent score computable by classical sampling, and a bound on that score using only short neighborhoods on the growing-girth image. The method draws on [decoded quantum interferometry](https://doi.org/10.1038/s41586-025-09527-5). Earlier cycle-code work studies minimum joins and reliability for graph objectives. The original project analysis concerns the [whole-label recovery probability](native-fourier-decoding.md). [Cycle-code decoding analysis](https://arxiv.org/abs/2609.40036)

## Scoring a circuit with its residual register

Let \(m\) be the number of blocks. Prepare an edge-label string \(z\) with real amplitude \((-1)^{v\cdot z}\sqrt{P(z)}\), compute \(s=Az\), and replace the stored \(z\) by \(r=z+D(s)\). The efficiently evaluable decoder \(D\) can depend on the input signs. It need not invert the full syndrome. Apply Hadamards to the syndrome sites and read the Boolean word \(x\). Before the Hadamards, the encoding \(z\mapsto(s,r)\) is injective, since \(z=r+D(s)\).

For any site character \(u\), define \(h=D(s)+D(s+u)\), \(z'=z+h\). The shift of \(s\) by \(u\) with unchanged residual identifies this second basis vector exactly if \(Ah=u\). On that domain \(z\mapsto z'\) is an involution. Thus, with \(z\sim P\),
\[
 \mathbb E_x(-1)^{u\cdot x}
  =\mathbb E_z\left[
    {\bf1}_{Ah=u}(-1)^{v\cdot h}
       \frac{2\sqrt{P(z)P(z')}}{P(z)+P(z')}\right].
\]
A zero denominator contributes zero. To verify the formula, expand the matrix element of the translation in the syndrome register; the two endpoints of each orbit have the same geometric-mean coefficient. This gives a bounded estimator for arbitrary efficient point probabilities and classical samples of \(P\), including arbitrary independent Bernoulli biases. The bound also permits accurate scoring when the full residual is almost surely nonzero. This is a direct instance of classical simulation for computationally tractable states and sparse observables. [Van den Nest, Quantum Information and Computation 2011](https://arxiv.org/abs/0911.1624)

A useful computational boundary follows even when the sampled word has poor *mean* loss. If any uniform circuit of this form on every YES puts inverse-polynomial probability on words beating the original threshold by a fixed constant slack, then SAT is in RP unconditionally. Indeed each marginal atom on \(k=O(\log n)\) sites is the average of \(2^k\) signed characters. The bounded estimator above computes these atoms to inverse-polynomial additive precision in randomized polynomial time. The [native walk test](verifier-walk-marginals.md) distinguishes YES and NO at this precision, with amplification over the polynomially many estimates. SAT self-reduction with amplified decisions and verification of the final satisfying assignment gives RP. Conversely, the quantum circuit directly outputs a checkable low-loss native word when its success promise holds. This argument transfers the existence of a *uniform successful choice* of circuit parameters. We do not have such a choice on every YES.

## Changing a minimum join by one edge

For a concrete decoder discard the left syndrome when choosing \(D\). On the right graph let \(D\) be a minimum-cardinality edge set with prescribed right boundary, using a fixed additive tie-break giving a unique optimum (for example add distinct binary weights whose total is less than one). Minimum joins are computable in polynomial time, including with these polynomial-bit tie weights. Extend the algorithm arbitrarily on infeasible boundaries, which are never needed for a single right-edge toggle. Take independent edge errors of probability \(0<q<1/2\) and put \(\theta=2\sqrt{q(1-q)}\).

For edge \(e\), let \(B_e\) be the event that changing the boundary by that of \(e\) changes the decoder by a set other than \(\{e\}\). The event is invariant under toggling \(e\) in the sampled error, since it depends only on the unordered pair of boundaries. On its complement the native signed correlation receives the ideal edge-toggle contribution. Its removed ideal contribution is at most \(\Pr(B_e)\) by the arithmetic-geometric mean inequality. The signed contribution from the alternative valid partners has magnitude at most \(\Pr(B_e)\) by the same inequality and their involution. Consequently
\[
       \mathbb E_x(-1)^{v_e+(A^T x)_e}\ \ge\ \theta-2\Pr(B_e).
\]

Write \(R(z)=z+D(\partial z)\) on the right graph. If the two decoders differ on edge \(e\), toggling \(e\) in each is a feasible candidate for the other problem. Unless the two are exactly related by that toggle, both unique optimality comparisons are strict, yet their sum is equality: adding and removing the same weighted edge have opposite costs. Thus on \(B_e\) the two decoders agree on \(e\), and at least one of \(R(z),R(z+e)\) contains \(e\). The residual is Eulerian. It has a simple cycle through that edge. On this cycle the reference error and the selected join disagree everywhere. At least half of the cycle belongs to the reference error, since toggling the cycle in the join cannot reduce cardinality.

In particular, for some length-\(l\) cycle \(C\ni e\) at least \(l/2-1\) of the other edges lie in \(z\). For a right graph of maximum degree \(D_R\ge2\) and girth \(g\), a direct bound is
\[
 \Pr(B_e)\le
   \sum_{C\ni e}\Pr[\operatorname{Bin}(|C|-1,q)\ge |C|/2-1]
   \le \sqrt{(1-q)/q}\,
       \frac{[(D_R-1)\theta]^{g-1}}{1-(D_R-1)\theta}
\]
when \((D_R-1)\theta<1\). For the last inequality, tilt the binomial by \(((1-q)/q)^X\) and enumerate nonbacktracking continuations from one end of the fixed edge. A forest edge has zero bound from the empty cycle sum. In particular on growing-girth, bounded-degree inputs in this range the circuit yields parity correlation at least \(\theta-o(1)\) for *every* signing. The construction uses the actual signed phases and the raw observable. Since this lower bound applies on NO as well, it cannot uniformly cross the required threshold on the complete gap image. Gains from signs or the left syndrome can be evaluated using the involution formula.

## Global decoding can fail while the parity signal survives

Take disjoint right cycles of length \(2k+1\), with a separate left site on each edge. This is a control for the circuit. Its minimum right join selects the lighter of a string and its complement on each cycle. Whole-string recovery on \(b\) cycles has probability \(\Pr[\operatorname{Bin}(2k+1,q)\le k]^b\). Nevertheless the signed correlation on each block is exactly
\[
    \theta\,[1-\tbinom{2k}{k}q^k(1-q)^k].
\]
The residual changes under a toggle exactly when the other \(2k\) edges have weight \(k\). On that event the alternative path has the wrong left syndrome; off that event the ideal toggle survives. The result holds for any preferred signs. The full instance can have exponentially many likely residual configurations while every original tested parity retains this fixed bias.

[Exact state and join controls](../experiments/retaining_fourier_residuals_on_signed_blocks.py)
