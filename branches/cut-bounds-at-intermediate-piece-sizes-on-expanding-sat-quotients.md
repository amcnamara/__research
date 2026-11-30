# Cut bounds at intermediate piece sizes on expanding SAT quotients

November 30, 2026. Fix the compiler parameters and the expanding five-occurrence source of `7d24f4f8`. Let \(m\) count old clauses per coordinate, \(u\) the repetition, and \(\nu\) the maximum multiplicity of an old triple. For every integer \(1\le d\le u\), pieces of size \(b=o(m^d)\) must cut at least
\[
                   1-\rho^{u-d+1}-\eta-o(1)
\]
of the observed quartet weight, where \(\rho=(6+4\sqrt2)/15\) and \(\eta\) accounts for the compiler's two signed bank draws, cyclic rounding and omission pivots. The bound covers each accepted regular layout at the registered precision, for fixed \(\nu\). Both target signs contribute their full multiplicity. This prices a partition of the true quotient. Actual native loss also depends on the word assigned to its parts. [Source and transfer to the measured comparisons](charged-small-piece-cuts-on-expanding-five-occurrence-sat-inputs.md)

### Conditional averages on the clause product

Condition on a subset of outer copies and let \(T=K^{\otimes u}\), where \(K=AA^\top/15\) is the positive semidefinite, uniform-stationary clause walk. Its norm on centered functions is at most \(\rho\). In a piece of at most \(b\) types, let \(f\) be the conditional probability that the first right endpoint is in the piece, given the full clause vector. Each type specifies the triple in each copy, so \(f\) meets at most \(B=\nu^u b\) full clause vectors. This bound permits all its one-coordinate projections to cover every clause.

Use the orthogonal product decomposition into functions centered in exactly the coordinates of \(A\subseteq [u]\) and constant in the others. Let \(f_A\) denote the component in this subspace. For \(|R|=u-d\), the conditional mean given the coordinates in \(R\) equals \(\sum_{A\subseteq R}f_A\). On each fiber of \(m^d\) vectors, at most \(B\) entries of \(f\) are nonzero. Cauchy–Schwarz on that fiber, followed by averaging, gives
\[
     \|\mathbb E[f\mid c_R]\|_2^2\le (B/m^d)\|f\|_2^2.
\]
Every component of order at most \(u-d\) appears in at least one of these conditional means. The combined squared mass of those low-order components is therefore at most \(\delta_d\|f\|_2^2\), with \(\delta_d=\min\{1,\binom ud B/m^d\}\). The walk preserves each component and has norm at most \(\rho^{|A|}\) there. Consequently
\[
     \langle f,Tf\rangle\le
     [\rho^{u-d+1}+(1-\rho^{u-d+1})\delta_d]\|f\|_2^2 .
\]
One can take the smallest upper bound over \(d\). Since the soft membership probabilities sum to one over pieces, their squared norms sum to at most one.

### Actual injected indices

For a fixed piece write \(f_i\) for its membership probability at index \(i\), and \(f=J^{-1}\sum_i f_i\). The two designated first endpoints in different bank rows have distinct uniform indices under the actual sixty-slot injection. Summing over ordered distinct indices gives their joint retention in this piece as
\[
   \langle f,Tf\rangle-
   \frac1{J(J-1)}\sum_i\langle f_i-f,T(f_i-f)\rangle
   \le \langle f,Tf\rangle .
\]
The inequality uses positivity of \(T\) and holds at \(J=60\). Keeping a quartet requires keeping these two endpoints together. Coupling the pre-injection rows and applying the same injection to each coupled sample thus leaves only the previously bounded variation \(\eta=5h+4e\), for the one-row variation \(h\) and precision \(e\) in the source transfer. Sampling all 225 addresses removes the cyclic rounding contribution when a separate full-bank estimate is wanted. The fair-initialization estimate for native cost has its own sixty-slot hypothesis. [Signed socket construction and index convention](charged-small-piece-cuts-on-expanding-five-occurrence-sat-inputs.md)

### A finite intermediate scale

On the 25-clause Latin square identify a clause with \(c\in G=(\mathbb Z/5)^2\). In four copies partition by \((c_3-c_1,c_4-c_2)\). Each piece has 625 clause vectors and every coordinate projection has size 25. The actual one-copy nontrivial norm is \(1/3\). At \(d=1,2,3,4\) the retention bounds above are respectively \(1,1,19/75,209/625\). The choice \(d=3\) gives the smallest bound. The exact retention is \(49/5625\). Two walks have the same displacement with probability \(7/75\), and the two required displacement coincidences are independent. The nonzero squared-norm fractions of a piece indicator at orders zero, two and four are \((1,48,576)/625\). The checker computes these fractions directly from its clause fibers. It also compares soft index-dependent retention with and without replacement at the minimum legal index count. [Exact finite calculation](../experiments/check_intermediate_piece_sizes_on_expanding_sat_quotients.py)

The distinction between old and quotient sizes can be witnessed on the growing distinct-scope sources. Within each copy subset, partition all primary types by the first old clause. Every piece then has size \(O(m^{u-1})\) at fixed alphabets. The ideal primary retention is exactly \(1/5\), since both endpoints of each bank row share its full scope and the two first clauses agree with that probability. For \(u\ge7\), this exceeds \(\rho^u\). Thus the amplified old-scale exponent cannot be carried over to every partition of size \(o(m^u)\). The case \(d=u\) above still gives a constant floor at that larger scale.
