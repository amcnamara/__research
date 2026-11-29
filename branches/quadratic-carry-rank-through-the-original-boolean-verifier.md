# Quadratic carry rank through the original Boolean verifier

A signed 3-CNF has a parsimonious quadratic description whose residual rank \(s\) is computable in polynomial time. Counting, unranking and finding a named witness outside a supplied list take \(2^s\) times a polynomial in the input, declared word width and list length. The procedure reads the literal clauses and permits arbitrary register degrees. For the single-order degree-three addition compiler, excluding its known references gives a satisfying assignment of the original formula whenever one exists. Given that original formula, the compiler's explicit gate completion gives a second implementation with the residual rank of the original verifier. [Solver](../experiments/carry_rank_through_the_boolean_verifier.py) · [Degree-three compiler and correspondence](a-single-port-order-for-quaternary-witness-search.md)

Neither residual rank is uniformly logarithmic. A family with \(7^k+2\) named witnesses requires at least \(k\log_2(7)/2\) residual quadratic equations in **every single parsimonious chart of the form below**. A connected, read-twice original family also forces linear rank. Changing the number of preimages can change this conclusion. On an explicit \(2^k+1\)-word family one quadratic suffices with uniform multiplicity \(2^{k-1}\), and this multiplicity is best possible at rank one.

## Reading ternary scopes

Group the clauses by their unordered variable triple. Let \(F\subseteq\{0,1\}^3\) be the forbidden corners on a scope. The coefficient of \(xyz\) in the multilinear polynomial for an indicator is the parity of its support. For even \(|F|\), set the quadratic indicator of \(F\) to zero. For odd \(|F|\ge3\), choose distinct \(a,b\in F\) and set the indicators of \(F\setminus\{a\}\) and \(\{a,b\}\) to zero. Both sets have even size and their union is \(F\).

For \(F=\{a\}\), let \(e_i=1+x_i+a_i\) be the indicator of agreement with the forbidden coordinate. Adjoin \(u=e_1e_2\) and impose \(ue_3=0\). Every surviving word has exactly one extension. This one auxiliary bit is necessary for this isolated scope if only simultaneous quadratic equalities on the original three coordinates are allowed. Each polynomial must have support contained in \(F\), and the only such even support is empty. Short scopes from repeated literals have degree at most two. Tautological rows keep their declared names and remove no assignment. All four gates of the ordinary sixteen-clause addition packet already have even forbidden sets. Its printed private sites remain named coordinates throughout.

## Counting and returning every bit

Apply binary Gaussian elimination to the affine equations. On the remaining affine space, take the polar forms of the quadratic equations. Every linear combination with zero polar form is affine on this space. Enforce those combinations and repeat. In their common radical \(R\), translating by \(r\) changes the residual by a fixed linear function of \(r\), independent of the base point. Keep a complement of \(R\), project residuals modulo the image of this linear function and save an inverse and its kernel. Iterate, restoring the saved directions in reverse order during unranking. This is the closed-network carry reduction applied to an arbitrary binary quadratic system. [Carry elimination and uniform restoration](quadratic-carry-rank-and-closed-quaternary-witnesses.md)

Let \(d\) be the residual dimension, \(s\) the remaining number of independent quadratic outputs, \(f\) the total free kernel dimension saved in those eliminations, and \(Q\) the residual map. After any detected affine contradiction the count is zero. Otherwise the named witness count is
\[
 N=2^{f-s}\sum_{w\in\mathbb F_2^s}G_w,\qquad
 G_w=\sum_{z\in\mathbb F_2^d}(-1)^{w\cdot Q(z)}.
\]
Affine dimension, equation ranks and restoring maps require polynomial work. A quadratic Gauss sum is computable by reducing its polar form into binary pairs and a radical. Fixing a prefix of the \(d\) free coordinates retains at most the same \(2^s\) sums. These prefix counts and the saved linear inverses unrank all words bijectively. A fair integer rank gives an exact uniform word. For an excluded list of \(t\) words, checking the first \(\min(t+1,N)\) distinct unrankings finds an outside word whenever one exists.

For the connected degree-three printer, the pure output-swap construction has two references. Changing one designated input or output port leaves just one. Each other word has phase zero and switch one. Read one copy of each original input and check the original clauses. Conversely, on a supplied original verifier, compute its unique internal gates, copies and private bits on each satisfying assignment, and append the explicit references. The executable compares a supplied reordered set of printed rows against the full signed clause multiset and verifies every decoded source and original word. This faster contraction requires the original verifier and the known printer correspondence. The direct literal procedure also works without that correspondence and returns a named word of its input.

On the full 9,216-row print of \((7\lor\neg2\lor10)\), the direct chart has 2,356 variables, 1,728 independent affine equations and 176 radical image directions. The remaining \(d=452,\ s=400,\ f=0\) were computed directly. The contracted original chart has \(d=4,\ s=2\) and returns all seven original assignments. The nine full words, including both references, pass the direct residual. Counts and full unrankings for this example used the contracted chart. On the eight opposite-sign clauses excluding all eight input words, the contracted chart returns only the two pure references, or the one reference of either changed-port print. [Reproducible checker](../experiments/check_carry_rank_through_the_boolean_verifier.py)

## What the witness count forces

For nonzero \(G_w\), with polar rank \(2j\), there are \(j\) binary pairs and \(d-2j\) free radical coordinates. This gives \(G_w=\pm2^{d-j}\), with \(j\le\lfloor d/2\rfloor\). A nonconstant character on the radical gives zero. Thus every summand is divisible by \(2^{\lceil d/2\rceil}\). For \(N>0\), with \(v_2\) the exponent of two,
\[
 v_2(N)\ge f+\max(0,\lceil d/2\rceil-s),\qquad
 2s\ge\log_2 N+f-2v_2(N).
\]
The second inequality uses \(N\le2^{f+d}\). It applies to any single chart with uniform \(2^f\) restoration and exact quadratic residual count, regardless of how the chart was found.

Take \(k\) disjoint proper signed clauses on \(3k\) sites. They have \(7^k\) solutions, the pure printer has \(7^k+2\), and both counts are odd. The one-reference count \(7^k+1\) has valuation 1 for even \(k\) and 3 for odd \(k\), by reduction modulo 16. Therefore every one-reference chart also has \(s\ge k\log_2(7)/2-3\). In the displayed literal description of the original disjoint clauses, the \(2k\) equations have independent polars on \(4k\) bits and zero common radical. Its exact rank is \(2k\).

For a connected original formula take the cyclic clauses \((u_i\lor v_i\lor u_{i+1})\) for \(k\ge3\). Every name occurs at most twice. Their count is \(M_k=\operatorname{tr}(T^k)\), where \(T=\left(\begin{smallmatrix}1&2\\2&2\end{smallmatrix}\right)\) counts the choices of \(v_i\). The recurrence \(M_k=3M_{k-1}+2M_{k-2}\), starting with \(2,3\), gives an odd \(M_k\ge3^k\) for \(k\ge1\). The pure printer has odd count \(M_k+2\) and linear size. Thus the same obstruction holds already on a connected family with an explicit satisfying word. This bounds the single-chart counting method. Algorithms using product decompositions, branch sums, or a decision procedure can have different costs.

## Uniformly many helpers

Suppose each target word has exactly \(2^u\) chart preimages. Applying the inequality to \(2^u M\) for target count \(M\) gives
\[
 2s+u\ \ge\ \log_2 M+f-2v_2(M).
\]
Independent padding can be factored off before applying the bound. Jointly constrained helpers can spend the entire \(u\) in this inequality. Nonuniform fibers need their actual weights to recover the original counting law.

Here is a sharp example with actual decoding to the same degree-three print. Take \(k\ge2\) input bits and a linear-size chain computing their OR. Each gate on three distinct variables prints its four forbidden assignments. Fix the final output to one with the four ternary clauses using the two polarities of two other input sites. Every nonzero input gives one old witness. The pure compiler adds the two reference words, giving \(M=2^k+1\).

Use one equation \(x\cdot y=0\) on two \(k\)-bit vectors. For \(x\ne0\), output the gates and the complete pure print at the old word determined by \(x\). This has \(2^{k-1}\) choices of \(y\). For \(x=0\), the low bit of \(y\) selects which reference to output, also with \(2^{k-1}\) preimages each. Independent uniform vectors pass with probability \((1+2^{-k})/2\). The executable therefore produces the exact full uniform named witness in fewer than two trials on average. The syntactic proper verifier and its full degree-three print are both constructed explicitly.

For a single residual quadratic the nonzero count is a power of two or has odd part \(2^j\pm1\) for polar rank \(2j\). To have odd part \(2^k+1\) with \(k\ge2\), the sign must be positive and \(j=k\). The valuation equals \(f+d-k-1\ge k-1\). This proves optimality of the displayed uniform multiplicity. For \(7^k+2\) with \(k\ge2\), neither neighbor \(7^k+1,7^k+3\) is a power of two, as reduction modulo 16 shows. Thus even arbitrary uniform power-of-two padding cannot give a single quadratic on this second family.

The verifier parameter gives deterministic polynomial search and exact expected-polynomial sampling whenever the measured rank is logarithmic. The unrestricted degree-three compiler has no such parsimonious rank bound. A general polynomial-time construction of suitable alternative charts for arbitrary SAT inputs remains open.
