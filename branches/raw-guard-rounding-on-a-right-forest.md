# Choosing guard bits by the raw loss of a right forest

On a native signed Not-2 instance, pick any rooted forest of right edges. One can generate right labels that satisfy every forest block for every left word, including the obligations of inactive blocks. With independent biased guards and coins, the **exact mean and every fixed-order moment of the full raw loss** take polynomial time, including after any partial pinning of the seeds. Guards may recur arbitrarily far apart. Conditional expectation then constructs actual left and right words and can certify a loss below the near-\(1/8\) NO threshold even when the proposal's mean exceeds \(1/8\).

## The forest rule

A native block has literal bits \((F,G,H)=(a_i\oplus t,\ x_p\oplus g,\ x_c\oplus h)\) and rejects exactly when their ordinary sum is two. Orient a chosen tree edge from parent \(p\) to child \(c\). The active case \(F=1\) forces \(H=G\). In the dormant case \(F=0\), either set \(H=1-G\) or reset \(H=0\). Both choices always pass. They are all the deterministic legal maps from the parent literal to the child literal in the dormant case. In particular, any stochastic map with a fixed edge-specific probability of a true child when the dormant parent literal is false has this form with a suitable private coin.

Give guard \(i\) an independent rational Bernoulli parameter, each root an independent bit, and each forest edge a private coin with reset probability \(r_e\). The actual reset occurs if the coin requests it and the edge is dormant. All other transitions give
\[
       x_c=x_p\oplus g_e\oplus h_e\oplus(1-F_e).
\]
Allowed deterministic parameters include zero and one. Isolated right sites are roots. Every perfect native word is a possible deterministic choice in this class on **any** forest. Choose its guards and roots, reset when a dormant edge has two false literals, and use transmission on the other dormant edges. Induction recovers the specified word. This observation does not supply the successful settings.

## Exact scoring with repeated guards

For each required right endpoint, name the last actual reset on its path from its root, or name the root if there was none. A candidate reset requires that edge to reset and every later edge on the path to transmit. Each named case thus specifies actual-reset values on a suffix. The cases are disjoint and exhaustive. Within a case the endpoint label is an affine binary form in the guards and root bits, given by the recurrence above starting at the fixed child bit \(h_e\) or the chosen root bit.

For a product of \(s\) raw rejection indicators, enumerate cases at its at most \(2s\) right endpoints. Discard contradictory reset requirements on a shared tree edge. Expand each block on its eight Boolean characters. For each resulting term, only an affine character of guards and roots remains, multiplied by the required reset indicators. Conditional on the guards, distinct reset coins are independent. A required reset on edge \(e\) contributes \(w_e(a_i)=r_e(1-F_e)\), a required transmission contributes \(1-r_e(1-F_e)\), and a shared requirement contributes its factor just once. Multiply these unary factors within each guard. For a guard bias \(p_i\) and character coefficient \(c_i\), its exact contribution is
\[
 (1-p_i)\prod_{e\text{ at }i}w'_e(0)
       +(-1)^{c_i}p_i\prod_{e\text{ at }i}w'_e(1),
\]
where each \(w'_e\) is the factor of that edge's requirement. Root characters average independently. This computation includes the tested chord's own guard even if it occurs on both root paths. Rational bit lengths are polynomial for fixed \(s\), since a common denominator is supplied by the product of the individual seed denominators and the constant-size Walsh factors.

Let \(M\) be the block count, \(T\) the chosen forest and \(X\) the number of failed blocks divided by \(3M\). To compute \(\mathbb E X^s\), sum the preceding expectations over ordered \(s\)-tuples of chords with repetitions. The number of tuples and reset cases is at most \(M^s(n_R+1)^{2s}\). Every prefix of guard, root and coin settings has the same algorithm by replacing fixed biases by their pinned values. In particular one can commit to actual guard bits first, then choose the remaining coins and roots.

For deterministic reset coins one can also choose the entire guard word uniformly on any specified binary affine flat. Now reset requirements are ordinary guard pins, tautologies or contradictions. Compute the mass of a compatible slice by elimination and its mean character by testing constancy there. This remains valid after fixing free affine coordinates. For product seeds, suppose the biases of all seeds are tied to \(k\) shared parameters, each seed using a constant or one parameter or its complement. If \(N\) is the number of seeds, changing each parameter by at most \(\delta\) changes the mean normalized loss by at most \(N\delta/3\). Couple each bit by its original uniform threshold and use \(0\le X\le 1/3\). Searching a grid of mesh \(3\epsilon/N\) therefore finds a mean within \(\epsilon\) of the best, in polynomial time at fixed \(k\) and inverse-polynomial \(\epsilon\).

## A certified word below the mean

Fixing each seed to a positive-probability branch with no larger conditional mean gives a word with \(X\le\mu=\mathbb E X\). There is a stronger second-moment bound. Write \(b=(M-|T|)/(3M)\), so \(X\le b\). When \(\mu<b\), the following loss is attainable deterministically:
\[
      X\ \le\ \frac{\mathbb E[X(b-X)]}{\mathbb E[b-X]}
          =\mu-\frac{\operatorname{Var}X}{b-\mu}.
\]
At a pin choose a branch of positive tilted weight whose conditional ratio does not exceed the current ratio. The current value is a weighted mean of those child ratios. At a complete setting the ratio is the actual loss. For \(\mu=b\) every supported output has loss \(b\).

For a rational target \(\tau\) and fixed \(k\), compute the matrix \(H_{ij}=\mathbb E[(\tau-X)X^{i+j}]\), \(0\le i,j\le k\). If it has a positive quadratic direction, find a rational one by symmetric elimination. Its coefficients give a polynomial \(q\) with \(\mathbb E[(\tau-X)q(X)^2]>0\). Preserve this positive score by conditional expectation. The final word has \(X<\tau\). The required moments have orders at most \(2k+1\). Thus either bound can be compared directly to \(\tau=1/8-\alpha\) on the signed input.

This also recognizes a regime of exact optimization requiring no lower bound on favorable seed probability. Test whether \((\mathbb E X^{i+j})_{0\le i,j\le r}\) is singular. Its quadratic form is \(\mathbb E q(X)^2\), so singularity is equivalent to the support of \(X\) containing at most \(r\) distinct scores. On this event the preceding threshold test with \(k=r-1\) is exact. If some supported score is below \(\tau\), choose a polynomial vanishing at every other supported score and nonzero at the selected one. Its rational coefficients give a positive direction. Conversely a positive direction implies an attained score below \(\tau\). Scanning half-integer thresholds in units of \(1/(3M)\) and pinning at the first positive test recovers a word of minimum supported loss. This takes polynomial bit time at fixed \(r\), even if the optimal seed mass is exponentially small. When every seed bias is strictly interior the support includes every raw-perfect word, by the edgewise choice above.

The improvement over mean scoring can cross that numerical threshold. On \(n>10\) cyclically indexed right vertices use edges of steps \(1,\ldots,5\) and the step-one spanning path as \(T\). Use distinct guards, set tree edges active and chords dormant, and give both right literals positive signs. With one fair root all right labels coincide. The loss law is uniform on \(\{0,b\}\), where \(b=(4n+1)/(15n)\). Its mean exceeds \(1/8\), and its second-moment bound recovers zero. The maximum right degree is ten and scopes are linear.

## A connected clause family with exponentially rare exact completion

On a source clause with distinct literals \((\ell_1,\ell_2,\ell_3)\), use private right vertices \(x_0,x_1,x_2\) in a triangle. On the first two edges use
\[
       (1-\ell_j,\ 1-x_{j-1},\ 1-x_j),\qquad j=1,2.
\]
On the closing edge use \((1-\ell_3,1-x_2,x_0)\). Start with \(x_0=0\); make the first two edges forest edges and reset whenever dormant. Then \(x_j=x_{j-1}\lor\ell_j\) for \(j=1,2\). The closing edge fails precisely on a false source clause. If the clause is false all three active equalities have inconsistent product, so this attains the exact minimum over right words for each left assignment. Fair left bits cause a rejection with probability \(1/8\) per triangle. Pure transmission on both edges would reject with probability \(1/4\), since it stores the XOR of the first two literals.

Join the roots of consecutive clause triangles by path edges with two positive right literals and a private guard per wire. Use these path edges in the forest and reset whenever dormant. With the first root zero, every clause root stays zero independently of the wire guards. The right graph is now connected, with maximum right degree four, linear scopes, and bounded guard degree for bounded-occurrence sources. The minimum raw block failure count on each left assignment remains exactly its source clause loss. If there are \(m\) source clauses, the constructor's expected normalized raw loss under fair guards is \(m/(24M)\le 1/72\). The forest can be read off the presented family: connector bridges identify the roots, and of the two triangle edges there the closing edge reads the root literal that is false in the zero-root orientation. Under right-coordinate flips, the orientation with all connector literals false similarly identifies the old zero-root values when there are at least two triangles.

For \(k\) disjoint triples of original variables, print on each triple the seven clauses forbidding all but a chosen pattern. There is one connected component in the right graph. A fair assignment to its guards admits *any* raw 2-SAT completion with probability \(8^{-k}\). Nevertheless the forest produces the exact fixed-left loss for every assignment. Conditional mean minimization even finds a perfect witness: each group costs the indicator that its three bits differ from the chosen pattern in at least one coordinate. While all pins agree, fixing the next bit to its chosen value strictly lowers this group's conditional mean and does not affect any other group. This comparison concerns the connected signed example. The unrestricted near-\(1/8\) gap image still needs a constructor that succeeds on every YES. [Native component completion test](extracting-guard-equations-from-right-components.md)

## Optimizing independent guard biases

Even with this forest and its reset choices supplied, minimizing the mean over **separate** guard biases in \([\eta,1-\eta]\) is NP-hard for each fixed rational \(0\le\eta<1/2\). Take a simple cubic graph. For each edge \(ij\) print the two clauses \(a_i\lor a_j\) and \(\neg a_i\lor\neg a_j\), replacing each by two proper ternaries with complementary signs on one fresh padding bit. Exactly one of its four ternaries fails when \(a_i=a_j\) and none otherwise, regardless of the padding value. Compile them into the connected rooted triangle family. Source sites have at most twelve occurrences. At any product law the expected number of failed blocks is exactly the expected number of uncut edges.

The objective is multiaffine in the separate biases, so some optimum is at a corner of the box. This draws the vertex bits by flipping a fixed center independently with probability \(\eta\). If \(U\) edges are uncut at the center, the mean count is
\[
       2\eta(1-\eta)|E|+(1-2\eta)^2 U.
\]
The positive slope recovers the maximum cut value from the optimum mean. Thus evaluating every supplied bias vector and every conditional move is efficient while joint optimization retains a known NP-hard problem. [Alimonti and Kann, cubic Max Cut](https://doi.org/10.1016/S0304-3975(98)00158-3)

The [finite checker](../experiments/raw_guard_rounding_on_a_right_forest.py) compares 228 rational means and 12 second moments with full seed enumeration on signed forests with repeated guards. It also checks all triangle fibers, the two-moment gain and every bias center on a four-vertex noisy cut example.
