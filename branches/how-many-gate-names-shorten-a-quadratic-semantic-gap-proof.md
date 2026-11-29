# How many gate names shorten a quadratic semantic gap proof?

On the connected proper single-corner 3-CNF family, a linear number of bounded-arity Boolean gate names is necessary and sufficient for a polynomial-size semantic refutation with quadratic product factors. For binary gates the same linear lower bound counts just the nonlinear gates, even in the presence of arbitrarily many affine gates. The upper bound uses one binary AND of signed false literals per distinct chosen pair. These very extensions still have exponentially large syntactic refutations over each fixed prime at each fixed bottom degree. The semantic lower bound uses the project's original ternary instance of EXT-SEM-PC and the syntactic lower bound uses EXT-PC-SIZE. [Original quadratic lower bound](quadratic-semantic-proofs-before-and-after-the-five-row-print.md) · [Syntactic projection](shared-gate-names-in-native-polynomial-resolution.md)

## Eliminating names in a semantic proof

Work over the Boolean quotient of \(\mathbb F_2\). Write \(H_w(F)\) for the minimum number of distinct nonzero product functions in a represented semantic refutation of \(F\). A line is the sum of products of polynomials of degree at most \(w\), and any sound inference from at most two premises is allowed. Count products across the whole proof, including the representations of its initial equations. For a CNF, each initial clause-failure polynomial is one product of signed literals. Assume \(w\ge1\) and \(F\) has \(s\ge1\) clauses. [Semantic proof definition and size criterion, Section 4](https://eccc.weizmann.ac.il/report/2026/316/)

Let \(E\) be an acyclic list of Boolean gates with explicit defining clauses on \(F\) and earlier names. Let \(T\) be the set of old input sites directly feeding any gate, \(t=|T|\). For an assignment \(\alpha\) to \(T\), evaluate all gates topologically to constants and let \(c_\alpha\) be the product of the \(t\) signed literals indicating that assignment. Keep the old variables symbolic. In every line substitute the constants for gate names, then multiply by \(c_\alpha\). Append the individual pin literals to each top product. Every factor still has degree at most \(w\).

All projected defining equations vanish on this cell, so their weighted versions are identically zero. Each old initial equation implies its weighted version. For any inference, an old word inside the cell has the true gate completion and satisfies the projected conclusion whenever it satisfies the projected premises. Outside the cell all the weighted equations equal zero. Thus these are sound semantic inferences. The final weighted equation is \(c_\alpha=0\). Sum these equations by two-premise additions over all cells. The sum of the cell indicators is one.

A given nonzero product function has at most one image per cell, independently of how often it occurs or which equivalent factorization represents it. Zero has only zero images. Original unweighted clauses add at most \(s\) products, and the partial sums of the terminal equations can reuse the cell terms. In particular, if the extended proof uses \(S\) products, then

\[
                 H_w(F)\ \le\ s+1+2^t(S+1).                 \tag{1}
\]

This holds even when the composed degree of an individual gate grows with the whole input. For \(M\) gates of arity at most \(a\) we have \(t\le aM\). The original quadratic bound \(H_2(F)\ge \exp(2^{-747}q)/4\) on \(q=\Theta(s)\) sites implies that polynomial \(S\) requires \(t=\Omega(s)\), hence \(M=\Omega(s/a)\). Sublinearly many gates of fixed arity leave an exponential lower bound. The same argument applies at \(w=1\) to either full native input using its own affine-factor lower bound and original printed clause count. [Numerical exponent on the raw source](quadratic-semantic-proofs-before-and-after-the-five-row-print.md) · [Native affine lower bound](separated-raw-and-private-polynomials-on-the-five-row-gap.md)

There is a second elimination that leaves all affine gates free. Suppose each gate's truth function on its formal parents has degree at most \(w\), and exactly \(g\) of these functions have degree greater than one. For each of the \(2^g\) proposed transcripts of nonlinear outputs, keep symbolic affine values for all current names. Compute an affine gate from its parents. At each nonlinear gate with proposed bit \(b\) and truth polynomial \(f\), append the factor \(1+b+f\) evaluated on its current affine parent values to the cell indicator. Use constant \(b\) as the gate's value downstream. Every factor appended has degree at most \(w\). On any old word exactly the true transcript has indicator one. This follows inductively at the first differing output, including when the true transcript has no disagreements. On its cell every substituted name is correct.

Multiply each projected proof product by these guard factors, keeping them separately. The same inference and counting argument now gives (1) with \(2^g\) in place of \(2^t\). Thus even a linear number of distinct old sites feeding free affine gates cannot substitute for a linear number of nonlinear binary gates in a small quadratic proof. The strengthened inequality also applies to quadratic truth functions of higher arity with any number of affine inputs.

## Matching linear upper bound from the original clauses

The carry-verifier construction already gives one parsimonious quadratic auxiliary for a single forbidden ternary corner. Here the auxiliary is a named Boolean gate of the extended proof input. Its literal defining clauses and the original clause supply the two equations used below. [Single-corner carry construction](quadratic-carry-rank-through-the-original-boolean-verifier.md#reading-ternary-scopes)

For one raw clause let \(\alpha,\beta,\gamma\) be the Boolean indicators that its three literals are false, in their input order. Add the binary truth table defining \(z=\alpha\beta\), sharing the name whenever the same signed pair recurs. The four defining row failures partition the assignments with an inconsistent \(z\). Their sum over \(\mathbb F_2\) therefore gives exactly the quadratic \(z+\alpha\beta\). Derive its zero equation by binary sums (and a semantic rewrite to this representation). From this equation and the raw clause \(\alpha\beta\gamma=0\) derive \(z\gamma=0\), since

\[
                 z\gamma=\alpha\beta\gamma+\gamma(z+\alpha\beta).
\]

Use one consistency obligation per distinct named pair and one residual obligation per original clause. There are at most \(2s\) such quadratics \(q_i\). Their simultaneous zero set consists exactly of satisfying source assignments with their unique correct gate completions. From \(P_{j-1}=0\) and \(q_j=0\) infer \(P_j=0\), where

\[
           P_0=0,\qquad P_j=1+\prod_{i=1}^j(1+q_i).
\]

On a negative input the last \(P_j\) equals one on the entire augmented Boolean cube. This gives \(O(s)\) lines and distinct products, and \(O(s^2)\) gates when every prefix is written out. Testing this last identity on arbitrary proper ternary inputs is coNP-complete. The reduction is the construction itself, and a counterexample is a single satisfying assignment with its named bits. On the hard family, (1) and the transcript estimate make the linear helper count necessary at fixed arity and the nonlinear binary helper count necessary even with unlimited affine names. These counts concern mathematical proof size. The construction still requires a way to verify the terminal inference efficiently to become an efficient rejection procedure.

## Comparing global degree with the number of names

If the composed multilinear degree of every name is at most \(k\ge1\), direct substitution of the true functions into an extended semantic proof gives a proof on \(F\) of bottom degree \(kw\). Every product has one projected function, the old initial equations persist and the defining equations vanish. Thus \(H_{kw}(F)\le S+1\). With arbitrarily many affine names the raw quadratic lower bound survives. With the constructed binary pair gates, whose values have degree two, even the extended **affine** semantic system remains exponential by projection to the raw quadratic theorem. The extended semantic threshold is exactly two on this example. Each pair gate also has degree two over every prime field, so the fixed-degree syntactic size lower bound applies to precisely the same extended CNF.

On the full native formulas one may instead project to the raw variables using the common satisfying-path section (defined on every raw word). If every extended name on that section has degree at most two, an affine semantic proof projects to a quadratic one. The section sends every old printed failure to zero or an original clause failure. This preserves the exponential lower bound for affine factors even for names with unbounded degree away from the section. The short native quadratic proof already uses the physical path bits. An arbitrary polynomial-time SAT algorithm has no established simulation in any of these restricted proof systems. [Native section and syntactic proof bounds](shared-gate-names-in-native-polynomial-resolution.md) · [Native quadratic proof](quadratic-guard-products-for-the-complete-native-gap.md)

## Reproduction

    python3 -B experiments/check_quadratic_gate_names_in_semantic_gap_proofs.py

The checker verifies all 768 local inference assignments across all signs and orders, 320 complete named assignments on shared-pair positive and negative inputs, and the 16 coordinate cells used to reconstruct their terminal functions. The separate transcript test checks 1,728 guarded defining-row polynomials and 768 transcript words with reused affine names, all binary truth tables and a four-input quadratic. [Exact checker](../experiments/check_quadratic_gate_names_in_semantic_gap_proofs.py)
