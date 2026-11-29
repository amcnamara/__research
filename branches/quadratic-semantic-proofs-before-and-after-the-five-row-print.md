# Quadratic semantic proofs before and after the five-row print

On the connected bounded-occurrence single-corner gap-NO, every semantic proof over \(\mathbb F_2\) whose lines are sums of products of **quadratic Boolean polynomials** needs exponentially many distinct nonzero top products. Any sound inference from one or two earlier equations is allowed. The same input after either genuine numbered print has an explicit linear-line proof with quadratic factors. With affine factors both printed formulas still require exponential size. With cubic factors the original formula always has a polynomial-size semantic proof. Thus the bottom-degree thresholds for this family are **three on the original and two on either print**. The size lower bounds invoke EXT-SEM-PC; the upper bounds are explicit. [Native quadratic proof](quadratic-guard-products-for-the-complete-native-gap.md) · [Native affine lower bound](separated-raw-and-private-polynomials-on-the-five-row-gap.md) · [Original signed gap and geometry](linear-degree-zero-loss-on-the-printed-five-row-gap.md)

## The density of sets avoiding every small boundary

Let \(q\) count variables and \(s\) count clauses. The incidence graph has maximum variable occurrence \(\Delta\), and every collection of \(1\le j\le b_0\) clauses has at least \(15j/8\) neighboring variables, where \(b_0=\Theta(q)\). Its boundary \(\partial J\) is the set of variables occurring exactly once in the collection \(J\). Consequently \(|\partial J|\ge 3j/4\). Also \(|\partial J|\ge3\). This holds for one proper triple, for two triples because distinct clauses share at most one variable, and for \(j\ge3\) by rounding \(3j/4\) up. These are properties of the edited, joined **source** in the original gap construction.

Join two clauses when they share a variable, and let \(\kappa\ge1\) bound the degree of that graph. The distinct connected components of any clause collection have disjoint variable neighborhoods. Hence a site set \(A\) contains some nonempty small boundary if and only if it contains the boundary of some connected collection of at most \(b_0\) clauses. There are at most \(s(4\kappa)^{j-1}\) connected collections of size \(j\). Choose a root and a canonically ordered spanning tree. There are fewer than \(4^{j-1}\) rooted plane tree shapes for \(j>1\), and at most \(\kappa\) neighbor choices per nonroot vertex. The bound is exact as an inequality also at \(j=1\). [Connected boundary count and expansion reduction, Section 5](https://eccc.weizmann.ac.il/report/2026/316/download/)

Draw sites independently with probability \(p\). Write \(a=4\kappa\) and assume \(p\le1/2,\ ap^{3/4}\le1/2\). Write \(\mathcal J\) for the connected nonempty collections of size at most \(b_0\). Counting \(j=1,2,3\) by the three-site minimum and \(j\ge4\) by \(3j/4\) gives

\[
 \sum_{J\in\mathcal J}p^{|\partial J|}
 \ \le\ s(1+a+a^2+2a^3)p^3
 \ \le\ Kq p^3,\qquad K=\Delta(1+a+a^2+2a^3).
\]

For each \(J\), missing at least one site of \(\partial J\) is a decreasing event. Independent Boolean coordinates positively associate decreasing events. Indeed condition on the last bit, apply induction to conditional covariances, and use that both conditional means decrease with the bit. Applying this inequality successively to intersections gives

\[
 \Pr_p(A\text{ avoids every boundary})
     \ \ge\ \prod_{J\in\mathcal J}(1-p^{|\partial J|})
     \ \ge\ e^{-2Kq p^3}.
\]

Repeated boundaries cause no difficulty. This multiplicative estimate remains informative when the sum of the individual bad-event probabilities grows linearly. It retains sets containing many pairs of nearby sites.

Let \(d_k\) be the proportion of uniform \(k\)-subsets avoiding these boundaries. It decreases with \(k\), by nesting uniform sets in a random permutation. Put \(\rho=k/q,\ p=2\rho\). Conditional on its size the independent sample is uniform, and \(\Pr_p(|A|<k)\le e^{-k/4}\) by the binomial lower-tail bound. Therefore, when \(16Kq\rho^3\le k/8\) and \(k\) is sufficiently large,

\[
                  d_k\ \ge\ e^{-16Kq\rho^3}-e^{-k/4}
                      \ \ge\ \tfrac12e^{-16Kq\rho^3}.
\]

The cubic power has a simple sharpness control. For \(m\) disjoint triples the Bernoulli probability is exactly \((1-p^3)^m\). At fixed size \(k\), use \(p=k/q\), for which size \(k\) is a binomial mode with mass at least \(1/(q+1)\). The fraction avoiding all triples is at most \((q+1)(1-p^3)^m\). Disjoint *pairs* instead give a quadratic exponent and fixed-size numerator \(2^k\binom mk\) on \(q=2m\) sites. Thus a linear number of two-site boundaries can invalidate a cubic-density estimate.

## From density to proof size

Use singleton clause and variable clusters, empty background axiom set, and the usual Boolean failure polynomial for each clause. Every incident variable can satisfy its clause with a single value. EXT-SEM-PC Definition 5.2 and Lemma 5.3 give a pseudo-reduction operator \(R\) through every integer degree \(B\le3b_0/8-1\) with \(B\ge3\). Equation (13) there fixes each multilinear monomial whose support contains no nonempty boundary of size-\(\le b_0\) clause sets. These distinct squarefree monomials are linearly independent. Thus

\[
                  \operatorname{rank}(R_{\le k})\ge d_k\binom qk .
\]

Apply the report's Corollary 4.6 with bottom degree two, \(k\ge4,\ r\ge2\) and \(B=3(k+2r)\le\min(q,3b_0/8-1)\). It bounds \(S(\pi)\), the number of distinct nonzero top product polynomials across all represented lines of any semantic refutation. Substitution gives

\[
  S(\pi)\ \ge\ {d_k\over2}\exp\!\left({r\rho^2\over16}\right)
        \ \ge\ \tfrac14\exp\!\left({r\rho^2\over16}-16Kq\rho^3\right).
\]

Here the rank loss has one higher power of the site density than the proof-size gain. The source result in the external November 10 preprint proves an affine-factor lower bound on random 3-CNFs, a degree-three-factor upper bound there, and bounded-bottom results on wider inputs. Its elementary union bound in Theorem 5.4 and its separated-site estimate in Lemma 5.5 can be replaced here by the positive-association estimate on the genuine edited ternary input. The proof uses the external operator and semantic size theorem as stated. [EXT-SEM-PC, Definitions 4.1 and 5.2, Corollary 4.6, Lemma 5.3 and Section 6.3](https://eccc.weizmann.ac.il/report/2026/316/)

For the actual constants, \(b_0=\lfloor2^{-168}n\rfloor,\ q\le16n\), hence \(b_0\ge\lambda q\) for sufficiently large \(n\), where \(\lambda=2^{-173}\). Take \(\Delta=6\cdot8192+2,\ \kappa=3(\Delta-1)\). Then \(a<2^{20}\) and \(K<2^{78}\). Choose

\[
                  r=\lfloor\lambda q/64\rfloor,\qquad
                  k=\lfloor2^{-280}q\rfloor.
\]

For all large \(q\) these meet the degree and probability budgets above. Indeed \(k\le r,\ r\ge\lambda q/128\), and \(\rho\le\lambda/(65536K)\le r/(512Kq)\). Thus the loss is at most \(r\rho^2/32\) and \(S(\pi)\ge\tfrac14\exp(r\rho^2/32)\). Since \(\rho\ge2^{-281}\) eventually, the exponent is at least \(2^{-747}q\). Both \(q\) and \(s\) are linear in \(n\). The very small constant records the original construction's parameters. The conclusion is asymptotic.

The argument extends to bounded-degree incidence families whose connected small boundaries have both \(|\partial J|\ge c|J|\) and \(|\partial J|\ge t\) for fixed \(c>0,t\ge2\), with expansion range linear in \(q\). With bounded clause width and singleton respectful clusters the same split at \(j=\lceil t/c\rceil\) gives density \(\exp(-O(q\rho^t))\) up to a constant factor. Corollary 4.6 then gives an exponential term lower bound at every fixed bottom degree \(1\le w<t\), by choosing \(r\) a small linear fraction of \(q\) and then \(\rho\) a sufficiently smaller positive constant. The result applies to unsatisfiable systems satisfying those hypotheses.

## What the two thresholds measure

On the source formula a cubic proof accumulates the product of the individual clause pass indicators, using two premises per conjunction. Its final zero identity is equivalent to source unsatisfiability. On the native prints the directed guard pairs and the closing rows give a quadratic system with exactly the same existential feasibility. The same product proof now has bottom degree two. The known affine lower bound on those prints makes this exact. Syntactic resolution over bounded-degree polynomial equations remains exponentially large at each fixed degree, including two, on all three inputs. Thus the change in degree threshold concerns semantic proofs and the actual variable representation. Checking the final identity of the short native proof is coNP-complete already on these guard compilations of arbitrary proper 3-CNFs. A polynomial-time rejection algorithm would have to account for that verification cost. [Native construction and verification cost](quadratic-guard-products-for-the-complete-native-gap.md) · [Fixed-prime syntactic bounds](polynomial-calculus-degree-on-both-full-five-row-gap-printers.md)

## Reproduction

    python3 -B experiments/check_boundary_avoidance_for_quadratic_semantic_gap_proofs.py

The program enumerates 77,824 subsets, verifies connected-component reduction, 16 exact product-measure inequalities, 18 fixed-size transfers and 150 disjoint pair/triple densities. It checks independence on genuine satisfying words for 1,224 retained monomials, including 696 with two sites in a common clause. Nine exact rational budget tests include \(q=2^{1200}\), where \(r\rho^2/32=2^{456}\). This last check is arithmetic at a symbolic size. The separately enumerated incidence fixtures have at most fifteen sites. [Exact checker](../experiments/check_boundary_avoidance_for_quadratic_semantic_gap_proofs.py)
