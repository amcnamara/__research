# Support of a projective witness score across shared variables

Let \(N\) named Boolean variables have independent activities uniform on the \(K=q+1\) projective points \((1,z),(0,1)\) of \(\mathbb F_q^2\), where \(q\) is a power of two. Write \(\theta=q/K\). The scalar is
\[
Z_F(u)=\sum_{x:F(x)}\prod_i u_i(x_i).
\]
Its support probability is the error rate of returning the field element zero on every activity. We allow free names, repeated rows and any signed CNF of width at most three. Delete tautologies and repeated literals inside a row. An empty clause gives zero with certainty. The earlier uniform bound for arbitrary incidence is \(\exp[-N/(5K^6)]\). The results below identify broader classes on which the cube-root or a higher field scale suffices for the zero scorer. [Uniform bound and bounded-occurrence hardness](typical-zero-scores-and-ternary-path-padding-for-three-cnf.md)

## Fractional matchings of clause scopes

Let \(A\) be the number of names appearing in the simplified rows. For any nonnegative weights \(x_e\) on rows with \(\sum_{e\ni v}x_e\le1\) at every name,
\[
 \Pr(Z_F\ne0)\ \le\ \theta^{N-A}\prod_e(1-K^{-|e|})^{x_e}.                 \tag{1}
\]
One projective point pins a site to each prescribed Boolean value. Pinning a whole row to its forbidden word kills every term in \(Z_F\). For \(x_e>0\) write \(f_e\) for the indicator of avoiding those pins. The survival event on the active names has indicator at most \(\prod_{e:x_e>0} f_e^{x_e}\). Integrate one independent activity at a time. Generalized Hölder with exponents \(1/x_e\) on its incident rows, filling any slack with the constant one, replaces each incident function by its conditional mean raised to \(x_e\). Repeating over all names gives \(\prod_e(\mathbb E f_e)^{x_e}\). Each free name independently contributes a factor \(u_i(0)+u_i(1)\), which is nonzero with probability \(\theta\). This proves (1). The product-measure inequality is due to Finner. [Finner, *The Annals of Probability* (1992)](https://doi.org/10.1214/aop/1176989534)

For maximum occurrence \(\Delta\ge1\) there is a packing of weight at least \(A/(1+2\Delta)\). Give a row preliminary weight \(a_e=\sum_{u\in e}1/d_u\), where \(d_u\) counts occurrences. Its total over rows is \(A\). At a site \(v\) the load is at most \(1+2d_v\), as its own contributions sum to one and each incident row has at most two other names. Divide by \(1+2\Delta\) in (1) to obtain
\[
 \Pr(Z_F\ne0)\le \theta^{N-A}(1-K^{-3})^{A/(1+2\Delta)}
 \le \exp[-N/((1+2\Delta)K^3)].                                      \tag{2}
\]
The packing constant from \(A,\Delta\) is sharp. A star of \(\Delta\) triples with distinct private pairs has \(2\Delta+1\) names and maximum fractional matching weight one. Its actual survival probability is evaluated below.

In particular, any family whose scopes have fractional matching weight at least \(\alpha N\) admits the bound \(\exp[-\alpha N/K^3]\), even as its maximum occurrence grows. Every regular ternary scope system on all \(N\) sites has weight \(N/3\), by giving each row weight \(1/\Delta\). Returning zero on those formulas is at least two-thirds correct for \(N\ge3K^3\log 3\), with no upper bound on the common degree. The same argument works if a spanning subcollection already has such a packing.

## Separating shared variables

Choose \(h\) names \(S\). Delete them from the graph joining sites that occur in a common row. Let \(c\) be the number of remaining connected components, including isolated named sites. For each Boolean word \(b\) on \(S\), let \(U_b\) bound the support of \(F|_{S=b}\) on the remaining activities. Then
\[
 \Pr(Z_F\ne0)\le\min\{1,\theta^h\sum_b U_b\}
            \le\min\{1,(2\theta)^h\theta^c\}                         \tag{3}
\]
when \(U_b\) is taken to be the true conditional support or its component bound. Indeed the term from \(b\) requires that each of its \(h\) activity factors be nonzero and that its remaining scalar survive. These requirements use disjoint sites. For each \(b\), the remaining scalar is a product over components, with possible zero from an all-\(S\) clause. For a component with at least one name, fix every activity except one. Its final scalar is linear in that site's activity and therefore survives with probability at most \(\theta\). Independence of components proves (3). One can instead use (1) separately inside each component and take the better bound there. For instance, if every assignment leaves maximum occurrence at most \(\Delta\ge1\), then (2) gives
\[
 \Pr(Z_F\ne0)\le (2\theta)^h\exp[-(N-h)/((1+2\Delta)K^3)].
\]
These tests account for every remaining name, including names in rows satisfied by \(b\).

There is a two-sided estimate when cancellations between different \(b\)'s matter. Given the outside activities, call a boundary assignment live if its conditional score is nonzero and its all-\(S\) clauses hold. Let \(L\) be the probability of at least one live assignment. For \(h\ge1\),
\[
 \theta^h L\ \le\ \Pr(Z_F\ne0)\ \le\ \theta L.                           \tag{4}
\]
Indeed, the table of conditional scores is a tensor on \(h\) binary indices. For any nonzero tensor, one random site contraction leaves the remaining tensor nonzero with probability at least \(\theta\). Select a nonzero pair of entries along that site and use the one-site linear-form bound on its single kernel point. Iterate, conditioning on each surviving partial contraction. For the upper bound integrate the last activity, which has survival at most \(\theta\). To obtain \(L\), keep just the subset of allowed \(b\)'s for each component and intersect the subsets. Counting independent component outcomes this way uses at most \(2^{2^h}\) states, regardless of \(q\). For \(h=1\) the probability is exact. For \(h=o(K)\) the ratio of the bounds tends to one whenever \(L>0\).

There is also an exact support algorithm. In a component \(C\), enumerate its \(K^{|C|}\) local activities. Each activity produces a vector of \(2^h\) conditional scores \(v_C(b)\), by local Boolean enumeration. Count these vectors up to a common nonzero field multiplier and discard zero vectors. Start with the indicator of the \(b\)'s satisfying the clauses on \(S\). Multiply the component tables coordinatewise and aggregate their integer multiplicities by projective class after each multiplication. A lost scalar multiplier cannot change the final nonzero test. Finally enumerate the \(K^h\) hub activities, weight coordinate \(b\) by its true hub monomial, and test the resulting field sum. Divide the surviving multiplicity by \(K^N\). Each activity assignment enters exactly once up to its recorded multiplicity. There are at most \((q^{2^h}-1)/(q-1)\) nonzero boundary classes. For fixed \(h\) and fixed maximum component size the procedure runs in polynomial time in the input length and \(q\), including the \(O(N\log K)\)-bit multiplicities. This computes an ensemble probability; evaluation on a given activity is a separate operation. [Exact counter](../experiments/field_score_support_after_separating_variables.py)

## Exact signed star

Take \(m\ge1\) proper clauses sharing one hub, with two fresh sites per clause. Let \(a\) be the number of hub literals true at hub value one. Independently of every private sign,
\[
 \Pr(Z_F\ne0)=
 \theta\left[\theta^{m+a}+\theta^{2m-a}-
             (1-3/K+3/K^2)^m\right].                                  \tag{5}
\]
To prove this, let \(U_i=u_i(0)+u_i(1)\) and let \(F_i\) denote the activity of the private bit that falsifies its literal. When the hub satisfies its literal the petal score is \(X=U_1U_2\). Otherwise the score is \(Y=U_1U_2-F_1F_2\). The change of projective coordinates \(u_i\mapsto(U_i,F_i)\) is invertible. Thus \(X\) survives with probability \(\theta^2\), and \(Y\) survives with probability \(\theta\), since for each first point the second point meets exactly one kernel of this nondegenerate bilinear form. Both vanish precisely when one \(U\) coordinate and the opposite \(F\) coordinate vanish, with probability \(2/K^2\). Inclusion-exclusion gives joint survival \(1-3/K+3/K^2\). Multiply the probabilities on independent petals. Conditional on the two hub slices, integrating its last activity gives survival \(\theta\) if either slice is nonzero and zero otherwise. This proves (5).

The support lies between \(\theta^{m+\min(a,m-a)+1}\) and twice that quantity. On this family the zero scorer thus succeeds with probability tending to one whenever \(m/K\to\infty\), including fields much larger than \(m^{1/3}\). If \(K\to\infty,\ m/K\to t\) and \(a/m\to s\), the limiting support is \(e^{-(1+s)t}+e^{-(2-s)t}-e^{-3t}\). The star demonstrates why the size of the largest packing alone need not predict the field scale on a particular input. The subsequent graded packing argument establishes the unrestricted exponent \(1/3\). The exact constants for two-thirds agreement remain open. [Unrestricted cube-root bound](the-cube-root-field-threshold-at-unrestricted-clause-occurrence.md) [Finite field and separator checks](../experiments/check_field_score_support_after_separating_variables.py)
