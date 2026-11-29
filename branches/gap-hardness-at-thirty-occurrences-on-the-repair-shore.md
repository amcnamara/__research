# Gap hardness at thirty occurrences on the repair shore

For every fixed \(\varepsilon>0\) and positive integer \(n\), there is a deterministic polynomial-time reduction from SAT to signed proper ternary clauses with a designated set of pivots. Every clause has one pivot. Each pivot occurs \(n\) times with each sign, and all its \(4n\) exterior sites are distinct. YES gives a perfect word. On NO **every** word has loss fraction at least
\[
 h_n(1/4)-\varepsilon,\qquad
 h_n(p)=\frac{1}{2n}\mathbb E\min\{\operatorname{Bin}(n,p),\operatorname{Bin}'(n,p)\}
\]
with independent binomials. Every signing in this class admits a polynomial-time word of loss fraction at most \(h_n(1/4)\), by conditional expectation on the designated shore. Thus even under perfect completeness this bound is an optimal promise threshold up to any fixed additive error, in the sense of a many-one NP-hardness reduction. [All-sign word constructor](independent-site-repair-of-the-mixed-clause-gram.md) · [Extremal scopes](the-extremal-loss-of-repair-stars-with-shared-exteriors.md)

At \(n=15\), \(h_{15}(1/4)=27065987806868645/288230376151711744>3/32\). The strict original verifier therefore already carries the complete SAT promise with **30 occurrences per pivot**. Through 29 designated occurrences its deterministic all-sign word passes. The degree bound applies to the pivot shore. A uniform bounded-error quantum constructor of passing words on every such YES input, followed by literal verification, would put SAT in BQP. Under the external premise \(P=\mathrm{BQP}\), **that additional constructor** would imply \(P=NP\). The proof here establishes the reduction and the sharp restricted target. It leaves the constructor at 30 open.

## One pivot query and two exterior queries

Fix a small rational error \(\eta>0\). Start from Feige's proper gap Max-3SAT-5 source. Apply Håstad's perfect-completeness test \(F3S^\delta(u)\) at soundness at most \(7/8+\eta\). Its test \(3S\) reads one folded entry on \(U\) and two conditioned and folded entries on \(W\), rejecting precisely the all-false triple of signed answers. The repetition parameter \(u\) can be increased at fixed target error by exponential parallel repetition and the test's soundness implication. Choose \(2^{-2^u}\le\eta\). Both regularity and three distinct variables per starting clause are preserved when taking disjoint copies. [Feige, Proposition 2.1.2](https://courses.cs.duke.edu/cps296.2/spring07/papers/p634-feige.pdf) · [Håstad, Lemmas 3.2, 6.6 and 6.13 and Theorem 6.5](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf)

Before running the test take at least \(\binom u2/\eta+1\) disjoint copies of the starting formula. The gap and perfect completeness are preserved. Drop tests whose \(u\) sampled clauses come from nondistinct copies, with probability at most \(\eta\). Then \(|U|=u,\ |W|=3u\), so the two query shores are disjoint even as written proof tables. Every assignment to the retained proof coordinates extends to an assignment to the original tables. As the \(u\) clauses are disjoint proper triples, their satisfying \(W\)-assignments project onto every \(U\)-assignment.

Conditioning identifies \(W\)-functions by their restrictions to the \(h\)-satisfying assignments. Folding pairs a restriction with its complement. If both exterior queries give the same proof name with opposite signs, the row always passes. If they give that name with equal signs, the two restrictions coincide. In the test, at every \(y\) for which \(f(y|_U)=+1\), one has \(g_2(y)=-g_1(y)\). Equality of restrictions consequently requires the uniform \(f\) to equal \(-1\) at all \(2^u\) inputs, a probability at most \(2^{-2^u}\). Drop both types of collisions. Only the equal-sign type can remove any failed mass. For fixed \(u,\delta\) there are constantly many inner choices per ordered outer tuple. Round their distributions to a common fixed denominator on their existing support within total variation \(\eta\), retaining every perfect proof. Enumerating the resulting multiplicities takes polynomial time, including the uniform outer choices. The NO failed mass before renormalizing is at least \(1/8-4\eta\). Dividing by the retained mass gives at least the same bound. We now have ordinary unweighted proper rows \((v,a,b)\) with pivot \(v\) in a separate shore.

## Balance the two signs

Let \(M_0\) be the number of proper rows, \(d_v^+,d_v^-\) the pivot multiplicities and \(L=\sum_v|d_v^+-d_v^-|\). Setting each pivot to protect its more frequent sign and sampling the exterior fairly gives mean loss \((M_0-L)/8\). On NO it follows that \(L\le32\eta M_0\). Delete this many occurrences by trimming only the surplus sign at each pivot. Write \(k_v\) for the retained number of rows on each side, \(M=2\sum_v k_v\). For every remaining word the trimmed loss is at least the untrimmed minimum minus \(L\). The NO minimum fraction is at least \(1/8-36\eta\), and a perfect word stays perfect. If no rows survive, the input is YES for the small errors in use and can map to a fixed perfect balanced star.

Give each exterior name an arbitrary Bernoulli probability, independently across names. In a row call its two exterior literals **critical** when both are false. Write \(\alpha_v,\beta_v\) for the mean critical probabilities among the \(k_v\) rows of the positive and negative signs. Distinct exterior names within a row ensure the two literal probabilities multiply. Choose the old pivots to minimize the expected loss against these exterior marginals. Since every deterministic word pays the NO lower bound, so does the resulting product experiment. With \(c_v=\min(\alpha_v,\beta_v)\), this gives
\[
                   \frac{\sum_v k_v c_v}{\sum_v k_v}\ \ge\ 1/4-72\eta .
\]
The exterior marginals can in particular be the empirical frequencies of an arbitrary assignment to cloned variables.

## The convex price of balanced sampling

The function \(h_n\) is increasing, convex and 1-Lipschitz on \([0,1]\). Common uniform coins give monotonicity and the Lipschitz bound by charging one for each changed Bernoulli input. For convexity take the difference \(D=X-Y\) of two independent binomials of parameter \(p\) and write \(q=p(1-p)\). Then
\[
 h_n(p)=p/2-\mathbb E|D|/(4n),\qquad
 \mathbb E|D|=\frac1\pi\int_0^\pi
      \frac{1-[1-2q(1-\cos t)]^n}{1-\cos t}\,dt .
\]
The integral follows by summing the finite geometric series for \(\big|\sum_{j=0}^{|D|-1}e^{ijt}\big|^2\), whose mean is \(|D|\), and using the characteristic function of \(D\). For fixed \(t\), the numerator is increasing concave in \(q\in[0,1/4]\) because its powered base lies in \([0,1]\). The composition with concave \(p(1-p)\) is concave. This proves convexity of \(h_n\), including the endpoints by continuity.

Choose an old pivot with weights proportional to \(k_v\). Draw \(n\) positive rows and \(n\) negative rows independently with replacement from its two lists. In each of the exterior slots independently sample a clone from the corresponding exterior name. At a fixed assignment to all clones, the two numbers of critical rows are independent binomials at \(\alpha_v,\beta_v\). A fresh pivot optimizes between the two counts and pays their minimum. Its normalized expected loss is at least \(h_n(c_v)\) by stochastic monotonicity. Convexity, the preceding weighted inequality and Lipschitz continuity give an overall normalized minimum loss of at least \(h_n(1/4)-72\eta\).

## Deterministic ordinary rows

Make \(K\) copies of each exterior name, with \(K\ge4n\) and \(\binom{4n}{2}/K\le\eta\). For each ordered choice of \(2n\) old rows use all injections of their \(4n\) exterior positions into the \(K\) clone indices. The normalized price differs from independent sampling by at most \(\eta\), since their total-variation distance is at most the collision probability. This comparison holds for every fixed full clone assignment. Every new star uses distinct exterior names, even when one old row was selected many times. Each ordered row choice and each injection get a private pivot.

To preserve the intended weight of an old pivot in an unweighted output, set \(C=\lceil M^{2n-1}/\eta\rceil\). Use \(\lceil C/k_v^{2n-1}\rceil\) independent copies of each indexed star at \(v\). Before the common injection factor, the total multiplicity at this pivot is between \(Ck_v\) and \((1+\eta)Ck_v\). The normalized NO cost is consequently at least \(h_n(1/4)-74\eta\). There are \(O_{n,\eta}(M^{2n})\) output stars. The construction enumerates them without solving the input. Given a perfect old word, copy each exterior bit and give every fresh pivot the value of its old pivot. All clauses pass. Choosing \(\eta\) sufficiently small proves the claimed arbitrary fixed error.

Each direct native printer has minimum private completion equal to the literal old loss for every fixed old word, at either anchor value. A perfect word lifts to a complete native witness, and any native word on NO incurs at least the certified number of old failures. The two encodings contain 19 and 25 literal microscopic rows per old clause. The passing threshold here uses the original old-clause count. [Native loss transfer](local-degree-transfer-for-five-row-source-loss.md)

For example, with \(\eta=2^{-25}\) even a total charge of \(100\eta\) leaves more than \(0.00005337\) above \(\tfrac3{32}(1+1/960)\). This permits a positive fraction of additional perfectly completable paired clauses. The program enumerates unweighted signed star sections and the checks exercise smaller complete compilations, 65,968 folded-query cases, all 945 convexity comparisons, 12,544 trimming comparisons and 20,064 microscopic row scores including actual degree-30 pivots. The full PCP size and the required large clone family are controlled by the reduction. [Compiler](../experiments/balanced_pivot_degree_reduction.py) · [Exact controls](../experiments/check_balanced_pivot_degree_reduction.py)
