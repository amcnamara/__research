# Independent soundness audit of the balanced-pivot reduction

The deterministic reduction in the [balanced-pivot working paper](balanced-pivot-threshold-working-paper.md) preserves the stated NO loss for every assignment to all exterior copies. It preserves perfect satisfiability on YES. At fifteen occurrences of either sign, the integer multiplicities and a bank of **100,000** clones per exterior variable already give NO loss greater than \(0.0937554\), above the strict cutoff \(3/32=0.09375\). A smaller eight-clause control shows why the bank size matters. At the minimum feasible size of 60, its optimized printed loss falls below the cutoff. This control starts at the balanced-row step of the reduction.

## Reconstructing the printed proof coordinates

Use Feige's gap source with three distinct variables in each clause and five clauses per variable. Håstad's \(F3S^\delta(u)\) chooses a noise level from a finite schedule and runs \(3S^\epsilon(u)\). In the latter test the set \(U\) contains one designated variable from each of \(u\) sampled clauses, \(W\) contains all their variables and \(H\) is their conjunction. The left function \(f\) and the first right function \(g\) have independent uniform truth tables. The second right function is the complement of \(g\) at inputs where \(f(y|_U)\) evaluates false. At the other inputs it complements \(g\) independently with probability \(\epsilon\). Rejection means all three signed answers were false. Here false is \(+1\) in the source convention. Lemmas 3.2 and 6.13 allow \(u\) arbitrarily large after fixing the desired soundness \(7/8+\eta\). Lemma 6.12 supplies completeness one. [Feige, JACM 45 (1998), Proposition 2.1.2](https://courses.cs.duke.edu/cps296.2/spring07/papers/p634-feige.pdf) · [Håstad, JACM 48 (2001), §§2.5, 3 and 6](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf)

Represent a truth table by the subset where it is true. For fixed \(W,H\), write \(S\) for the satisfying inputs of \(H\). Take the lesser bit mask of \(g\cap S\) and \(S\setminus g\). Read that full table from the original proof for \(W\), reversing its sign in the second case. The stored address is the pair of \(W\) and the selected full mask. Identical addresses still share a bit when two different clause conjunctions select them. Thus every word on the accessed coordinates extends by arbitrary bits to a single standard written proof. Folding on \(U\) uses its entire input cube as \(S\). This implements Håstad's definitions 2.31 and 2.33 and their simultaneous form. [Source definitions, pp. 810–811](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=13)

Take more than \(\binom u2/\eta\) equal disjoint copies of the gap formula and choose \(2^{-2^u}\le\eta\). Dropping tests with a repeated copy costs at most \(\eta\) failed mass. On the retained tests \(|U|=u\), \(|W|=3u\), and the tables on the two shores are disjoint. Each \(U\)-assignment has positive fiber size \(b_x\) in \(S\), and \(|S|=7^u\). For given noise \(\epsilon\), the exact probabilities of the two right reads sharing an address with equal or opposite signs are
\[
  2^{-2^u}(1-\epsilon)^{7^u},\qquad
  \prod_{x\in\{0,1\}^U}\frac{1+\epsilon^{b_x}}2 .
\]
Equal signs require \(f\) true everywhere and no noise flips in \(S\). Opposite signs require flips throughout every fiber where \(f\) is true. The other fibers are already complemented. Delete both collisions. The first event costs at most \(\eta\) in failed mass, and the second always satisfies the clause.

At the fixed parameters there are constantly many inner atoms per ordered choice of clauses and designated variables. Approximate the inner distribution on its support with a common denominator and total variation at most \(\eta\), for example by floors and largest remainders before deleting the exceptional atoms. The outer choices have equal probability and their number is polynomial. Enumerating literal rows with those integer multiplicities preserves the perfect proof. The NO failed mass loses at most three further \(\eta\)'s beyond the original soundness error. Division by the surviving mass gives a proper-row NO fraction at least \(1/8-4\eta\).

## Charging arbitrary words on the copies

If \(M_0\) proper rows survive, let \(L\) sum absolute sign imbalances at old pivots. Protect every more frequent sign and choose fair independent exterior bits. Two distinct exterior names in each row give expected loss \((M_0-L)/8\), hence \(L\le32\eta M_0\) on NO. Delete the surplus \(L\) rows. The new NO loss is at least \((1/8-36\eta)M_0\) even before dividing by the smaller row count. A surviving pivot \(v\) now has \(k_v>0\) rows on either side. For sufficiently small \(\eta\) the empty case is confined to YES and may use a fixed perfect star.

Fix every bit in every \(K\)-copy bank. For each **old** exterior name choose one random bank index independently and use its bit at every occurrence of that name. Let \(\alpha_v,\beta_v\) be the mean row-critical probabilities on the two sides. Critical means that both exterior literals fail. Each row reads distinct old names, so its probability is the product of its two signed marginal probabilities. One deterministic old pivot value achieves the smaller of these two expected side costs. The NO assertion holds on every realization of the old exterior bits, so with \(w_v=k_v/\sum k_v\),
\[
   \sum_v w_v\min(\alpha_v,\beta_v)\ \ge\ 1/4-72\eta .
\]
This step permits arbitrarily aligned, nonconstant and unequal clone banks. It makes no assumption about independence of different rows in an old word.

In the next experiment, the \(n\) row choices from either side and all \(4n\) slot indices are mutually independent. At the fixed bank word the two critical counts are independent binomials with parameters \(\alpha_v,\beta_v\). A fresh pivot can optimize separately on every sampled star. Its expected fraction of failed rows is at least \(h_n(\min(\alpha_v,\beta_v))\), where \(h_n(p)=\mathbb E\min(X_n,Y_n)/(2n)\) for independent \(\operatorname{Bin}(n,p)\) counts.

Here is a finite derivative calculation for the needed Jensen inequality. Differentiate one of the \(2n\) Bernoulli inputs. Changing its outcome from zero to one increases the minimum exactly when its side's other \(n-1\) counts are strictly smaller than the opposite side's \(n\) counts. Separate the opposite side's last input and use symmetry of \(X_{n-1},Y_{n-1}\). Writing \(T_m(p)=\Pr[X_m=Y_m]\) gives
\[
 h'_n(p)=\frac{1-(1-2p)T_{n-1}(p)}2,\qquad
 T_m(p)=4^{-m}\sum_{j=0}^m {2j\choose j}{2m-2j\choose m-j}(1-2p)^{2j}.
\]
For the second identity, integrate the characteristic function of the count difference over a period. It is \((\cos^2(t/2)+(1-2p)^2\sin^2(t/2))^m\). The mean of each binomial term is the displayed coefficient, by the even sine and cosine power integral. All coefficients are positive. Hence \((1-2p)T_{n-1}(p)\) decreases and \(h_n\) is convex. The first identity also gives monotonicity everywhere and \(h_n'\le1/2\) for \(p\le1/2\). Jensen and the preceding old-word bound give expected optimized fraction at least \(h_n(1/4)-36\eta\).

## The cost of distinct indices and integer multiplicities

Couple iid slot indices to a uniform ordered injection. Take the proposed index if unused and otherwise replace it by a uniformly random unused one. At slot \(j+1\) the replacement probability is \(j/K\). Conditional on replacement, the old and new indices form a uniform ordered pair of distinct indices. This follows from permutation symmetry before consulting any bank bits. A signed literal at a name with \(s\) one-bits therefore changes from false to true with conditional probability \(s(K-s)/(K(K-1))\), for either literal sign.

For each fixed pivot value, its loss can fall by at most the number of exterior literals changing from false to true. The same bound holds after minimizing over pivot values by taking the minimizer of the repaired star. Sum the directed probabilities and divide by \(2n\). The downward error from drawing all slot indices distinctly is at most
\[
 \frac{1}{2n}\sum_{j=0}^{4n-1}\frac{j}{K}\frac{K}{4(K-1)}
 =\frac{4n-1}{4(K-1)} .
\]
Independently, the working paper's total variation bound \(\binom{4n}{2}/K\) holds by coupling up to the first collision. Both comparisons apply individually to every full clone assignment. Enumerating all ordered injections produces precisely the repaired experiment.

Let \(M=2\sum_v k_v\), \(C=\lceil M^{2n-1}/\eta\rceil\). Each of the \(k_v^{2n}\) ordered menus and each injection at \(v\) gets \(\lceil C/k_v^{2n-1}\rceil\) fresh pivots. Before the common injection factor the number of these pivots lies in \([Ck_v,(1+\eta)Ck_v]\). Nonnegativity therefore gives the following explicit lower bound on every printed-word loss fraction whenever its numerator is positive,
\[
   \frac{h_n(1/4)-36\eta-(4n-1)/(4(K-1))}{1+\eta}.
\]
The number of emitted rows is \(O_{n,K,\eta}(M^{2n})\). On YES, copying the old exterior bits and giving each new pivot its old value satisfies every literal row. This lift works for every menu, index injection and repeated pivot.

With \(n=15,\eta=2^{-25}\), the exact value \(h_{15}(1/4)=27065987806868645/288230376151711744\) makes the last bound greater than \(3/32+54/10^7\) at \(K=100000\). At the paper's larger bank its original \(74\eta\) charge leaves more than \(1518/10^7\) above \(3/32\). The independently recomputed maximum for total pivot degree at most 29 is \(194769825489094721/2089670227099910144<3/32\), attained at the splits \(14,15\) and \(15,14\). The all-sign algorithm uses separate fair exterior bits and conditional expectation as stated in the paper.

## Eight balanced rows distinguish the two bank sizes

Use two exterior names \(x,y\). A row has a signed pivot and one specified forbidden exterior corner. The first pivot has the corner \(00\) once on each sign. The second has corners \(01,10,11\) once each on either sign. Every old exterior word makes exactly one critical row of each sign at precisely one pivot, for optimized loss \(1/8\). Original pivot weights are \(1:3\).

First take \(n=1,K=4\). If both banks have their only one at the same index, any four-index injection uses it exactly once. One of the two row corners is \(00\), the other is nonzero. The first pivot can protect its sole critical row, and each menu at the second has at most one critical row. Thus the entire emitted formula is satisfiable on this nonconstant clone word. With \(C=80\), direct literal minimization on all 256 clone words finds precisely the four choices of that common index. A separate satisfiable input with the same multiplicities lifts to zero loss on all 15,504 emitted rows.

For \(n=15,K=60\), mark the same thirty indices in both banks. Under a uniform injection the resulting binary slot pattern is uniform at weight thirty. If \(a,b\) pairs on the two sides are zero pairs, put \(r=2n-a-b\). The number of patterns of weight \(t\) with these counts is
\[
 {n\choose a}{n\choose b}{r\choose t-r}2^{2r-t}
 \quad(r\le t\le 2r),
\]
and is zero outside that range. On this event the first pivot pays \(\min(a,b)\). At the second, every nonzero pair selects its matching forbidden row with probability \(1/3\), independently in every slot pair. It pays the expected minimum of independent \(\operatorname{Bin}(n-a,1/3)\) and \(\operatorname{Bin}(n-b,1/3)\) counts. Sum over \(a,b\), divide by \(2n\binom{4n}{t}\), and weight the two populations in ratio \(1:3\). The result at \(t=30\) is
\[
 \frac{983012548215340441476653501}{10486489485395897670553202808}
 =0.09374086052\ldots .
\]
For the actual integers, replace the ratio \(1:3\) by \(C:3^{30}\lceil C/3^{29}\rceil\), \(C=2^{112}\). The checker compares exact rationals and finds loss below \(3/32-9/10^6\). Thus merely having enough indices to form a star permits this failure on an old balanced optimum of \(1/8\). Whether this particular eight-row multiset occurs in the PCP image is a separate question.

## Independent reproduction and scope

Run \(\texttt{python3 experiments/check_literal_folded_rows_and_clone_soundness.py}\). The checker uses Python's standard library. It reconstructed 470,016 folded records at \(u=1,\epsilon=1/4\), covering 3,290,112 honest evaluations and 121 raw addresses shared across conjunctions. It compared 255 price derivatives, 464 sign splits, 7,104 directed repair probabilities, every clone word of the two-pivot control, and 150 finite bank-type costs by two counts. Larger fixed PCP parameters and clone banks are covered by the proof. [Independent checker](../experiments/check_literal_folded_rows_and_clone_soundness.py)

The reduction bounds the designated pivot degree and permits exterior variables shared among many stars. Its NO statement covers all full clone words. A polynomial-time bounded-error quantum constructor on every reduced YES instance would decide SAT by scoring the returned word. That constructor remains open. The independent audit confirms the working paper's theorem and supplies the literal-address convention, the smaller sufficient bank and the eight-row obstruction. [Working paper](balanced-pivot-threshold-working-paper.md) · [Reduction proof of record](gap-hardness-at-thirty-occurrences-on-the-repair-shore.md)
