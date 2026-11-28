# Refreshing one truth variable under three hard matchings

On a growing family of **connected, proper, linear, satisfiable** signed ternary formulas of maximum occurrence 3,072, the truth-variable heat bath from independent fair bits ever passes the native verifier through polynomial time with probability \(e^{-\Omega(n)}\). The full conditioned physical target passes with probability at least \(1-2^{-17m}\). Thus reporting any visited old word from polynomially many such runs and completing it microscopically costs exponential reverse second moment. Here \(n\) counts the old variables and \(m\) the printed old clauses. In a linear formula two distinct clauses share at most one variable. The obstruction holds in each original fixed homogeneous chart. [Three matching reduction and full target pass bound](the-first-path-bit-from-three-binary-matchings.md#evidence-probability-and-verified-generation)

## The actual update

Condition on the three perfect binary matchings applied directly to the unguarded old clauses. Let \(q\le2^{-89}\) be the odd-to-even odds in one homogeneous physical chart and \(e=q^4\). If \(d_j(x)\) literal positions are true in clause \(j\) then it has \(d_j(x)\) selections saving four ones and one choice selecting nothing. Padding is forced. After removing a common factor the old-word weight is therefore
\[
        W(x)=\prod_{j=1}^m(d_j(x)+e).
\]
Update one uniform variable by comparing these products over just its incident rows at its two values. This updates all truth copies consistently and sums all legal choice completions. It preserves the normalized \(W\) by detailed balance. The checker enumerated 3,200 legal three-round words on signed two-row controls, recovering 512 exact old-word weights. [Matching equations](the-first-path-bit-from-three-binary-matchings.md#the-three-matchings) · [Update and check](../experiments/truth_heat_bath_for_three_matchings.py)

A finite symmetric control prints two rows forbidding \(000\), one per one-bit corner and eight per two-bit corner on every unordered triple. The all-one corner is allowed. Its 29-row packet loses \((2,1,8,0)\) rows as the number of ones increases from zero to three. At density \(p\) independent bits have expected loss \(2-3p+24p^2-23p^3\) per packet. The values at \(1/2\) and \(2/3\) are \(29/8\) and \(104/27\). On the complete triples the exact heat bath projects to a birth-and-death chain on the number of ones. The literal checks recover all 592 tested adjacent conditional weight ratios. The following sparse construction preserves a barrier while keeping the clauses linear.

## A bounded-degree linear source

Take \(n\) a sufficiently large multiple of six. Independently permute its variables in each of \(d=3070\) layers and group consecutive entries in triples. The first 264 layers print \((a,b,c)\) and all the others print \((\neg a,\neg b,c)\) in permutation order. There are \(M=dn/3\) rows before thinning. Reserve the following positive backbone. On a cycle of \(2n/3\) vertices add its diametric matching. Its \(n\) edges name the variables. Print the triple of incident edges at each vertex. These backbone rows are proper and linear, their incidence graph is connected, and every variable occurs exactly twice. Process the random rows in order, dropping a row whenever one of its unordered pairs has already appeared, including in the reserved backbone.

The expected number of drops is bounded independently of \(n\). In one random layer each specific unordered pair occurs with probability \(2/(n-1)\), and each layer contains \(n\) pairs. The backbone contains \(2n\) pairs. Summing pair intersections over pairs of distinct layers and between each layer and the backbone costs \(O(d^2+d)\). Therefore with probability tending to one the total drops are at most \(M/100000\). The resulting formula is simple, linear and connected, has all degrees between two and 3,072, and is satisfied by all ones. Its clause count satisfies
\[
         (1-10^{-5})M\le m\le(1+2/d)M.
\]

Write \(F\) for actual loss and \(H=\sum_{d_j>0}\log_2(d_j+e)\) for the selection multiplicity at satisfied clauses, so that \(W=e^F2^H\). On the unthinned random list two simultaneous properties hold with probability \(1-e^{-\Omega(n)}\).

1. Every word of density \(p\le2/3\) loses at least \(0.06265M\) rows.
2. Every word of density \(16/25\le p\le33/50\) loses at least \(0.1257M\) rows. Its sum of \([d_j=2]+(8/5)[d_j=3]\) is at most \(0.57M\).

Here are details and a rational certificate for these uniform statements. Fix a word of density \(p\). Within one permutation layer its literal input bits have the law of independent Bernoulli \(p\) slots conditioned on their total being \(np\). This conditioning costs at most \(n+1\), since \(np\) is a binomial mode. Before conditioning, all triples in all layers are independent. Their mean failure probability is
\[
 g(p)=w(1-p)^3+(1-w)p^2(1-p),\qquad w=264/3070.
\]
Exponential Markov and concavity of \(\log(1-g+gz)\) as a function of \(g\), for \(0<z<1\), bound the probability of at most \(uM\) failures by \(\exp[-M D(u\Vert g(p))]\) for \(u<g(p)\). The divergence uses natural logarithms. Restore the \((n+1)^d\) factor and union-bound over at most \(\exp(nh(p))\) words at that density.

For \(u<g<1/2\), Taylor's theorem in \(u\) gives \(D(u\Vert g)\ge(g-u)^2/[2g(1-g)]\), an increasing lower bound in \(g\). The binary entropy satisfies \(h(p)\le\min(0.694,0.155+1.792p)\) by its maximum and its tangent at \(1/7\). Split each stated density interval into 1,024 equal closed parts \([l,v]\). Use \(g\ge w(1-v)^3+(1-w)l^2(1-v)\) and the entropy upper bound at \(v\). Exact rational substitution gives \((d/3)D-h(p)>0.0131\) for the first test and \(>0.0341\) for the second. The polynomial cost from conditioning and the number of densities is absorbed for fixed \(d\).

For the second property's multiplicity bound the unconditional mean per row of the displayed proxy is
\[
 w[3p^2(1-p)+(8/5)p^3]+
 (1-w)[(1-p)^3+2p^2(1-p)+(8/5)p(1-p)^2].
\]
It is below \(0.51\) on the same shell by the rational intervals. The independent proxy summands lie in \([0,8/5]\). Hoeffding's bound at \(0.57M\), the conditioning factor and a union bound over all \(2^n\) words give exponential confidence. The natural-log exponent remaining after the union exceeds \(2n\) before the polynomial factor. [Constructor, rational inequalities and finite incidence checks](../experiments/linear_truth_barrier.py)

Choose any resulting good formula. Random generation has probability tending to one of giving such a formula, which supplies a family at every sufficiently large permitted size. The proof establishes these properties over all words. The constructor directly checks the pair restrictions and the number of deletions. Certifying the loss profile of a particular large random draw is a separate task.

## Crossing probability from fair

After thinning, a word of density at most \(2/3\) still has \(F\ge(0.06265-10^{-5})M>m/16\). On the density shell \([16/25,33/50]\), \(F\ge(0.1257-10^{-5})M\) and \(H<0.572M\). For the latter bound, \(\log_2(d_j+e)\le\log_2 d_j+2e\) for positive \(d_j\), and \(\log_2 3<8/5\). Add the at most \(2M/d\) backbone rows to the multiplicity proxy and discard any deleted positive contributions.

For independent fair initial bits, except with probability \(e^{-\Omega(n)}\), the density is below \(16/25\),
\[
 F\le(1/8+1/200000)m,\qquad H\ge0.55m.
\]
Every proper triple fails with probability \(1/8\). Its expected lower proxy \([d_j=2]+(3/2)[d_j=3]\) is \(9/16\), and \(\log_2 3>3/2\). Bounded differences applies to each sum because flipping one old variable touches at most 3,072 triples. For every such initial word \(x\) and every shell word \(z\), substitution of the preceding bounds gives
\[
                 W(z)/W(x)\le 2^{-0.19M}.
\]
The checker obtains more than 0.19286 bits per unthinned clause using \(-\log_2e\ge356\). This comparison includes the actual clause-selection multiplicities throughout.

Let \(I\) be this set of typical initial words, \(B\) the shell, and \(K\) any transition kernel preserving the homogeneous old-word law. Pointwise, the fair initial subdistribution on \(I\) is bounded by \(W/(2^n\min_I W)\), an invariant measure. Thus its mass on \(B\) after any number of updates is at most \(|B|2^{-n}2^{-0.19M}\le2^{-0.19M}\). This remains true for a prescribed sequence of kernels with the same invariant law. Every path from \(I\) to a pass must visit \(B\) if each step changes at most \(\lfloor n/64\rfloor\) truth variables, since the shell has width \(1/50\). A union bound through time \(T\) gives
\[
 \Pr_{\rm fair}(\text{ever pass by }T)\le e^{-\Omega(n)}+(T+1)2^{-0.19M}.
\]
This includes the specified single-variable heat bath, arbitrary fixed original strengths, polynomial fair restarts and any choice of a visited word. The full physical target pass comparison then gives the claimed moment bound by Cauchy–Schwarz on the passing event. The initialization here is on old truth variables, after the matching constraints have already been enforced.

## A positive control from every initialization

For any proper signed-unate source, gauge the variables so that all their occurrences are positive. Let \(D\) be maximum occurrence. Color the clause intersection graph in \(\chi\le3(D-1)+1\) classes of disjoint clauses. For \(T\) discrete random single-variable updates put
\[
 u=e/(1+2e),\qquad p_T=u+(1-u)(1-3/n)^T.
\]
At any clause's last update, if the other literals are false, setting the updated variable true gets odds at least \((1+e)/e\). All other incident factors are nondecreasing in that variable. If another literal is already true, the clause passes. After conditioning on the independent update schedule, any fixed set of disjoint touched clauses has joint probability of failure at most \(u\) to their number. Process their distinct last updates chronologically. For \(j\) disjoint clauses the probability that all are untouched is \((1-3j/n)^T\le(1-3/n)^{jT}\). Expanding the product of \(u+(1-u)[\text{untouched}]\) over a disjoint set gives joint failure probability at most \(p_T^j\).

Consequently each color class's failure-count moment generating function is bounded by that for independent Bernoulli \(p_T\) trials of the same size. Hölder across the \(\chi\) classes and optimization of the exponential parameter give
\[
          \Pr(F\ge m/16)\le \exp[-mD(1/16\Vert p_T)/\chi]
            \qquad (p_T<1/16).
\]
At \(T=\lceil n\log(32)/3\rceil\) this proves exponentially likely passage for bounded \(D\), from every initial word, at all original strengths. The same reasoning on clauses all of whose variables have a single polarity allows arbitrary mixed signs elsewhere. If at most \(m/64\) clauses touch a variable used in both signs, reaching \(m/16\) total failures requires at least \(3m/64\) failures among the pure clauses, still exponentially unlikely at the same time. The last-update argument was supplied by the research supervisor. Exact six-bit transition recursions check 24 joint-failure probabilities under disparate initializations. [Finite controls](../experiments/truth_heat_bath_for_three_matchings.py)
