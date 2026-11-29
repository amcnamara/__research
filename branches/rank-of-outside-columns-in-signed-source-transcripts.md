# Outside-column rank and adaptive queries to printed source bits

Let a set of ternary parity rows meet at least \(15/8\) times as many variables as rows, and let its incidence graph have girth greater than eight. For a set of \(t\) queried sites, suppose this expansion holds on the union of the rows actually used to derive the supported parities. The rank of those parities is at most \(8t/15\). Consequently any positive atom of their uniform affine marginal has mass at most \(2^{-7t/15}\). Applied to a degree-\(2k\) feasible source pseudoexpectation with these marginals, this gives at least \(2^{7(k-d)/15}\) leaves for a refutation tree querying named printed bits and using degree-\(2d\) sum-of-squares refutations at the leaves.

## Two levels of local recovery

Let \(B\) be a binary matrix with \(o\) columns. Each row contains at most three ones, each column at least two, and the bipartite incidence graph has girth greater than eight. Then

\[
                    \operatorname{rank}_{2} B \ \ge\ \frac{3626}{6435}\,o .
\]

Take a uniform word in \(\ker B\) and expose its coordinates by independent uniform priorities in \([0,1]\), lowest first. Fix the order for the entropy chain rule. A coordinate determined by earlier bits has zero conditional entropy, and every other coordinate costs at most one bit. Averaging the number of recoverable coordinates over orders therefore lower-bounds the rank. Random orders have also been used to bound code rates from disjoint local recovering sets. Here the girth permits a second recovery at each child. [Tamo and Barg, *Bounds on Locally Recoverable Codes with Multiple Recovering Sets*](https://arxiv.org/abs/1402.0916)

For each root column choose two incident rows. At each child column of either row, choose one incident row other than its parent. Make these choices before sampling priorities. Conditional on root priority \(p\), a child is available if it precedes the root or if all its chosen children precede the root. There are at most two such grandchildren. The child is therefore available with probability at least

\[
                         q(p)=p+(1-p)p^2 .
\]

All selected non-root columns are distinct. Two occurrences would give a cycle of length at most eight along the two paths to the root. Each of the two root equations recovers the root when all its child columns are available. Disjointness gives a conditional recovery probability at least \(1-(1-q(p)^2)^2\), also when an equation has fewer than two children. Thus its integral is a rank lower bound per column. Direct polynomial integration gives \(3626/6435=8/15+194/6435\). On the full binary tree the same integral is an exact count over twelve priority comparisons. A specified earlier set of size \(j\) has probability \(1/[13\binom{12}{j}]\).

## Greater incidence girth

For incidence girth \(g>4(\ell+1)\), perform \(\ell\) successive repairs below the two root rows. With \(q_0=p\) and \(q_{j+1}=p+(1-p)q_j^2\), disjointness in the selected tree yields the rank fraction

\[
              \rho_\ell=\int_0^1\big[1-(1-q_\ell(p)^2)^2\big]\,dp .
\]

The increasing iteration converges to \(q_*=\min(1,p/(1-p))\), with \(q_*(1)=1\). Below \(p=1/2\) substitute \(p=q/(1+q)\). The limiting probability of failing to recover the root is \(\int_0^1(1-q^2)^2/(1+q)^2\,dq=1/3\). There is also a finite-depth estimate. Write \(\delta_j=q_*-q_j\) and \(\lambda=2\min(p,1-p)\). Then

\[
 \delta_{j+1}=\lambda\delta_j-(1-p)\delta_j^2
       \le \lambda\delta_j(1-\delta_j/2).
\]

Taking reciprocals where the difference is positive gives \(\delta_j\le 2/(j+2)\). Another \(m\) steps multiply this bound by at most \(\lambda^m\). The derivative of \(2q^2-q^4\) is bounded in absolute value by two on \([0,1]\), and \(\int_0^1\lambda^m dp=1/(m+1)\). Taking \(j=\lfloor\ell/2\rfloor\) and \(m=\ell-j\) therefore gives

\[
                 0\le 2/3-\rho_\ell\le\frac{4}{(j+2)(m+1)} .
\]

The limiting universal constant \(2/3\) is sharp. Use vertices as rows and edges as columns of a connected cubic graph. Its only nonzero row dependency over \(\mathbb F_2\) is the sum of all rows, giving rank \(2o/3-1\). Connected cubic graphs of arbitrarily large girth can be constructed by repeated finite covers. Give each base edge its own unit vector in \(\mathbb F_2^{|E|}\) and add that vector to the sheet label when crossing the edge. A cycle of length at most the base girth would project to a cyclically nonbacktracking closed walk of that length. Such a walk must be a shortest simple cycle, whose distinct edge labels have nonzero sum. Each connected component of the cover consequently has strictly greater girth. Its bipartite vertex-edge incidence graph has twice the ordinary graph girth.

## Rank of the supported parities

Write \(A\) for the ternary incidence matrix, \(S\) for the queried sites and \(U\) for any linear subspace of row coefficient vectors such that \(A^{\mathsf T}u\) is supported in \(S\) for every \(u\in U\). Take \(H=\bigcup_{u\in U}\operatorname{supp}(u)\), \(h=|H|\), and write \(N(H)\) for the variables incident to these rows. Assume \(|N(H)|\ge 15h/8\) and incidence girth greater than eight. Restrict to rows \(H\) and columns \(N(H)\setminus S\), obtaining an \(h\)-by-\(o\) matrix \(B\). A degree-one column of \(B\) would force the coefficient of its incident row to vanish throughout \(U\), contradicting the definition of \(H\). Hence the recovery bound applies, including the empty-column case. Since \(U\) embeds in \(\ker B^{\mathsf T}\),

\[
\begin{aligned}
 \dim A^{\mathsf T}U\ \le\ \dim U
   &\le h-\frac{3626}{6435}o \\
   &\le \frac{8}{15}|N(H)\cap S|-\frac{194}{6435}o
    \ \le\ \frac{8}{15}|S| .
\end{aligned}
\]

This uses expansion on the true union \(H\). Expansion on an arbitrary larger collection alone would not imply the needed inequality. If the nonzero parity moments on \(S\) occur precisely on \(A^{\mathsf T}U\) and their signs form a character there, Fourier inversion gives the uniform law on a coset of dimension \(|S|-\dim A^{\mathsf T}U\). The displayed rank bound then controls every atom.

## Exact atom sizes before the first incidence cycle

On the signed high-girth source with small parity derivations, \(k\) is the half-degree of the feasible moment functional. Every supported parity on \(t\le k\) sites has a row representation of weight at most \(4t/3\). The union of the supports of those representations satisfies \(h\le4t/3\) as well. Every derivation of size at most \(3k\) with boundary in \(S\) is included. The underlying construction proves these properties, preserves bounded occurrence, and has connected negative instances with minimum source loss at least \(116s/1025\) on \(s\) clauses. [Construction, expansion, and signed moments](linear-degree-zero-loss-on-the-printed-five-row-gap.md)

Let \(t>0\) with \(t<3g/8\), where \(g\) is the source incidence girth, and \(t\le k\). Then \(2h<g\), so the incidence graph induced by the rows of \(H\) and their variables is a forest. Put \(c\) equal to its number of nonempty components, \(a=|S\setminus N(H)|\), and \(o=|N(H)\setminus S|\). Every positive assignment to the queried sites now has **exactly**

\[
              -\log_2 \Pr[X_S=x_S]=\frac{t+a+c+o}{2}.
\]

To see this, take any nonempty subset of the outside columns of \(B\) and include their incident rows. Each selected column still has degree at least two. The resulting forest has a leaf, which must be a row of degree one. The selected columns consequently have nonzero sum, proving that \(B\) has full column rank \(o\). The original rows of \(H\) are also independent: in the graph of any nonempty subset of these rows, all rows have degree three, so some variable has degree one. Finally, \(U=\ker B^{\mathsf T}\) on \(H\). Indeed, each coefficient vector in this kernel has boundary inside \(S\) and uses at most \(h\le4t/3<3k\) rows. The moment construction includes every such derivation. It follows that \(r=\dim A^{\mathsf T}U=h-o\). Counting the \(3h\) incidence edges in the forest gives \(|N(H)|=2h+c\), hence \(t=2h+c-o+a\). Substitution into the atom exponent \(t-r\) gives the formula, also when \(H\) is empty.

In particular the **largest possible positive atom over all choices of \(t\) queried sites** on either growing source in the construction has mass \(2^{-\lceil(t+1)/2\rceil}\) in this window. For the upper bound, if \(H\) is nonempty then \(c\ge1\), and if \(H\) is empty then \(a=t\). For attainment choose \(j=\lfloor(t-1)/2\rfloor\) successive rows on a shortest source incidence cycle. Their variables form \(2j+1\) sites for \(j\ge1\); otherwise a shorter cycle would occur. Such cycles exist in these connected sources by their density. The rows are independent, and each of their parities is represented. Add one further site for even \(t\). Thus \(r\ge j\), which attains the upper bound. For \(t=1,2\) any set of that size attains it. This exact finite formula complements the asymptotic exponent for \(t=o(s)\) on the dense-component variant. It applies along adaptive histories because fixing a path fixes the queried sites and their answers.

## Branching on either physical printer

Suppose a normalized degree-\(2k\) Boolean pseudoexpectation enforces every signed odd-parity row by its forbidden corners, and its marginals on any \(t\le k\) sites have the preceding form and expansion. In either five-row printer a fixed-anchor literal substitution makes each microscopic bit a constant or a named signed source literal, and enforces all printed row equations at the same degree. This permits queries to helpers and the common anchor as well as raw sites. [Literal substitution and row equations](local-degree-transfer-for-five-row-source-loss.md)

Consider any finite adaptive named-bit refutation tree with degree-\(2d\) sum-of-squares refutations at its leaves, \(3\le d<k\). A positive partial transcript fixing \(t\) distinct source sites has a Boolean assignment indicator \(I\) of degree \(t\). If \(t+d\le k\), the conditioned functional \(\widetilde E[I\,\cdot\,]/\widetilde E[I]\) is feasible through degree \(2d\). For a square with root \(P\) of degree at most \(d\), the numerator is \(\widetilde E[(IP)^2]\) in the Boolean quotient. Multiplying a localized row equation by \(I\) also stays within degree \(2k\). The conditioned functional respects the transcript pins.

Truncate each positive path when it first reaches \(k-d\) distinct source sites. Before this cutoff no positive node can be a refuting leaf. Consistency of the local marginals makes the total mass of the cutoff nodes one, also for input-dependent query order and repeated queries. Each node has mass at most \(2^{-7(k-d)/15}\), and distinct cutoff nodes have disjoint sets of descendant leaves. This proves the claimed leaf bound. Its hypotheses concern the particular source moments and the true row union at each partial transcript. The growing source construction and the circuit decision problem are separate from the local matrix estimate.

Of the 4,096 earlier-coordinate sets on the local tree, 2,575 force the root. The checker compares each one with elimination over \(\mathbb F_2\) and weights it by its exact order probability. It also checks all 32,768 column restrictions of the Petersen vertex-edge matrix and all 3,072 coordinate sets on two small ternary fixtures. In six adaptive signed trees, exact enumeration and augmented rank agree on 609 positive and 235 impossible transcript atoms. [Reproduce the finite checks](../experiments/check_outside_rank_for_signed_source_transcripts.py)

The exponential leaf bound extends to adaptive XORs of two arbitrarily distant printed coordinates on the original bounded-occurrence family. Its exponent depends on the degree. A matching of 24,480 queries per selected source star can reveal just one bit per star. [Parity queries on pairs of printed sites](branching-on-pairs-of-printed-bits-in-the-five-row-gap.md)
