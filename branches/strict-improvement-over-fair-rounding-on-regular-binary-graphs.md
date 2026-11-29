# A strict improvement over fair rounding on regular signed binary graphs

Put one signed binary OR clause on each edge of a simple \(D\)-regular bipartite graph. Let \(m\) be the number of right vertices, so the graph has \(mD\) clauses. A deterministic algorithm finds, for \(D\ge3\), a word of loss at most
\[
 m g_D-\frac{m}{2^D(1+D^2(D-1)^2)},\qquad
 g_D=\frac D4\left(1-\frac{\binom{D-1}{\lfloor(D-1)/2\rfloor}}{2^{D-1}}\right).
\]
Its running time is polynomial in the graph size at each fixed \(D\). At \(D=1,2\) a word of loss zero always exists. These conclusions allow both literal signs and disconnected graphs.

The expectation from fair independent left bits and optimal right bits can equal \(m g_D\) even on a regular graph. The improvement comes from choosing the initial left assignments on disjoint neighborhoods. The construction that gives the same loss for *every* left assignment by cloning a balanced right vertex over all left sign masks uses left degree \(2^D\). The strict improvement here uses the degree bound on both shores. [Fair-shore calculation and its application to majority pins](rounding-one-shore-after-literal-majority-pins.md)

## The cost on one right neighborhood

Represent the left bits by \(x_i\in\{-1,1\}\). A clause incident to right vertex \(v\) is active if its left literal is false. Write \(l_{vi}\in\{-1,1\}\) for the sign making its active indicator \((1+l_{vi}x_i)/2\), and \(s_{vi}\in\{-1,1\}\) for which right bit an active clause demands. The best right bit pays the smaller of the two active counts. Summing these minima gives the objective \(L(x)\). With \(p_{vi}=s_{vi}l_{vi}\) the summand is
\[
 L_v(x)=\frac{D+\sum_i l_{vi}x_i
                 -\big|\sum_i s_{vi}+\sum_i p_{vi}x_i\big|}{4}.
\]
Each sum runs over the distinct sites in \(N(v)\).

If \(b\) right literals have one sign, independence gives
\(\mathbb E L_v=D/4-\tfrac12\mathbb E|\operatorname{Bin}(D,1/2)-b|\).
The minimizing centers of this absolute deviation are the binomial medians. At an integer median the value of \(\mathbb E L_v\) is \(g_D\). Thus a balanced split (sign counts differing by at most one) gives equality. An unbalanced split gives a strict loss saving of at least \(2^{-D}\), since the expectation and the optimum balanced expectation are both multiples of \(2^{-D}\).

## A detectable variation near each balanced neighborhood

Call \(v\) clean if \(v\) and all right vertices sharing a left neighbor with it have balanced right signs. We show that \(\mathbb E[L\mid x_{N(v)}]\) is nonconstant for every clean \(v\). Only the terms meeting \(N(v)\) can vary. For each such term, average \(L_w(x)\) and \(L_w(-x)\). The linear part cancels. The variable part becomes \(-|\sum_i p_{wi}x_i|/4\). For even \(D\) the right-sign imbalance is zero. For odd \(D\) it is \(1\) or \(-1\), and the integer \(u=\sum_i p_{wi}x_i\) is odd, so \((|1+u|+|1-u|)/2=|u|\).

For independent fair signs the Walsh coefficient of \(|\sum_i x_i|\) on **every nonempty even** set of size \(2j+2\) is nonzero. To calculate it, first average the product of two selected signs times this absolute value, holding the other \(n=D-2\) signs fixed with sum \(z\). The result is one at \(z=0\) for even \(n\), or \(1/2\) at \(z=\pm1\) for odd \(n\), and zero otherwise. On either central Hamming slice, the average of the product of the remaining \(2j\) selected signs is
\[
 \frac{(-1)^j\binom{\lfloor n/2\rfloor}{j}}{\binom{n}{2j}}.
\]
This follows by taking the even coefficient of \((1-z^2)^{\lfloor n/2\rfloor}\), with an extra factor \(1\pm z\) in odd dimension. The coefficient is identical on the two odd central slices.

Let \(Z(x)\) count the right vertices where all the signed inputs \(p_{wi}x_i\) agree. Each all-agree indicator has coefficient \(2^{1-D}\prod_{i\in S}p_{wi}\) on each even set \(S\subseteq N(w)\). The corresponding absolute-value coefficient differs by a fixed nonzero factor depending only on \(D,|S|\). Conditional averaging on \(N(v)\) keeps exactly the characters supported there. Consequently any nonconstant even character in \(\mathbb E[Z\mid x_{N(v)}]\) gives a nonzero character of \(\mathbb E[L\mid x_{N(v)}]\) at a clean center.

Fix the bits on \(N(v)\) to make all its signed inputs agree. Its all-agree probability rises from \(2^{1-D}\) to one. A row sharing only one site still has probability \(2^{1-D}\). Any other affected right vertex consumes at least two of the \(D(D-1)\) external incidences at \(N(v)\), and can lose at most \(2^{1-D}\) of its previous probability. Thus this single conditional value of \(Z\) exceeds its mean whenever
\[
 2^{D-1}>1+\lfloor D(D-1)/2\rfloor .
\]
The strict inequality holds for every \(D\ge4\). The four-regular example in the checker attains the counting bound with equality. Its six other rows all meet the center twice, and all six alignments are then impossible.

For \(D=3\), first suppose \(N(v)\) is unique. The coefficient of \(L_v\) on its three sites is nonzero. Its absolute-value part is \(|\pm1+\sum_i p_{vi}x_i|\), whose cubic coefficient has magnitude equal to the nonzero order-four coefficient just calculated in dimension four, by fixing the fourth spin. It is the only row that can contribute this cubic character. If another row has the identical three sites, it consumes three of the six external incidences. There is room for at most one more row sharing two or more sites. Freezing the center now increases \(\mathbb E Z\) by at least \(1-3/4>0\). This covers simple bipartite graphs in which distinct right vertices have the same left neighborhood.

## Selecting the patches and completing the word

At a clean center some assignment on its \(D\) neighbors lowers the conditional mean below the fair mean. Both means are multiples of \(2^{-D}\) because each right term depends on at most \(D\) independent left bits. Find a minimizing assignment by enumerating the \(2^D\) local words and summing the exact conditional means of the affected right vertices.

Join right vertices that share a left neighbor. This graph has maximum degree \(\Delta=D(D-1)\). Greedily select clean centers at mutual distance at least three, discarding at most \(1+\Delta^2\) centers per selection. The selected sets of left variables are disjoint and no right term reads two selected sets. Therefore fixing all their minimizing assignments adds their savings. Fix the remaining left bits by the method of conditional expectations, then optimize each right bit.

If \(B\) right vertices are unbalanced, at least \(m-(1+\Delta)B\) centers are clean. The total saving in units of \(2^{-D}\) is at least
\[
 B+\frac{\max(0,m-(1+\Delta)B)}{1+\Delta^2}\;\ge\;\frac{m}{1+\Delta^2}.
\]
For \(D=2\), each connected component is an even cycle and has a perfect matching. Set each left bit to satisfy its matched clause. Each right vertex then has at most one remaining active clause, which it can satisfy. At \(D=1\) the clauses themselves are disjoint.

The checker calculates the absolute-value coefficients by exact Walsh transforms, verifies the cubic case on literal stars, and exercises the conditional-mean savings and the final signed words. The cubic tetrahedral fixture has constant \(Z\), demonstrating the need for the unsymmetrized cubic test there. [Executable controls](../experiments/check_regular_binary_patch_improvement.py)
