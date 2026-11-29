# The exact cost of imposing local mask marginals on a supplied draw

There are \(n\) sites in each of three parts. For a candidate reported word, take its flip mask relative to the received signed votes. Let \(\pi\) be any target law, including its private variables. The reference for local observations independently permutes the mask within each part, preserving its three counts. Require the proposal to agree with that reference on every joint observation of at most \(t\) mask sites per part, \(1\le t\le n/2\). At these observations the comparison includes the correlations across all three parts.

Given a full draw from \(\pi\), a count-preserving randomized operation satisfies those local constraints and gives
\[
       Q_{\rm full}(y)\ge \binom nt^{-3}\pi_{\rm full}(y),
       \qquad C_{\rm full}(\pi,Q)\le\binom nt^3 .
\]
Taking the best allowed proposal for each target, the **exact worst-case reverse moment over supplied target laws** is \(\binom nt^3\). It applies at every \(n\ge2t\). For fixed \(t\) it is polynomial. An exact target draw is an explicit input to the construction. On the signed high-girth negative example, an actually permutation-invariant mask instead costs exponentially for any subexponential selection of candidates. [Signed-vote passage and local controls](exchangeable-flip-masks-on-the-signed-vote-trap.md)

## One slice with one designated word

Fix a seed subset \(y\) of size \(k\) and let \(U\) be uniform on the \(k\)-subsets of \([n]\). In the real inner product \(\mathbb E_U fg\), let \(V\) be the span of squarefree bit monomials of degree at most \(t\), restricted to that slice. Its dimension \(d\) is at least one. If \(t\le k\le n-t\), summing all degree-\(t\) extensions of a degree-\(j\) monomial yields \(\binom{k-j}{t-j}\) times that monomial on the slice. Hence \(d\le\binom nt\). For \(\min(k,n-k)<t\), the size of the slice itself is at most \(\binom nt\).

For any orthonormal basis \(e_1,\ldots,e_d\) of \(V\) put
\[
         K(y,x)=\sum_{j=1}^d e_j(y)e_j(x).
\]
Then \(\mathbb E_U K(y,X)f(X)=f(y)\) for \(f\in V\). This kernel is independent of the basis. Permutations preserve \(U\) and \(V\), giving constant diagonal by transitivity. Its mean diagonal is \(d\), so \(K(y,y)=d\) and \(|K(y,x)|\le d\) by Cauchy–Schwarz.

Use the probability law
\[
       P_y(x)=\frac{\mathbf1[x=y]}d+U(x)\bigl(1-K(y,x)/d\bigr).
\]
Both summands are nonnegative, and reproduction of the constant gives total mass one. Every \(f\in V\) has the same expectation under \(P_y\) and \(U\), by cancellation of \(f(y)/d\). Indicators of all queried bit patterns on at most \(t\) sites belong to \(V\), by expanding factors \(1-x_i\). The probability of retaining \(y\) is exactly \(1/d\).

## Computing the probabilities from an overlap

The stabilizer of \(y\) is transitive at each overlap \(J=|x\cap y|\), so \(K(y,x)\) depends only on \(J\). If desired use zeros as occupied sites when \(k>n/2\); this preserves the degree space by expanding complements. Assume now \(k\le n/2\). Under \(U\), \(J\) has probability \(\binom{k}{j}\binom{n-k}{k-j}/\binom nk\) at each \(j=0,\ldots,k\). Averaging a monomial requiring \(a\) sites inside \(y\) and \(b\) outside gives \(\binom{J}{a}\binom{k-J}{b}/[\binom{k}{a}\binom{n-k}{b}]\). The averaged subspace therefore consists of polynomials in \(J\) of degree at most \(l=\min(t,k)\); all such polynomials occur by taking the inside monomials up to degree \(l\).

With \(v(j)=(1,j,\ldots,j^l)^\top\), form \(G=\mathbb E_U v(J)v(J)^\top\). It is invertible because the support contains \(k+1\) distinct points. The polynomial \(v(k)^\top G^{-1}v(j)\) reproduces all averaged monomials at \(y\). The stabilizer projection leaves their values at \(y\) unchanged, so uniqueness gives the full \(K(y,x)\) at every \(j\). Falling-factorial or binomial coordinates give the same kernel. Computing the small system and sampling from the resulting rational overlap probabilities take polynomial bit time in \(n\), even for growing \(t\). All matrix entries have a common denominator \(\binom nk\) in the monomial coordinates, with numerator bit length polynomial in \(n\); determinant bounds give polynomial intermediate bit lengths with exact elimination. Conditional on \(J\), fill a uniform subset of each of \(y\) and its complement of the required sizes. The retention atom can also be drawn explicitly, using a separate \(1/d\) coin and sampling the other summand. [Exact kernel and finite checks](../experiments/exact_local_marginals_for_vote_masks.py)

## Three parts and the matching lower bound

Apply the three kernels independently conditional on the supplied mask. At every seed they reproduce the local law of three complete independent shuffles. Consequently they do so after averaging any target seed law, including arbitrary correlations of its counts. This agreement extends to adaptive observations with the same per-path limits. With conditional probability at least \(\binom nt^{-3}\) all three masks are retained. In that case return the original **entire** draw, preserving its private variables. In every other case complete the changed mask by any allowed rule. On the signed physical source every mask admits a native completion. This proves pointwise domination and the reverse-moment upper bound.

For sharpness let the target concentrate on one word with exactly \(t\) ones in prescribed positions in each of the three parts. Observing these \(3t\) positions gives all ones under independent shuffles with probability \(\binom nt^{-3}\). Every proposal matching this observation puts at most that mass on the target word, even if its completions or other counts are arbitrary. A uniform count-\(t\) shuffle attains equality, keeping any fixed private completion on the target word. The worst-case example concerns general supplied laws; the particular thermal signed-vote target only uses the upper bound. Finding a passing guide directly from the signed input remains open on the general high-girth family.

## Sharp retention on the balanced slice for three observed sites

For three-site observations per part the count-\(n/2\) slice has a stronger exact answer for **every even \(n\)**. Let the seed in each part be balanced. For another balanced mask \(X\) define
\[
         U=n^{-1}\sum_i(-1)^{X_i+y_i}=1-4j/n ,
\]
where \(j\) is the number of seed ones replaced. For even \(n\ge4\) put
\[
 \tau=\min |U|=
 \begin{cases}0&4\mid n,\\2/n&n=2\bmod4,\end{cases}
 \qquad
 c_n=\frac{1/(n-1)-\tau^2}{1-\tau^2}
 =\begin{cases}1/(n-1)&4\mid n,\\
 (n-2)/[(n-1)(n+2)]&n=2\bmod4.\end{cases}
\]
Choose \(U=1,-1\) with probability \(c_n/2\) each. Put the remaining probability symmetrically at the attainable values nearest zero, and sample a uniformly random mask at that overlap. Under the uniform half slice the first and third moments vanish by complementation, and the second moment equals \(1/(n-1)\) by the two-site calculation. The constructed law has exactly these three moments. Stabilizer averaging, as in the overlap calculation above, proves equality on every three-site view. The case \(n=2\) uses the uniform complementary pair with \(c_2=1\).

Write \(L_i=(U_i^2-\tau^2)/(1-\tau^2)\) on part \(i\). It belongs to \([0,1]\) on all balanced masks and equals one at both translates. The following are nonnegative majorants for the events indicated:
\[
\begin{array}{c|c|c}
  \text{alignment with the seed} & \text{majorant} &\text{expectation}\\ \hline
  \text{any of eight partwise translates} & \prod_i L_i & c_n^3\\
  \text{one of four even translates} & (\prod_i L_i)(1+\prod_i U_i)/2 & c_n^3/2\\
  \text{the seed itself} & \prod_i [L_i(1+U_i)/2] & (c_n/2)^3 .
\end{array}
\]
Each polynomial uses degree at most three in any one part, so its expectation equals that under independent uniform half slices. The terms odd in an overlap vanish by complementation. Even for competing proposals with unspecified counts, two-site marginals fix the variance of each total at zero and force the half counts. Independent draws of the radial law above attain all three bounds because \(L_i\) vanishes at its unaligned support. For \(n=2\), observing both sites reveals that part and gives the same three probabilities directly.

Consequently \((2/c_n)^3\) is the exact worst-case full moment for **balanced supplied target masks** with these local marginals. Apply the retaining operation conditional on the target seed in each part for the upper bound; the point target and the third majorant give the matching lower bound. Applied to the supplied balanced type \(y=w\oplus v\) on the actual second signing, the four-shift verifier passes with probability at least \(c_n^3/2\) without edits. This is the exact optimum for alignment with the four specified translates. For any particular translate with orientations \(\epsilon_i\in\{-1,1\}\), replacing the last product by \(\prod_i[L_i(1+\epsilon_i U_i)/2]\) gives the same sharp bound \((c_n/2)^3\). Hence the optimum for a specified subset of translates is its size times this mass. Passage can also come from other words. [Balanced overlap and marginal checks](../experiments/check_balanced_three_site_vote_masks.py)
