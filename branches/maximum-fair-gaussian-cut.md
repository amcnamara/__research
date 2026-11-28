# The exact best cut of a fair fermionic Gaussian state

Let $G$ be any loopless graph with nonnegative edge weights totaling $W$ and maximum matching weight $\nu_w(G)$. Give its vertices one measured fermionic occupation each, allowing additional unmeasured modes. Among all Gaussian states with fair measured sites, the maximum expected weight of the cut is
$$
                        (W+\nu_w(G))/2 .
$$
The optimum is attained by an explicit product of two-mode states along a maximum-weight matching; there is a deterministic polynomial algorithm for the state and value. On the physical graph of the [uniform-perfect-word reduction](mean-cut-of-uniform-perfect-words.md) this optimum depends only on the numbers of sites, clauses and paths. It misses the true cut fraction by more than $1/40$ on every signing. In a precisely defined family formed by a uniform mixture of two Gaussian states and the actual path conditional laws, the optimal cut fraction instead recovers the exact minimum source loss.

## Why the odd-set inequalities hold

Write $N_{ij}=\langle a_i^\dagger a_j\rangle$, $B_{ij}=\langle a_i a_j\rangle$ for normal density and pair amplitudes. Use centered occupation signs $Z_i=1-2a_i^\dagger a_i$. Anticommutation gives $0\preceq N\preceq I$. In a quasifree state Wick contraction at distinct sites gives $\operatorname{Cov}(Z_i,Z_j)=4(|B_{ij}|^2-|N_{ij}|^2)$. Thus at fair sites $-\mathbb E Z_i Z_j\le |H_{ij}|^2$, where $H=2N-I$ is a Hermitian contraction with zero diagonal. These claims apply also to a marginal of a larger Gaussian system. [Gaussian calculus](https://arxiv.org/abs/quant-ph/0404180)

Set $y_{ij}=|H_{ij}|^2$ for unordered distinct sites. Each vertex has incident sum at most one. For every odd subset $S$, the principal matrix $H_S$ has spectrum in $[-1,1]$ and trace zero. The largest sum of squared eigenvalues possible under these two conditions is $|S|-1$: the extreme points of the sliced cube have all but at most one coordinate in $\{-1,1\}$, and odd size forces one zero. Therefore
$$
       \sum_{i<j\text{ in } S}y_{ij}=\tfrac12\operatorname{tr}H_S^2
                  \le (|S|-1)/2 .
$$
These are the complete matching polytope constraints. Restricting to the graph edges preserves them. Hence $\sum w_{ij}y_{ij}\le\nu_w(G)$, which gives the claimed upper bound on the cut. Along each edge of a maximum-weight matching use the one-particle Slater state $(|01\rangle+|10\rangle)/\sqrt2$. Use independent fair thermal occupations at all other sites, or purify them with private partners. Each matching edge is always cut; every other edge is cut with probability one half. Parallel weights can first be combined. [Edmonds, matching polytope and weighted matching](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p125_A1b.pdf)

There is stability under small individual occupation biases. If $|\mathbb E Z_i|\le\epsilon$, subtract the diagonal of $H$ and divide by $1+\epsilon$ to obtain a zero-diagonal contraction. The same argument bounds expected cut weight by $\big((1+\epsilon^2)W+(1+\epsilon)^2\nu_w(G)\big)/2$. A mixture of components with this bias bound satisfies the same estimate. Merely requiring the total mixture to have fair sites allows much larger cut values.

## Evaluation on the actual graph

With $m$ signed source triples and $n$ used variables, the logical literal graph has $9m$ edges including consistency multiplicities. Each logical edge has $r$ length-three physical paths, so there are $9mr$ paths and $27mr$ physical edges. A matching takes at most one edge per path, except on paths using both outer edges. Those exceptional paths must themselves have disjoint logical endpoints, so there are at most $n$. All $n$ gains are possible: take one exceptional path between the two literal sites of each variable and use the middle edge on every other path. Thus the exact maximum fair Gaussian mean cut fraction is
$$
                       \tfrac23+\tfrac{n}{54mr}.
$$
The private leaf in each positive NAE triple identifies the two tested endpoints; the graph here is on those endpoints, including all path interiors. Adjoining arbitrarily many unmeasured Gaussian modes cannot increase this optimum.

For the actual uniform-perfect-word marginal the mean fraction is $8/13+\mathbb E k/(91m)$ with $k$ logical cuts. A uniform consistent literal assignment already has mean $6m+2(3m/4)=7.5m$ logical cuts, so the maximum is at least this large on every signing. The compiler's entropy bound loses at most $gm/2$ at the stated fixed $r\ge12\log2/(g\log(14/13))$. Taking $0<g\le1$ gives $\mathbb E k\ge7m$ and true mean at least $9/13$. Since $n\le3m$ and $r>87$, the difference from the exact fair Gaussian optimum exceeds $1/39-1/(18r)>1/40$. This is an error in the actual measured quantity on both input classes. It leaves estimators that compute another statistic and calibrate it from global graph information open.

## Two Gaussian components with the correct conditional paths

Every joint law on two binary occupations is Gaussian-realizable as a measurement marginal. Write its occupation means as $p,q$ and covariance as $u$. For $u\le0$ choose a number-conserving Gaussian with
$$
            N=\begin{pmatrix}p&\sqrt{-u}\\ \sqrt{-u}&q\end{pmatrix}.
$$
The nonnegativity of the probabilities of $11$ and $00$ gives $-u\le pq$ and $-u\le(1-p)(1-q)$. These are exactly the remaining conditions for $0\preceq N\preceq I$. Diagonalize $N$, take independent thermal occupations in its eigenbasis, and rotate back. Wick's identity gives the specified covariance, fixing the two-site law. For $u>0$ complement one occupation in the law, apply the construction, and undo this particle-hole operation. It is a Gaussian mode transformation.

Now fix an arbitrary literal-site word $s$. Prepare deterministic occupations on the literal sites. On the two private interior sites of each length-three path prepare the **actual thermal conditional distribution** for those endpoints. It is a two-bit law realized as above. Conditional independence of paths gives one block-product Gaussian with the exact graph marginal for the given rails. The physical edge cut fraction has conditional mean $8/13+k(s)/(91m)$. Pair this component with its global complement using one fair classical bit. Every measured site becomes fair and the cut fraction is the same. If a full perfect word is required, append each private leaf classically from its allowed values conditional on the graph sites. For the actual Gibbs distribution of rails the same construction mixed over rails gives the whole uniform-perfect-word law.

Optimizing over these two-component, globally fair proposals with the prescribed conditional paths gives exactly
$$
                  \tfrac8{13}+\frac{8m-2\min_w V(w)}{91m}.
$$
The equality uses the source decoding identity $\max_s k(s)=8m-2\min_w V(w)$. The optimum has a constant YES/NO gap. On YES, a constructor outputting such a rail choice with mean greater than $8/13+(8-2g)/91$ immediately gives a verified word below $gm$ by monotone rail repair. Thus the one shared bit permits the required occupation correlations, and finding its two branch preparations on unrestricted inputs contains an explicit hard choice. This optimization and the thermal mean are distinct quantities. The conditioning and the measurement of path endpoints are the same in both. [Matching and physical controls](../experiments/maximum_fair_gaussian_cut.py)

## The regular image and recovery even at the original cutoff

The [logarithmic-girth regular reduction](gluing-high-girth-expanders-on-cut-edges.md) has a perfect matching: match each base variable's positive occurrence sites bijectively to its negative sites using consistency edges. For each selected base edge match the entire two clone clouds using a perfect matching in their regular bipartite template (Hall's theorem). Consequently on $M$ physical edges at degree $D$ the exact fair Gaussian optimum fraction is $1/2+1/(2D)$. Its YES thermal threshold $A-\Delta/2$ stays a fixed distance above this, using $A=(3W+4)/(3(W+2))$, $\Delta=4g/(3(W+2))$, $W\ge4$, $D\ge W+2$ and $g\le1$. A single fair Gaussian even with global source-dependent modes crosses this threshold with probability at most $\exp[-\Omega(M)]$: apply the [occupation coupling bound](occupation-biases-of-gaussian-nae-words.md) to the $D$-Lipschitz cut count on $N=2M/D$ sites. The fixed maximum over fair Gaussians is attained by a matching for every input.

For any single Gaussian with arbitrary biases, the independent word with those biases differs in mean cut fraction by at most $N/(4M)=1/(2D)$, by the same covariance row sum and the coefficient $1/2$ per physical edge. The compiler chooses $2/D\le\Delta/8$. Suppose this Gaussian crosses the actual threshold on YES with probability at least $N^{-K}$ for fixed $K$. Its expected fraction is then at least $A-\Delta/2-D\sqrt{2NK\log N}/M$, by the upper tail. For large inputs the last term is at most $\Delta/32$. Since the covariance error is also at most $\Delta/32$, rounding the independent biases by conditional expectations gives a physical word at fraction at least $A-9\Delta/16$. The cloud rounding then loses at most $\Delta/8$, leaving a source word below its rejection budget, with slack. This argument needs no extra performance margin in the given crossing probability. Knowledge of the one-site biases to sufficiently small constant accuracy suffices; the printed source word is verified on every run. A uniform deterministic prescription for those biases on every YES would therefore give $P=NP$. [Physical decoder and constants](thermal-cuts-on-regular-graphs-of-growing-girth.md)
