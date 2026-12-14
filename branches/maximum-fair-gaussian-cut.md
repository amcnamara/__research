# The exact best cut of a fair fermionic Gaussian state

Let $G$ be any loopless graph with nonnegative weights totaling $W$, aggregating parallel edges by unordered pair. Write its maximum matching weight as $`\nu_w(G)`$. Give its vertices one measured fermionic occupation each, allowing additional unmeasured modes. Among all Gaussian states with fair measured sites, the maximum expected weight of the cut is
```math
                        (W+\nu_w(G))/2 .
```
The optimum is attained by an explicit product of two-mode states along a maximum-weight matching; there is a deterministic polynomial algorithm for the state and value. On the physical graph of the [uniform-perfect-word reduction](mean-cut-of-uniform-perfect-words.md) this optimum depends only on the numbers of sites, clauses and paths. It misses the true cut fraction by more than $1/40$ on every signing. In a precisely defined family formed by a uniform mixture of two Gaussian states and the actual path conditional laws, the optimal cut fraction instead recovers the exact minimum source loss.

## Why the odd-set inequalities hold

Write $`N_{ij}=\langle a_i^\dagger a_j\rangle`$, $`B_{ij}=\langle a_i a_j\rangle`$ for normal density and pair amplitudes. Use centered occupation signs $`Z_i=1-2a_i^\dagger a_i`$. Anticommutation gives $`0\preceq N\preceq I`$. In a quasifree state Wick contraction at distinct sites gives $`\mathop{\mathrm{Cov}}\nolimits(Z_i,Z_j)=4(|B_{ij}|^2-|N_{ij}|^2)`$. Thus at fair sites $`-\mathbb E Z_i Z_j\le |H_{ij}|^2`$, where $H=2N-I$ is a Hermitian contraction with zero diagonal. These claims apply also to a marginal of a larger Gaussian system. [Gaussian calculus](https://arxiv.org/abs/quant-ph/0404180)

Set $`y_{ij}=|H_{ij}|^2`$ for unordered distinct sites. Each vertex has incident sum at most one. For every odd subset $S$, the principal matrix $`H_S`$ has spectrum in $`[-1,1]`$ and trace zero. The largest sum of squared eigenvalues possible under these two conditions is $`|S|-1`$: the extreme points of the sliced cube have all but at most one coordinate in $`\{-1,1\}`$, and odd size forces one zero. Therefore
```math
       \sum_{i\lt j\text{ in } S}y_{ij}=\tfrac12\mathop{\mathrm{tr}}\nolimits H_S^2
                  \le (|S|-1)/2 .
```
These are the complete matching polytope constraints. Restricting to the graph edges preserves them. Hence $`\sum w_{ij}y_{ij}\le\nu_w(G)`$, which gives the claimed upper bound on the cut. Along each edge of a maximum-weight matching use the one-particle Slater state $`(|01\rangle+|10\rangle)/\sqrt2`$. Use independent fair thermal occupations at all other sites, or purify them with private partners. Each matching edge is always cut; every other edge is cut with probability one half. [Edmonds, matching polytope and weighted matching](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p125_A1b.pdf)

There is stability under small individual occupation biases. If $`|\mathbb E Z_i|\le\epsilon`$, subtract the diagonal of $H$ and divide by $`1+\epsilon`$ to obtain a zero-diagonal contraction. The same argument bounds expected cut weight by $`\big((1+\epsilon^2)W+(1+\epsilon)^2\nu_w(G)\big)/2`$. A mixture of components with this bias bound satisfies the same estimate. Merely requiring the total mixture to have fair sites allows much larger cut values.

## Evaluation on the actual graph

With $m$ signed source triples and $n$ used variables, the logical literal graph has $9m$ edges including consistency multiplicities. Each logical edge has $r$ length-three physical paths, so there are $9mr$ paths and $27mr$ physical edges. A matching takes at most one edge per path, except on paths using both outer edges. Those exceptional paths must themselves have disjoint logical endpoints, so there are at most $n$. All $n$ gains are possible: take one exceptional path between the two literal sites of each variable and use the middle edge on every other path. Thus the exact maximum fair Gaussian mean cut fraction is
```math
                       \tfrac23+\tfrac{n}{54mr}.
```
The private leaf in each positive NAE triple identifies the two tested endpoints; the graph here is on those endpoints, including all path interiors. Adjoining arbitrarily many unmeasured Gaussian modes cannot increase this optimum.

For the actual uniform-perfect-word marginal the mean fraction is $`8/13+\mathbb E k/(91m)`$ with $k$ logical cuts. A uniform consistent literal assignment already has mean $6m+2(3m/4)=7.5m$ logical cuts, so the maximum is at least this large on every signing. The compiler's entropy bound loses at most $gm/2$ at the stated fixed $`r\ge12\log2/(g\log(14/13))`$. Taking $`0\lt g\le1`$ gives $`\mathbb E k\ge7m`$ and true mean at least $9/13$. Since $`n\le3m`$ and $`r>87`$, the difference from the exact fair Gaussian optimum exceeds $`1/39-1/(18r)>1/40`$. This is an error in the actual measured quantity on both input classes. It leaves estimators that compute another statistic and calibrate it from global graph information open.

## Two Gaussian components with the correct conditional paths

Every joint law on two binary occupations is Gaussian-realizable as a measurement marginal. Write its occupation means as $p,q$ and covariance as $u$. For $`u\le0`$ choose a number-conserving Gaussian with
```math
            N=\begin{pmatrix}p&\sqrt{-u}\\ \sqrt{-u}&q\end{pmatrix}.
```
The nonnegativity of the probabilities of $11$ and $00$ gives $`-u\le pq`$ and $`-u\le(1-p)(1-q)`$. These are exactly the remaining conditions for $`0\preceq N\preceq I`$. Diagonalize $N$, take independent thermal occupations in its eigenbasis, and rotate back. Wick's identity gives the specified covariance, fixing the two-site law. For $`u>0`$ complement one occupation in the law, apply the construction, and undo this particle-hole operation. It is a Gaussian mode transformation.

Now fix an arbitrary literal-site word $s$. Prepare deterministic occupations on the literal sites. On the two private interior sites of each length-three path prepare the **actual thermal conditional distribution** for those endpoints. It is a two-bit law realized as above. Conditional independence of paths gives one block-product Gaussian with the exact graph marginal for the given rails. The physical edge cut fraction has conditional mean $8/13+k(s)/(91m)$. Pair this component with its global complement using one fair classical bit. Every measured site becomes fair and the cut fraction is the same. If a full perfect word is required, append each private leaf classically from its allowed values conditional on the graph sites. For the actual Gibbs distribution of rails the same construction mixed over rails gives the whole uniform-perfect-word law.

Optimizing over these two-component, globally fair proposals with the prescribed conditional paths gives exactly
```math
                  \tfrac8{13}+\frac{8m-2\min_w V(w)}{91m}.
```
The equality uses the source decoding identity $`\max_s k(s)=8m-2\min_w V(w)`$. The optimum has a constant YES/NO gap. On YES, a constructor outputting such a rail choice with mean greater than $8/13+(8-2g)/91$ immediately gives a verified word below $gm$ by monotone rail repair. Thus the one shared bit permits the required occupation correlations, and finding its two branch preparations on unrestricted inputs contains an explicit hard choice. This optimization and the thermal mean are distinct quantities. The conditioning and the measurement of path endpoints are the same in both. [Matching and physical controls](../experiments/maximum_fair_gaussian_cut.py)

## The regular image and recovery even at the original cutoff

The [logarithmic-girth regular reduction](gluing-high-girth-expanders-on-cut-edges.md) has a perfect matching: match each base variable's positive occurrence sites bijectively to its negative sites using consistency edges. For each selected base edge match the entire two clone clouds using a perfect matching in their regular bipartite template (Hall's theorem). Consequently on $M$ physical edges at degree $D$ the exact fair Gaussian optimum fraction is $1/2+1/(2D)$. Its YES thermal threshold $`A-\Delta/2`$ stays a fixed distance above this, using $A=(3W+4)/(3(W+2))$, $`\Delta=4g/(3(W+2))`$, $`W\ge4`$, $`D\ge W+2`$ and $`g\le1`$. A single fair Gaussian even with global source-dependent modes crosses this threshold with probability at most $`\exp[-\Omega(M)]`$: apply the [occupation coupling bound](occupation-biases-of-gaussian-nae-words.md) to the $D$-Lipschitz cut count on $N=2M/D$ sites. The fixed maximum over fair Gaussians is attained by a matching for every input.

For any single Gaussian with arbitrary biases, the independent word with those biases differs in mean cut fraction by at most $N/(4M)=1/(2D)$, by the same covariance row sum and the coefficient $1/2$ per physical edge. The compiler chooses $`2/D\le\Delta/8`$. Suppose this Gaussian crosses the actual threshold on YES with probability at least $`N^{-K}`$ for fixed $K$. Its expected fraction is then at least $`A-\Delta/2-D\sqrt{2NK\log N}/M`$, by the upper tail. For large inputs the last term is at most $`\Delta/32`$. Since the covariance error is also at most $`\Delta/32`$, rounding the independent biases by conditional expectations gives a physical word at fraction at least $`A-9\Delta/16`$. The cloud rounding then loses at most $`\Delta/8`$, leaving a source word below its rejection budget, with slack. This argument needs no extra performance margin in the given crossing probability. Knowledge of the one-site biases to sufficiently small constant accuracy suffices; the printed source word is verified on every run. A uniform deterministic prescription for those biases on every YES would therefore give $P=NP$. [Physical decoder and constants](thermal-cuts-on-regular-graphs-of-growing-girth.md)

## The full physical marginal needs extensive information about the rails

There is a stronger distinction for sampling the whole graph word on the length-three image. Write $P$ for its actual marginal, $L=2n$ for the number of literal sites and $N=2n+18mr$ for the graph vertex count. The occurrence and compiler constants are fixed, so $`L=\Theta(N)`$. For **each** Gaussian occupation law $G$, however biased and with arbitrary auxiliary modes, there is an event $`B_G`$ with
```math
                  G(B_G)\ge1-e^{-cN},\qquad P(B_G)\le e^{-cN}
```
for a uniform $`c>0`$ and all sufficiently large instances. No independence or symmetry assumption on its site biases is needed.

Orient one path as $x,a,b,y$ with rail signs $x,y$. The four endpoint-conditioned path tables give
```math
        \mathbb E_P[a\mid\text{rails}]=A x+B y,\qquad
        A=-30/91,\quad B=9/91 .
```
This follows from the even and odd cut probabilities on the outer edge, $8/13$ and $5/7$. It also holds in the reverse orientation. For the Gaussian set $`h_x=\mathbb E_G x`$ on the rails and sum over both orientations of every path
```math
                  J=\sum (x-h_x)(a-Ax-By).
```
Under $P$ the conditional mean given all rails is zero. The contributions of entire paths (two orientations grouped together) are conditionally independent and uniformly bounded. Under $G$, write $`v_x=1-h_x^2`$ and let $`d_x`$ be the physical degree at rail $x$. The [Wick row bound](occupation-biases-of-gaussian-nae-words.md) gives $`\sum_{a\sim x}|\mathop{\mathrm{Cov}}\nolimits_G(x,a)|\le v_x`$, since these interior sites are distinct. Also $`|\mathop{\mathrm{Cov}}\nolimits(x,y)|\le v_x`$ for any binary partner, by conditioning its mean on $`x=\pm1`$. Hence
```math
          \mathbb E_G J\ge\sum_x[(3/13)d_x-1]v_x .
```
Each rail has $`d_x\ge2r`$. Both $J$ and the number of errors against any fixed rail word change by at most a fixed constant per single-site flip; the constant for $J$ uses the fixed maximum physical degree.

On the actual rail marginal proportional to $`q^{rk}`$, $q=14/13$, conditional probabilities for either rail sign given all other rails are at least $`\alpha=1/(1+q^{rD_0})`$, where $`D_0`$ is the maximum logical literal degree counting multiplicities. This follows by flipping one rail, which changes $k$ by at most $`D_0`$. The same bound survives any partial exposure. Consequently the distance to any fixed rail word stochastically dominates $`\mathop{\mathrm{Bin}}\nolimits(L,\alpha)`$ under $P$, by sequential coupling.

If $`\sum_x v_x\ge\alpha L/4`$, the Gaussian mean of $J$ exceeds a fixed positive multiple of $N$. Use the event that $J$ exceeds half that lower bound. Gaussian occupation concentration and conditional Hoeffding under $P$ give the two desired probabilities. Otherwise the expected distance under $G$ to the coordinatewise majority rail word is $`\sum_x(1-|h_x|)/2\le\sum_xv_x/2<\alpha L/8`$. Use its Hamming ball of radius $`\alpha L/2`$. The Gaussian upper tail and the target binomial lower tail again give the claimed estimates. All constants are independent of the signing and of the particular Gaussian. The statement is asymptotic even when the fixed degree makes $`\alpha`$ very small.

A mixture of $`K\le e^{cN/2}`$ such components consequently has total variation distance at least $`1-e^{-cN}-Ke^{-cN}`$ from $P$, using the union of their private events. More generally let $S$ be any random Gaussian component parameter and $X$ its measured word. If the marginal of $X$ is within total variation $`\tau`$ of $P$, couple it to $`Y\sim P`$ with $`\Pr[X\ne Y]\le\tau`$, drawing $Y$ using only $X$. In their joint law the event $`Y\in B_S`$ has probability at least $`1-\tau-e^{-cN}`$. With $S$ independent of $`Y\sim P`$ its probability is at most $`e^{-cN}`$. Applying binary data processing to relative entropy and then $`S\to X\to Y`$ yields
```math
       I(S;X)\ \ge\ I(S;Y)\ \ge\space
              (1-\tau-e^{-cN})cN-\log 2 .
```
The events above are measurable functions of the component biases. Thus any such sampler with fixed $`\tau<1`$ needs linear information in its component label even if that label is continuous. The exact mixture over rail assignments uses at most $L$ bits of label entropy, giving the matching order. This full-law requirement coexists with the two-component observation about a single cut mean.

## A circuit lower bound for the full marginal with arbitrary free Gaussian gates

For every Gaussian branch distribution $G$ the square-root affinity satisfies
```math
             \mathcal A(P,G)=\sum_x\sqrt{P(x)G(x)}\le 2e^{-cN/2}.
```
Split the sum on $`B_G`$ and its complement and use Cauchy–Schwarz on each part. For a pure joint state with arbitrary ancillas, $`\sqrt{Q(x)}`$ is the norm of the vector projected onto endpoint outcome $x$. Thus for a superposition of normalized Gaussian vectors with coefficients $`\lambda_j`$, the output affinity is at most $`2e^{-cN/2}\sum_j|\lambda_j|`$ by the triangle inequality. This bound needs no limit on the number of coherent terms. In particular a coherent preparation with the exact target occupations, including a uniform perfect-word superposition on all the triples, has exponentially small overlap with any single pure Gaussian preparation on the same system.

Start in a pure Gaussian and apply arbitrary Gaussian gates of any depth and spatial range. Charge an additional $h$-qubit unitary at most $`h\log 2`$ in log coefficient one-norm, by its Pauli expansion. Every Pauli term maps the branch to another Gaussian. One may also charge a binary classical random choice or an adaptive single-mode occupation measurement $`(\log 2)/2`$. Indeed two classical paths of probabilities $p,1-p$ have square-root weights summing to at most $`\sqrt2`$. An occupation projection applied to each pure Gaussian term yields two unnormalized Gaussian branches with the same square-root norm bound. Conditional Gaussian gates and conditional charged unitaries can depend on the entire previous classical record. Use a worst-path budget $C$ for the sum of these charges (or simply a bound on the numbers and arities at all depths). Inductively the total absolute branch weight is at most $e^C$, by normalizing each branching factor by its charge along that path. Tracing out records and ancillas still gives $`\sqrt{Q(x)}`$ at most the sum of the projected branch norms. The bound also holds for mixed Gaussian input by Gaussian purification.

Consequently $`\|P-Q\|_{\rm TV}\ge1-2e^{C-cN/2}`$. Postselection of probability $`u>0`$ multiplies the affinity upper bound by at most $`u^{-1/2}`$ for retained recorded branches. Sampling the full physical occupation law within fixed total variation below one requires a linear budget in these gates, classical choices, measurement outcomes, or log inverse postselection probability. In particular a unitary circuit with unlimited arbitrary Gaussian gates, including symmetry-breaking ones, needs $`\Omega(N)`$ additional bounded-arity gates. This full-law statement uses the path conditional test and keeps the final readout as graph occupations. The [source-word gate bound](occupation-biases-of-gaussian-nae-words.md) concerns the different task of passing a single score, where witness-dependent polarized products already suffice.
