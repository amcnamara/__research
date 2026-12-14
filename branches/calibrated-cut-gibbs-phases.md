# Local Gibbs updates on the smoothed cut table

There is a linear-size padding of the [interior cut construction](interior-of-masked-cut-laws.md) for which the **actual ambient maximum-entropy Ising fit** on every YES has exponential worst-start mixing time under updates changing fewer than one third of a designated block. The bound applies to the cut modulo a common sign flip and allows auxiliary state and nonreversible updates. The added natural parameters have bounded total strength at each new spin. Their complete one- and two-spin Fisher matrix has an inverse-polynomial minimum eigenvalue. The padding itself has a direct sampler that uses no witness.

## Two independent replicated signs

Let $N$ count the old named labels including the anchor. Before adding independent-bit noise, append two blocks of $R$ labels each, with $R=N$ sufficing. Within each block the labels are copies of a single fresh fair bit. Use independent bits in the two blocks and make them independent of the old labels, oriented at the old anchor. All new cross distances are $1/2$, including those to old labels. Within a block all distances between different sites are zero. Now mix with the independent fair table at the old weight $`\lambda`$. Every within-block distance becomes $`q=\lambda/2`$. With $`q>0`$ all these labels are distinct even though the unsmoothed table is a semimetric.

Taking the product with the two independent fair bits works on all supplied local restrictions on either input class. A YES still has the ambient feasible ball of radius at least $`\lambda/(2r_{N+2R})`$, since the full padded table retains its mixture with the independent table. On a gap-NO the original discrepancy lower bound survives restriction to the old sites. Given any sampler for the old smoothed law, one can independently fill each new block with a common fair bit with probability $`1-\lambda`$ and with independent fair bits otherwise. This realizes the full padded pair table, regardless of dependencies among old labels. In particular this padding adds no search cost for a global sampler.

The anchored pair data specify the means and all pair products of the nonanchor signs. The maximum-entropy distribution factors into the old maximum-entropy distribution and the maximum-entropy distributions on the two separate new blocks. Indeed product filling with fair marginals in the new blocks meets every cross pair. The sum of entropies of these three marginals upper bounds the joint entropy, with equality at their product. The new block fit in $R$ spins is uniquely
```math
      \pi_\beta(x)=Z^{-1}\exp[-\beta j(R-j)],\qquad j=|x|.
```
The exponent is minus the total number of disagreeing pairs times $`\beta`$. At $`\beta=0`$ the common pair disagreement is $1/2$. Its derivative with respect to $`\beta`$ is minus the variance of $j(R-j)$ divided by $`\binom R2`$, strictly negative for finite $`\beta`$ and $`R\ge2`$. The limit as $`\beta`$ increases without bound is zero. Each mean sign vanishes by complement symmetry. Thus for $`0\lt q<1/2`$ there is a unique positive fitting $`\beta`$. Every feasible law has the same expected pair energy, and nonnegativity of relative entropy to $`\pi_\beta`$ proves its entropy optimality.

Condition on all spins except one. Its unfavorable value has probability at least $`1/(1+e^{\beta(R-1)})`$, which lower bounds disagreement with any fixed neighbor. Also $`R\log2\ge H(\pi_\beta)=\log Z+\beta q\binom R2`$ and $`Z\ge2`$. Consequently
```math
        \log((1-q)/q)\le\beta(R-1)\le\beta R\le 2\log(2)/q .
```
This fitted coupling is on the usual disagreement scale. In particular its size is of order $1/R$ at fixed $q$.

## A bottleneck invariant under the global flip

On the middle third $`R/3\le j\le 2R/3`$ every word has at least $2R^2/9$ disagreeing pairs. Its stationary mass is at most
```math
     \tfrac12 \exp[-R((2/9)\log((1-q)/q)-\log2)] .
```
This decays exponentially for every fixed $`q<1/(1+2^{9/2})`$, which includes the small fixed smoothing weights of the original gap construction.

Consider the event that both blocks have strict majorities and that their majority bits agree. It is invariant under changing all labels to their complements. In stationarity its probability is $`1/2+O(e^{-cR})`$ by the factorization and the middle-third bound. Suppose a transition permits an arbitrary change on old labels, but that some choice of representatives of the two cuts changes fewer than $R/3$ sites in each replica block. If neither endpoint of the transition has a middle-third block, its majority agreement cannot change. Thus the total stationary one-step flux from this event to its complement is $`O(e^{-cR})`$, using the middle-third estimate at both endpoints. The same estimate holds on an augmented Markov chain with this stationary cut marginal. A stationary trajectory conditioned to start in the event has probability at most $`T O(e^{-cR})`$ of leaving it in $T$ steps, by a union bound on the original stationary trajectory divided by the event probability. This gives $`e^{\Omega(R)}`$ steps for total variation $1/4$ even from one warm initial distribution, and consequently for worst-start mixing. Both blocks are used so complementing the representation, or moving the anchor to its opposite side, cannot remove the obstruction to the observable.

There is also a direct way to approximately sample the exact maximum-entropy block law itself. For $`r=e^{-\beta}`$ sum the $R+1$ terms $`\binom Rj r^{j(R-j)}`$ and their disagreement-weighted versions. Their ratio divided by $`\binom R2`$ is strictly increasing from zero to $1/2$. Bisect $r$ with rational arithmetic. The entropy bound above places the solution above $`2^{-2/q}`$ for every $`R\ge2`$. Once its interval has width $`O(2^{-2/q}\eta/R^2)`$, two laws from this interval have likelihood ratios between $`e^{-O(\eta)}`$ and $`e^{O(\eta)}`$ by comparing their energies and normalizers. Sampling a level from the rational approximation and then a uniform word of that weight attains TV error $`O(\eta)`$ in time polynomial in $R$ and $`\log(1/\eta)`$ at fixed rational $q$. These algorithms bypass the local bottleneck.

## Conditioning of the inverse problem

Use the covariance matrix of all sign features $`s_i`$ and $`s_i s_j`$ as the Fisher matrix in natural parameters. In one replica block, odd and even features have zero covariance by complementation. Write $`U=2\log(2)/q`$. Given the other spins, each configuration on sites $i,j$ has conditional probability at least $`e^{-2U}/4`$: flipping one site changes the energy by at most $`\beta(R-1)`$. For a quadratic $`f=\sum_{i\lt j} a_{ij}s_i s_j`$, conditioning all but the pair with largest $`|a_{ij}|`$ therefore gives
```math
   \mathop{\mathrm{Var}}\nolimits f\ge e^{-2U}\max_{i\lt j} a_{ij}^2
                         \ge e^{-2U}\|a\|_2^2/\tbinom R2 .
```
Indeed every centering of the restricted function has uniform mean square at least $`a_{ij}^2`$ by the orthogonal pair character. For the linear features their covariance is $`2q I+(1-2q)\mathbf1\mathbf1^\top`$, with minimum eigenvalue $2q$. Thus there is an inverse-polynomial lower Fisher bound throughout this slow-mixing family at fixed $q$.

The padding also preserves any polynomial lower Fisher bound already proved for the old ambient model. Center the old factor of each mixed feature $`s_i s_j`$ where $i$ is old and $j$ a replica. Independence and the zero means in the replica blocks make the resulting three mixed groups and three within-block groups pairwise uncorrelated. The mixed covariances are tensor products of the two respective single-spin covariance matrices. In the old model this single-spin covariance is at least $`\lambda I`$, because it is fixed by the pair data of a mixture containing independent signs with probability $`\lambda`$. The two replica single-spin matrices are at least $2q I$. Passing back through the triangular centering transformation or its inverse costs operator norm at most $`1+\sqrt N`$, since the old mean vector has Euclidean norm at most $`\sqrt N`$. Thus the new Fisher lower bound is at least the minimum of the three within-block bounds, $`2q\lambda`$ and $4q^2$, divided by $`(1+\sqrt N)^2`$. This transfers a conditioning guarantee if one is available for the old law. The entropy bottleneck here concerns sampling the fitted law by small cut moves, while the [raw-code construction](fitting-masked-clause-moments.md) works with the attainable clause moments directly.

The [finite checker](../experiments/calibrated_cut_gibbs_phases.py) compared all marginals at 24 exact rational-coupling fits, checked the middle mass and all four-state conditional atoms on up to ten spins, and exercised 2,048 changes of replica counts modulo global complementation and 66 centered covariance identities.
