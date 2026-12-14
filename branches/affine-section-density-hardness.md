# Fine sign density is SAT-hard with easy search and exact sampling on every affine section

Iteration 28. For every fixed $`\epsilon<(1/2-p_*)/2`$, obtaining an additive-$`\epsilon`$ estimate of the uniform binary determinant-sign density of a nonempty width-three DNF with an exhibited model would decide arbitrary SAT. Every affine restriction of the constructed function admits deterministic polynomial-time search. On each nonempty affine restriction uniform accepted points can be drawn exactly in at most eight trials in expectation. The accepting set can moreover have uniform-cube density $`1-2^{-\Omega(n)}`$, where $n$ is the full variable count. This supplies a negative control for extensions of the affine-union estimator to a growing number of subcubes or to even one nonlinear component given by these search and sampling primitives. The input here is DNF. The existing hardness on raw CNF has a different semantic promise. [Named-model threshold](planted-sign-amplification.md) · [Bounded unions of supplied affine flats](mixed-block-densities.md)

## AH-HOLES. Put structured holes in an almost-full truth table

Given an ordinary 3-CNF $F$ on $m$ sites, append $t$ disjoint groups of $j$ bits each, requiring all bits of each group to agree. Write $Q$ for the intersection of $F$ and these equalities, and $s=m+tj$. Append $`g\ge1`$ more bits and define the accepting DNF
```math
                 R(x,z,u)=\neg\big(Q(x,z)\wedge [u=0^g]\big).
```
Expand each violated source clause, each violated binary equality clause, and each violated zero pin into its own term of at most three literals. The formula size is linear in the augmented input. Taking any guard bit one supplies a model. At most the fraction $`2^{-g}`$ of all words is absent. Choose $`g\ge s`$ to make this exponentially small in $n=s+g$.

The accepting tensor is the binary sum of the all-free tensor and the tensor of the holes. The former uses the common local line $`e_0+e_1`$ on every guard and the latter the line $`e_0`$. These are independent, hence their two collections of private query columns are independent given the other columns $H$. The all-free branch has unconditional probability $`p_n`$, and the hole branch has probability $`q=p_nD(Q)/p_s`$, by full-rank projection of the $g$ guard columns. Both conditional probabilities have variance at most $`2^{-g}/4`$, by the random projection bound AE-AVERAGE. Conditional independence and Cauchy–Schwarz therefore give
```math
 \left|D(R)-[p_n+(1-2p_n)q]\right|\le 2^{-g-1}.
```
This addresses cancellation against the all-free baseline. [Conditional covariance on repeated columns](affine-sign-estimator.md)

If $F$ is empty then $R$ is the whole cube and $`D(R)=p_n`$. Otherwise AM-REPEAT yields
```math
 q\ \ge\ \frac{p_n}{2p_j}[1-(1-2p_j)^t]
 \ \ge\ \frac12(1-2^{-j})[1-(1-2p_*)^t].
```
Here $`p_n/p_j\ge p_*/p_j\ge1-2^{-j}`$ once $`n\ge j`$. Take $j,t$ large enough to make the right side as close to $1/2$ as desired; they depend only on the fixed slack $`1/2-p_*-2\epsilon>0`$. Take $`g\ge s`$ large enough to make both $`2^{-g-1}`$ and $`p_n-p_*`$ smaller than a fixed fraction of the slack. Since $`p_n+(1-2p_n)/2=1/2`$, the two answer intervals are then separated by more than $`2\epsilon`$. The parameters may be chosen effectively using products and their geometric tail bound. At or above $`(1/2-p_*)/2`$, the known-model midpoint for arity $n$ already gives the required unconditional estimate on every nonempty input (with arity zero handled directly). Thus the threshold is sharp for the DNF family as well. [Uniform amplification with explicit rates](affine-sign-minors.md)

For any supplied binary affine system, check each DNF term together with the system by Gaussian elimination. The first feasible term provides a point of the intersection, and exhausting the list certifies emptiness. If at least one term is feasible, its codimension in that affine section is at most three. Drawing independent uniform points from the section and rejecting those outside the DNF returns an exactly uniform accepted point in at most eight trials in expectation. This also gives a relative randomized counting estimate on each nonempty section by Bernoulli sampling, since acceptance probability there is at least $1/8$. All these algorithms run directly on the displayed DNF and the affine equations. The unconditional hardness concerns the random determinant density, even with all these operations available; it implies P = NP for a deterministic polynomial estimator and NP = RP for a bounded-error randomized one via witness-verified SAT self-reduction.

[Finite guard covariance and affine-section checks](../experiments/affine_section_density_hardness.py)
