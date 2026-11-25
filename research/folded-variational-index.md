# Counting SAT witnesses with a one-dimensional energy

For every raw binary SAT file, the number of satisfying assignments equals the largest number of independent real wave amplitudes whose entire span lies below one fixed energy threshold. The potential can be perturbed by the same absolute error at every file length. The physical price appears in the kinetic coefficient, the width of an individual well, and the cost of finding a low-energy direction from the input. [Stable counting theorem](../PhysicalPnp/FoldedPulseIndex.lean) · [Ordinary P versus NP transfer for the first direction](../PhysicalPnp/FoldedPulseGroundDecision.lean)

## What is counted?

Let $V$ be the compact nonnegative SAT trace. A model contributes a triangular pulse of height one and width $w=4^{-n}$. It acts as an attractive potential in the following real quadratic form on the unit interval. For a continuously differentiable wave $f$ with $\int f^2=1$, its energy is

$$
Q(f)=\kappa\int_0^1 |f'(x)|^2\,dx-\int_0^1 V(x)|f(x)|^2\,dx,
\qquad \kappa=\frac{1}{128\cdot16^n}.
$$

The endpoints are free. A $d$-dimensional space qualifies at threshold $-\theta$ when **every** nonzero linear combination has $Q(f)<-\theta\int f^2$, using the same unnormalized quadratic expression on the left. The proof computes this variational index directly. Identifying it with an eigenvalue count for a specified self-adjoint operator would additionally require the operator domain and a spectral min–max theorem. [Variational definition and point-evaluation bound](../PhysicalPnp/IntervalVariationalIndex.lean)

## Why does one solution give one direction?

Start with a normalized smooth-sided packet in the middle half of a reference interval. Its integrated squared derivative is exactly 48, and its average coupling to a unit-height tent is $449/512$. Moving it into a specified assignment interval multiplies its kinetic energy by $16^n$ and preserves its mass. If the assignment satisfies the clauses, its Rayleigh energy is $48/128-449/512=-257/512$. A failed assignment gives $3/8$. These calculations use the input circuit and a supplied assignment. [Exact packet](../PhysicalPnp/UnitIntervalTrialSeed.lean) · [Calibration integral](../PhysicalPnp/UnitIntervalTrialSeedResponse.lean) · [Transport and certificate](../PhysicalPnp/FoldedPulseGroundDecision.lean)

The packets for different satisfying assignments have disjoint supports, and so do their derivatives. For any linear combination, the squared norm, the kinetic energy and the potential coupling all add with the squared coefficients. Thus all $M$ packets together give a space of dimension $M$ with the same normalized energy $-257/512$ in every direction. [Span identities](../PhysicalPnp/FoldedPulseChamberSpan.lean)

For the converse, sample a wave at the midpoint of every satisfying interval. Suppose it vanishes at every such point. On one side of a well, at distance $r$ from the midpoint, the squared amplitude is bounded by $r$ times the derivative energy on that side. Only the central quarter on each side has potential above $1/2$. Integrating its excess against $r$ gives $w^2/192$. The sides of all wells use disjoint portions of the derivative energy. The chosen coefficient $w^2/128$ is enough to keep any such wave at or above $-1/2$. Midpoint evaluation must therefore be injective on any space strictly below that energy. There are only $M$ midpoint readings. [One-tent estimate](../PhysicalPnp/FoldedPulseNodesTent.lean) · [All wells](../PhysicalPnp/FoldedPulseNodes.lean)

The two rational thresholds leave room for error. Set $\theta=513/1024$ and change the full potential by at most $1/2048$ everywhere on the interval. The index is still exactly $M$. For the simpler existence question, a $1/16$ perturbation in the potential and a further $1/16$ error in the reported variational infimum preserve the verdict at $-1/4$. The denominator of $\kappa$ is $2^{4n+7}$ and its binary representation takes $4n+8$ bits. Being able to write that coefficient and a witness packet economically leaves the cost of obtaining a low-energy state from an arbitrary input open. [Perturbed index](../PhysicalPnp/FoldedPulseIndex.lean) · [Perturbed infimum and coefficient size](../PhysicalPnp/FoldedPulseGroundDecision.lean)

## What changes if the kinetic coefficient stays fixed?

Write $a=\int V=M/(2\cdot4^n)$. For each fixed $\kappa>0$, the free-end variational infimum $E_0$ obeys

$$
-a-a^2/\kappa\ \le E_0\le -a.
$$

The upper bound uses the constant wave. For the lower bound, the density of any normalized wave of integrated squared speed $E$ is at most $1+2\sqrt E$. Multiplying by the nonnegative potential and completing a square gives the displayed inequality. The density estimate also applies to complex amplitudes, viewed as a real inner-product space. At fixed track length and fixed coefficient a single narrowing well produces a vanishing energy shift. Requiring a shift of at least $1/4$ for one model with $n\ge1$ forces $\kappa\le 2/16^n$. The explicit working choice has the same dependence on $n$. [Density and kinetic estimate](../PhysicalPnp/UnitIntervalKinetic.lean) · [Variational bounds](../PhysicalPnp/IntervalVariationalEnergy.lean) · [Necessary scaling](../PhysicalPnp/FoldedPulseGroundBounds.lean)

A different restriction is using a common finite trial space for a family of files. Even if a solver learns the whole input and picks a different vector in that space for each file, achieving energy at most $-1/4$ on every possible singleton well requires $4D\ge2^n$ for a common complex $L^2$ space of dimension $D$. This counts basis directions. Their addresses fit in far fewer bits, and a solver can construct an input-dependent space. [Complex space and choice of representatives](../PhysicalPnp/FoldedPulseTrialDimensionL2.lean) · [C¹ trial-space infimum](../PhysicalPnp/FoldedPulseTrialDimensionEnergy.lean)

## Which part would settle P versus NP?

One direction below the threshold answers raw SAT. On a second, always-satisfiable family this first-direction question always returns yes, while testing for strictly more than half the possible directions can encode any raw SAT verdict through an ordinary polynomial-time writer. A proof of polynomial cost for that threshold reader on the specified family is equivalent to P = NP. No cost for preparing a ground state or measuring its energy is included in the index equivalence. [Two dimension queries on the same family](../PhysicalPnp/FoldedPulseIndexReaders.lean) · [Native writer and threshold](../PhysicalPnp/ClauseDecisionMassThreshold.lean)

Zheng, Leng, Liu and Wu study the computational complexity of real-space Schrödinger operators with smooth, polynomially controlled potentials and local interactions. Their ground-energy classification concerns a different input and regularity regime. Here one real coordinate holds an increasing number of narrow wells, and the calibrated kinetic coefficient shrinks exponentially. These scale choices are part of the reduction. [Zheng et al.](https://arxiv.org/abs/2411.05120)
